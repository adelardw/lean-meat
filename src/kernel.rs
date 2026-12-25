//! The state of the checker, shared by all modules. Every module adds its functions in its own `impl Kernel` block. The
//! rules are those of Lean's kernel: inference, definitional equality, weak head reduction. Ids are plain u32 and
//! `Copy`; every table is append-only between `mark` and `reset`.
use crate::clo::Clos;
use crate::env::{Env, Kind};
use crate::heap::{is_file, limit, Exprs, E_KEEP, LAST_ROUND};
use crate::level::Levels;
use crate::name::Names;
use crate::prelude::Prelude;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

pub type NameId = u32; // 0 = the anonymous name
pub type LevelId = u32; // 0 = the level zero
pub type LevelsId = u32; // an interned list of levels; 0 = the empty list
pub type ExprId = u32;

/// Why checking stops. `Reject`: the input is wrong (exit 1). `Decline`: a limit of ours or a construct we do not
/// know (exit 2). Never answer "yes" because of a limit.
#[derive(Debug, Clone)]
pub enum Stop {
    Reject(String),
    Decline(String),
}
pub type R<T> = Result<T, Stop>;
pub fn reject<T>(s: impl Into<String>) -> R<T> {
    Err(Stop::Reject(s.into()))
}
pub fn decline<T>(s: impl Into<String>) -> R<T> {
    Err(Stop::Decline(s.into()))
}

/// A fast hasher for u32/u64 keys (ids).
#[derive(Default, Clone, Copy)]
pub struct IdHasher(u64);
impl Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, b: &[u8]) {
        for x in b {
            self.write_u64(*x as u64)
        }
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x as u64)
    }
    fn write_u64(&mut self, x: u64) {
        let h = (self.0.rotate_left(5) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0 = h ^ (h >> 32);
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64)
    }
}
pub type IdMap<K, V> = HashMap<K, V, BuildHasherDefault<IdHasher>>;
pub type IdSet<K> = HashSet<K, BuildHasherDefault<IdHasher>>;

/// Caches of the type checker. They hold ids of temporary expressions, so `Kernel::end_decl` empties all of them.
#[derive(Default)]
pub struct Caches {
    pub infer_check: IdMap<ExprId, ExprId>, // full checking: the term is well typed, and this is its type
    pub infer_only: IdMap<ExprId, ExprId>,  // the type, provided the term is well typed
    pub whnf_core: IdMap<ExprId, ExprId>,
    pub whnf_core_cheap: IdMap<ExprId, ExprId>,
    pub whnf: IdMap<ExprId, ExprId>,
    pub step: IdMap<ExprId, ExprId>,              // defeq rule 6 step of one side
    pub rec_rhs: IdMap<(ExprId, NameId), ExprId>, // recursor head Const node and constructor -> rule rhs with levels
    pub unfold: IdMap<ExprId, ExprId>,            // a `Const` node to its value with the levels put in
    pub eq_parent: IdMap<ExprId, ExprId>,         // union-find of terms found definitionally equal
    pub asked: IdSet<(ExprId, ExprId)>, // in a look: pairs found equal (`eq_parent` is not used there)
    pub neq: IdSet<(ExprId, ExprId)>, // pairs found NOT equal by comparing arguments (a hint only: see defeq.rs)
    pub unit_like: IdMap<ExprId, bool>, // unit-like answers for types (defeq.rs)
    /// values of native operations that were only an argument of another one and are too big to become literals
    pub big_nat: IdMap<ExprId, std::rc::Rc<crate::nat::Nat>>,
    pub big_nat_limbs: usize, // the size of all of them (reduce.rs empties `big_nat` over a limit)
}

impl Caches {
    /// Empty every cache. The destructuring has no `..`: a new cache field must be listed here or the build fails.
    pub fn clear(&mut self) {
        let Caches {
            infer_check,
            infer_only,
            whnf_core,
            whnf_core_cheap,
            whnf,
            step,
            rec_rhs,
            unfold,
            eq_parent,
            asked,
            neq,
            unit_like,
            big_nat,
            big_nat_limbs,
        } = self;
        infer_check.clear();
        infer_only.clear();
        whnf_core.clear();
        whnf_core_cheap.clear();
        whnf.clear();
        step.clear();
        rec_rhs.clear();
        unfold.clear();
        eq_parent.clear();
        asked.clear();
        neq.clear();
        unit_like.clear();
        big_nat.clear();
        *big_nat_limbs = 0;
    }
}

/// A small direct-mapped memo for substitution: fixed size, generation-stamped, no allocation per call.
pub struct Dmemo {
    slots: Vec<(u64, ExprId, u32)>, // key, value, generation
    gen: u32,
}
impl Default for Dmemo {
    fn default() -> Dmemo {
        Dmemo { slots: Vec::new(), gen: 0 }
    }
}
const DMEMO_BITS: usize = 13;
const DMEMO_SIZE: usize = 1 << DMEMO_BITS;
impl Dmemo {
    #[inline]
    pub fn start(&mut self) {
        if self.slots.len() != DMEMO_SIZE {
            self.slots = vec![(0, 0, 0); DMEMO_SIZE];
            self.gen = 1;
        } else {
            self.gen = self.gen.wrapping_add(1) & LAST_ROUND;
            if self.gen == 0 {
                for s in self.slots.iter_mut() {
                    s.2 = 0;
                }
                self.gen = 1;
            }
        }
    }
    #[inline]
    pub fn get(&self, key: u64) -> Option<ExprId> {
        let i = ((key.wrapping_mul(0x9E37_79B9_7F4A_7C15)) >> (64 - DMEMO_BITS)) as usize;
        let (k, v, g) = self.slots[i];
        if g == self.gen && k == key {
            Some(v)
        } else {
            None
        }
    }
    #[inline]
    pub fn put(&mut self, key: u64, val: ExprId) {
        let i = ((key.wrapping_mul(0x9E37_79B9_7F4A_7C15)) >> (64 - DMEMO_BITS)) as usize;
        self.slots[i] = (key, val, self.gen);
    }
    /// The slot of `key` in the memo, worked out once for a `get_at` and the `put_at` that follows it.
    #[inline(always)]
    pub fn slot(key: u64) -> usize {
        ((key.wrapping_mul(0x9E37_79B9_7F4A_7C15)) >> (64 - DMEMO_BITS)) as usize
    }
    /// `get` at a slot `slot(key)` already gave. The slot is below `DMEMO_SIZE`, the length `start` gives the table,
    /// so the mask is the bound and no check is needed.
    #[inline(always)]
    pub fn get_at(&self, i: usize, key: u64) -> Option<ExprId> {
        let (k, v, g) = unsafe { *self.slots.get_unchecked(i) };
        if g == self.gen && k == key {
            Some(v)
        } else {
            None
        }
    }
    /// `put` at that slot.
    #[inline(always)]
    pub fn put_at(&mut self, i: usize, key: u64, val: ExprId) {
        unsafe { *self.slots.get_unchecked_mut(i) = (key, val, self.gen) };
    }
}

/// What `subst.rs` remembers of instantiations: the term, the number of binders above it, the values of the variables
/// that occur in it (in the order of their numbers, the rest 0), the era of the ids; and the result.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct InstKey {
    pub e: ExprId,
    pub off: u32,
    pub vals: [ExprId; 3],
    pub era: u32, // 0 = an empty slot
}

pub struct Kernel {
    pub inst_memo: Vec<(InstKey, ExprId)>, // direct-mapped, `INST_MEMO` slots
    pub nm: Names,
    pub lv: Levels,
    pub ex: Exprs,
    pub env: Env,
    /// closures, environments and the context
    pub cl: Clos,
    pub en: crate::engine::Eng,
    pub facts: crate::facts::Facts,
    pub pre: Prelude,
    pub c: Caches,
    /// number of binders open at this moment; a new free variable gets this number (see `open`)
    pub depth: u32,
    /// work done for the current declaration; `guard` declines over the limit
    pub steps: u64,
    pub max_steps: u64,
    pub looks: u32, // looks below a successor that are open (`below_succ`)
    /// pairs that had their look (look.rs), until the engine's nodes are dropped
    pub looked: IdSet<(ExprId, ExprId)>,
    /// the memos of the looks, and the state of the prelude and the engine's nodes they belong to (`Eng::sig`)
    pub look_c: Caches,
    pub look_sig: u64,
    pub stack_base: usize,
    pub max_stack: usize,
    /// the file's format is 3.2.0 (flags in the export); false for 3.1.0
    pub format_320: bool,
    /// the file, to look up what no node keeps
    pub text: crate::copies::Text,
    pub dm_inst: Dmemo,
    pub dm_lift: Dmemo,
    pub dm_abs: Dmemo,
    /// The kernel is reached by its address too (`the_kernel`): of what a `&mut` names rustc promises LLVM that nobody else
    /// reaches it (`noalias`), but not when the type is pinned
    pub pinned: std::marker::PhantomPinned,
}

/// The one kernel of a run, at an address the compiler knows: the head machine names its fields by address and keeps no
/// register for them.
static mut KERNEL: std::mem::MaybeUninit<Kernel> = std::mem::MaybeUninit::uninit();
pub const KERNEL_AT: *mut Kernel = std::ptr::addr_of_mut!(KERNEL) as *mut Kernel;
/// The kernel for a function that machine code calls. The address the machine code hands over is this one; taken from here
/// the compiler knows it, in the function and in all that it calls. Who calls from Rust with its `self` must be told that the
/// function may read and write the kernel, and two things see to it:
/// - `Kernel` is pinned, so rustc never promises LLVM that what a `&mut Kernel` names is reached by nobody else;
/// - `k` goes through an empty piece of machine code: the first statement here, outside every cfg, before anything that
///   compares `k`. Behind `k == KERNEL_AT` LLVM writes the constant for `k`, the machine code is given the constant, no use
///   of `k` is left, and the function counts as one that does not touch what its `self` names: its caller then drops what
///   it puts back after the call. (An earlier state compared first, in the audit and the tiny build.)
/// A function that begins with this is `#[inline(never)]`. A script of ours reads all of it from LLVM's own output.
#[inline(always)]
pub fn the_kernel(k: *mut Kernel) -> &'static mut Kernel {
    let at: *mut Kernel;
    unsafe { std::arch::asm!("/* {0} */", inout(reg) k => at, options(nostack, preserves_flags)) };
    #[cfg(any(audit, tiny))]
    if at != KERNEL_AT {
        limit("AUDIT: a second kernel")
    }
    let _ = at;
    unsafe { &mut *KERNEL_AT }
}

impl Kernel {
    /// `bytes`: the size of the export.
    pub fn new(bytes: usize) -> Kernel {
        crate::tables::map_tables();
        crate::pair::open();
        let here = 0u8;
        Kernel {
            inst_memo: {
                let mut v = vec![];
                crate::heap::longer(&mut v, crate::subst::INST_MEMO);
                v
            },
            nm: Names::new(),
            lv: Levels::new(),
            ex: {
                crate::shape::room(bytes);
                Exprs::new(bytes)
            },
            env: Env::new(),
            cl: Clos::new(),
            en: crate::engine::Eng::new(),
            facts: Default::default(),
            pre: Prelude::default(),
            c: Caches::default(),
            depth: 0,
            steps: 0,
            max_steps: 4_000_000_000,
            looks: 0,
            looked: Default::default(),
            look_c: Caches::default(),
            look_sig: 0,
            stack_base: &here as *const u8 as usize,
            max_stack: crate::tables::RECURSION,
            dm_inst: Dmemo::default(),
            dm_lift: Dmemo::default(),
            dm_abs: Dmemo::default(),
            format_320: true,
            text: Default::default(),
            pinned: std::marker::PhantomPinned,
        }
    }

    /// Call it at the start of every function that can recurse deeply or loop: it declines when the stack, the number
    /// of steps or the memory runs out. The checker runs on a stack that is larger (`tables::STACK_AT`).
    #[inline]
    pub fn guard(&mut self) -> R<()> {
        let here = 0u8;
        let used = self.stack_base.wrapping_sub(&here as *const u8 as usize);
        self.steps += 1;
        if used > self.max_stack && used < usize::MAX / 2 {
            return decline("too deep");
        }
        if self.steps > self.max_steps {
            return decline("too many steps");
        }
        #[cfg(audit)]
        if self.en.ask.on && self.ex.neng > self.en.ask.room {
            return decline("a made-up question with too many terms");
        }
        if self.ex.len() > 400_000_000 {
            return decline("too many expressions");
        }
        if self.ex.neng > self.ex.room {
            return decline("a look with too many terms");
        }
        Ok(())
    }

    /// After a declaration: forget every cache. What the environment keeps must be nodes of the file: they are never
    /// dropped.
    pub fn end_decl(&mut self, ok: bool) {
        self.c.clear();
        // a block declares its types for a while and takes them back (`Env::remove`)
        if self.env.recent.len() != 1 {
            self.looks_end()
        }
        if self.ex.made() > E_KEEP {
            self.clear_engine();
            // a declaration that was refused ends the file, and what its block declared for a while is still there
            #[cfg(any(audit, tiny))]
            if ok {
                crate::gone::from_tables(self)
            }
        }
        self.depth = 0;
        self.steps = 0;
        Self::clear_defeq_memos();
        if ok {
            for &n in &self.env.recent {
                let Some(d) = self.env.get(n) else { continue };
                let mut kept = is_file(d.ty);
                match &d.kind {
                    Kind::Def { value, .. } => kept &= is_file(*value),
                    Kind::Rec(r) => kept &= r.rules.iter().all(|r| is_file(r.rhs)),
                    _ => {}
                }
                if !kept {
                    limit(&format!("internal: declaration {} keeps a temporary expression", self.nm.show(n)));
                }
                // without parameters no substitution is made, so none could miss one (`level::missing`)
                let (ty, value) = (d.ty, if let Kind::Def { value, .. } = d.kind { value } else { 0 });
                if d.uparams.is_empty() && (self.ex.has_param(ty) || self.ex.has_param(value)) {
                    limit(&format!("internal: declaration {} names a level parameter it does not have", self.nm.show(n)));
                }
                #[cfg(audit)]
                self.audit_params(d);
            }
        }
        self.env.recent.clear();
    }
    /// Audit build: every level parameter in what the environment keeps of a declaration is one of its own. The levels
    /// were asked for by the walk or by `check_closed_and_known`; here the whole graph is read again.
    #[cfg(audit)]
    fn audit_params(&self, d: &crate::env::Decl) {
        let mut todo = vec![d.ty];
        match &d.kind {
            Kind::Def { value, .. } => todo.push(*value),
            Kind::Rec(r) => todo.extend(r.rules.iter().map(|r| r.rhs)),
            _ => {}
        }
        let mut seen: IdSet<ExprId> = IdSet::default();
        while let Some(x) = todo.pop() {
            if !self.ex.has_param(x) || !seen.insert(x) {
                continue;
            }
            let ok = match self.node(x) {
                crate::heap::Node::Sort(l) => self.lv.params_within(l, &d.uparams),
                crate::heap::Node::Const(_, ls) => self.lv.list(ls).iter().all(|&l| self.lv.params_within(l, &d.uparams)),
                crate::heap::Node::App(a, b) | crate::heap::Node::Lam(a, b) | crate::heap::Node::Pi(a, b) => {
                    todo.extend([a, b]);
                    true
                }
                crate::heap::Node::Let(a, v, b) => {
                    todo.extend([a, v, b]);
                    true
                }
                crate::heap::Node::Proj(_, _, y) => {
                    todo.push(y);
                    true
                }
                _ => true,
            };
            if !ok {
                limit(&format!("AUDIT: declaration {} keeps a level parameter it does not have", self.nm.show(d.name)))
            }
        }
    }
    /// Drop the engine's nodes and everything that names one of them. A new memo that keeps ids is cleared here, or
    /// holds `ex.era`. The destructuring has no `..`: a new field must be listed here or the build fails. The test builds
    /// look whether a number is left (gone.rs).
    pub fn clear_engine(&mut self) {
        #[rustfmt::skip]
        let Kernel {
            c, cl, ex, looked, look_c, look_sig: _,
            // emptied when its next question begins, for the era is another one (`Eng::forget`)
            en: _,
            // the era stands in each entry
            inst_memo: _,
            // each call begins a round of its own
            dm_inst: _, dm_lift: _, dm_abs: _, pinned: _,
            // no nodes, or nodes of the file (`end_decl` asks for `env`)
            nm: _, lv: _, env: _, facts: _, pre: _, depth: _, steps: _, max_steps: _, looks: _, stack_base: _, max_stack: _, format_320: _,
            // lines and nodes of the file
            text: _,
        } = self;
        c.clear();
        looked.clear();
        look_c.clear();
        cl.clear_engine();
        #[cfg(audit)]
        crate::shape::judge::forget(ex.neng);
        ex.reset()
    }
}
