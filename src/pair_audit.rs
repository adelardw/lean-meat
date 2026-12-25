//! The judge of the programs, in the audit build only.
//!
//! In a correct file the types of every argument and its domain are equal, so a program that tests too little is right
//! there by luck, and asking the plain rules at each "yes" shows nothing. Here every program is also asked about pairs
//! of spines that do not belong together: the function of one check with the argument of another one of the same key, a
//! domain with the type of an argument from somewhere else, and spines in which one subterm was changed at random
//! (`judge_tweak`). `audit_fuzz` makes pairs of patterns of its own, for rules the file's pairs do not try. Each "yes",
//! crossed or not, is judged by building both types with plain substitution (`subst.rs`; the variables of the context
//! are opaque cells) and comparing them node by node. That is what a yes means (`pair.rs`): the same term, but for
//! proof positions and for levels that are equal for all values.
use super::code::*;
use super::dom::{CONTEXT, LEVEL, LITERAL};
use crate::heap::*;
use crate::info::inf;
use crate::kernel::*;

/// One question: f, and x: the argument's node; for a variable its number, with the node of its domain.
#[derive(Clone, Copy, PartialEq)]
pub struct Ask {
    pub f: u32,
    pub x: u32,
    pub dom: u32,
}
#[derive(Default)]
pub struct Cross {
    seen: IdMap<u64, (u32, Vec<Ask>)>,
    last: Vec<(u64, Ask)>, // questions of any key
    pub consts: Vec<u32>,  // nodes of visible constants
    pub fuzzed: u64,
    pub fuzzed_yes: u64,
    pub twisted: u64,
    pub twisted_yes: u64,
    pub tweaked: u64,
    pub tweaked_yes: u64,
    pub mixed: u64,
    pub mixed_yes: u64,
    pub judged: u64,
    pub alone: u64, // a yes of the machine code that the plain code did not give a pass before
    pub crossed: u64,
    pub crossed_yes: u64,
    pub more: u64,
    pub more_yes: u64,
    pub moved: u64,
    pub moved_yes: u64,
    pub placed: u64,
    pub both: u64,
    pub mlast: Vec<(u32, u32, u32, u32)>,
    pub by_hand: u64,      // answers that are the same by hand (`by_hand`)
    pub by_hand_more: u64, // the run says no where by hand it is yes: a table is full, a lifted term too large
    pub by_hand_open: u64, // by hand it is not known
}
static mut CROSS: Option<Cross> = None;
pub fn cross() -> &'static mut Cross {
    unsafe { (*std::ptr::addr_of_mut!(CROSS)).get_or_insert_with(Cross::default) }
}
extern "C" {
    fn mmap(at: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn mremap(old: *mut u8, old_len: usize, len: usize, flags: i32, at: *mut u8) -> *mut u8;
}
/// The judge asks about spines with nodes of the engine, whose numbers are 2^31 or more. The machine code of a program
/// takes a number for one with a sign, and looks for such a node below all others (`BELOW`). So here the engine's
/// records are one piece of memory that is seen at both places: the machine code that is asked is the one of the normal
/// build.
/// end: the engine's next node. Called before the first question.
pub unsafe fn map_engine_below(end: u32) {
    static mut DONE: bool = false;
    if std::mem::replace(&mut *std::ptr::addr_of_mut!(DONE), true) {
        return;
    }
    let (below, first) = ((BASE - BELOW) as *mut Rec, rec(E0));
    // PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED_NOREPLACE
    if mmap(below as *mut u8, BELOW, 3, 0x1 | 0x20 | 0x4000 | 0x10_0000, -1, 0) != below as *mut u8 {
        limit("cannot reserve memory")
    }
    // the nodes that are there; and the last ones, where the engine's loop has the mark at which it stops
    const ALL: usize = BELOW / std::mem::size_of::<Rec>();
    for n in (0..(number_of(end) - number_of(E0)) as usize).chain(ALL - 16..ALL) {
        *below.add(n) = *first.add(n)
    }
    // the same memory once more (old length 0), in the place of the engine's own: MREMAP_MAYMOVE | MREMAP_FIXED
    if mremap(below as *mut u8, 0, BELOW, 1 | 2, first as *mut u8) != first as *mut u8 {
        limit("cannot reserve memory")
    }
}
/// Spines kept for a key, and how many checks of a key are crossed before only every 64th is.
const KEEP: usize = 4;
const ALL: u32 = 40;

impl Kernel {
    /// `LKE_AUDIT_PART=i/n`: this run asks about every n-th key only, and makes its own share of the pairs at random; n
    /// runs together ask all.
    pub(super) fn audit_mine(&self, key: u64) -> bool {
        let (i, n, ..) = self.en.part;
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 40) as u32 % n == i
    }
    pub(super) fn audit_ask(&mut self, key: u64, q: Ask, yes: bool) {
        if !self.audit_mine(key) {
            return;
        }
        if yes {
            self.audit_judge(key, q)
        }
        let e = cross().seen.entry(key).or_default();
        e.0 += 1;
        if e.0 > ALL && e.0 % 64 != 0 {
            return;
        }
        let old = e.1.clone();
        // the domain with types from elsewhere
        let last = cross().last.clone();
        for &(k2, o) in last.iter() {
            let (k3, c) = (key >> 32 << 32 | k2 & 0xffff_ffff, Ask { f: q.f, ..o });
            cross().mixed += 1;
            if self.audit_run(k3, c) {
                cross().mixed_yes += 1;
                self.audit_judge(k3, c)
            }
        }
        if last.len() < 6 {
            cross().last.push((key, q))
        } else {
            let i = (self.judge_dice() % 6) as usize;
            cross().last[i] = (key, q)
        }
        // near misses
        for i in 0..8 {
            let ctx = key as u32 & 3 == CONTEXT;
            let mut c = q;
            if ctx && i % 4 == 1 {
                c.x += 1
            } else if ctx && i % 4 == 3 {
                c.x = c.x.saturating_sub(1)
            } else if i % 2 == 0 || ctx || key as u32 & 3 != 0 {
                c.f = self.judge_tweak_arg(q.f)
            } else {
                c.x = self.judge_tweak_arg(q.x)
            }
            if c == q {
                continue;
            }
            cross().tweaked += 1;
            if self.audit_run(key, c) {
                cross().tweaked_yes += 1;
                self.audit_judge(key, c)
            }
        }
        for o in &old {
            for c in [Ask { f: q.f, ..*o }, Ask { f: o.f, ..q }] {
                if c == q || c == *o {
                    continue;
                }
                cross().crossed += 1;
                if self.audit_run(key, c) {
                    cross().crossed_yes += 1;
                    self.audit_judge(key, c)
                }
            }
        }
        let v = &mut cross().seen.get_mut(&key).unwrap().1;
        if !v.contains(&q) {
            if v.len() >= KEEP {
                v.remove(0);
            }
            v.push(q)
        }
    }
    /// The declaration belongs to another part, and the machine code alone has gone through its nodes, as in the normal
    /// build. The keys are shared out by themselves: this part asks here, too, about each check whose key is its own,
    /// right and wrong ones, as `pair_block_plain` does.
    pub(super) fn pair_block_others(&mut self, first: u32, last: u32) {
        for n in ids(first, last) {
            let r = nd(n);
            // the machine code met pairs without a program here, as in the normal build; what it calls clean the plain
            // code must call so, too
            if r.flags & F_CLEAN != 0 {
                unsafe { (*rec(n)).flags &= !F_CLEAN }
                self.pair_node(n);
                if nd(n).flags & F_CLEAN == 0 {
                    limit(&format!("AUDIT: pair: node {n} is clean by the machine code alone"))
                }
            }
            if r.tag != APP || r.c == 0 {
                continue;
            }
            let x = nd(r.b);
            let b = match x.tag {
                APP | CONST if x.c != 0 => x.c,
                SORT => LEVEL,
                NAT | STR | BYTES => LITERAL,
                _ if r.flags & F_ARG != 0 => {
                    limit(&format!("AUDIT: pair: node {n} is settled, and the type of its argument is not at hand"))
                }
                _ => continue,
            };
            let key = (nd(nd(r.a).c).a as u64) << 32 | b as u64;
            if b & 3 == 0 && !self.audit_mine(key) {
                continue;
            }
            // a yes of the machine code alone: see `pair_block`
            if !self.settle_node(r) && r.flags & F_ARG != 0 {
                cross().alone += 1;
                self.audit_judge(key, Ask { f: r.a, x: r.b, dom: 0 })
            }
        }
    }
    pub(super) fn audit_run(&mut self, key: u64, c: Ask) -> bool {
        unsafe {
            if key as u32 & 3 == CONTEXT {
                self.one_sided::<false>(c.f, (key >> 32) as u32, c.dom, c.x + 1)
            } else {
                settle(self, key, c.f, c.x)
            }
        }
    }
    pub(super) fn audit_judge(&mut self, key: u64, q: Ask) {
        cross().judged += 1;
        let (a, mode) = ((key >> 32) as u32, key as u32 & 3);
        let a = self.audit_under(a, q.f);
        let b = match mode {
            0 => self.audit_under(key as u32, q.x),
            LEVEL => {
                let l = self.audit_succ(q.x);
                self.mk_sort(l)
            }
            LITERAL => {
                let n = match nd(q.x).tag {
                    NAT => self.pre.nat,
                    STR => self.pre.string,
                    _ => self.pre.byte_array,
                };
                self.mk_const(n, 0)
            }
            _ => self.judge_opaque(q.dom, q.x + 1),
        };
        let (a, b) = if mode == CONTEXT { (self.audit_peel(a), self.audit_peel(b)) } else { (a, b) };
        if !self.judge_same(a, b) {
            limit(&format!(
                "AUDIT: pair: a program said yes to different terms: key {key:x} f {} x {} dom {}: {} and {}",
                q.f,
                q.x,
                q.dom,
                self.judge_show(a, 6),
                self.judge_show(b, 6)
            ));
        }
    }
    fn audit_succ(&mut self, x: u32) -> LevelId {
        self.lv.mk(crate::level::LNode::Succ(nd(x).a))
    }
    /// The node t of the head constant's type under the arguments and levels of the spine n.
    fn audit_under(&mut self, t: u32, n: u32) -> u32 {
        let (h, args) = self.spine(n);
        let args: Vec<u32> = args.iter().map(|&x| self.judge_opaque(x, 0)).collect();
        let ps = self.lv.params(inf(nd(h).a).up).to_vec();
        let t = self.inst_levels(t, &ps, nd(h).b);
        self.instantiate_rev(t, &args)
    }

    // --------------------------------------------------------------------------------------------- pairs made at
    // random
    /// Take a term t of the file. A and B are t with some subterms and levels replaced by variables and parameters,
    /// each in its own way; the spines hold what was taken out. So the types are equal, and mostly the program says so.
    /// Then patterns and spines are changed in one place and asked again. All that is made here are nodes of the
    /// engine: the programs are thrown away at the end.
    pub fn audit_fuzz(&mut self, last: u32) {
        let rounds = std::env::var("LKE_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(30_000u32);
        if cross().consts.len() < 50 {
            return;
        }
        let (i, n, ..) = self.en.part;
        if n > 1 {
            self.judge_seed(i)
        }
        // terms of the whole file at other declarations' constants: a level parameter may be one that the constant does
        // not have (as in `audit_walk`)
        crate::level::KEEPS.set(true);
        for _ in 0..rounds / n {
            let t = id_of(1 + self.judge_dice() % (number_of(last) - 1));
            if !matches!(nd(t).tag, APP | PI | LAM | LET | PROJ | SORT | CONST) || self.audit_size(t, 80) >= 80 {
                continue;
            }
            let pick = |k: &mut Kernel| {
                let i = k.judge_dice() as usize % cross().consts.len();
                cross().consts[i]
            };
            let (hf, hx) = (pick(self), pick(self));
            let mut fs = vec![];
            let a = self.audit_abstract(t, 0, hf, &mut fs);
            // the last argument is variable 0
            fs.reverse();
            let f = self.mk_apps(hf, &fs);
            let ctx = self.judge_dice() % 3 == 0 && (nd(t).mask & 1 == 0 && nd(t).flags & F_WIDE == 0);
            let (key, q, b, xs);
            if ctx {
                b = self.judge_lower(t, 0);
                xs = vec![];
                key = (a as u64) << 32 | (b | CONTEXT) as u64;
                q = Ask { f, x: 0, dom: b };
            } else {
                let mut v = vec![];
                b = self.audit_abstract(t, 0, hx, &mut v);
                v.reverse();
                let x = self.mk_apps(hx, &v);
                xs = v;
                key = (a as u64) << 32 | b as u64;
                q = Ask { f, x, dom: 0 };
            }
            cross().fuzzed += 1;
            if self.audit_run(key, q) {
                cross().fuzzed_yes += 1;
                self.audit_judge(key, q)
            }
            for _ in 0..8 {
                let (mut key, mut q) = (key, q);
                match self.judge_dice() % 4 {
                    0 => {
                        let a =
                            if self.judge_dice() % 3 == 0 { self.judge_tweak_var(a) } else { self.judge_tweak(a, 0) };
                        if nd(a).range as usize > fs.len() {
                            continue;
                        }
                        key = (a as u64) << 32 | key as u32 as u64
                    }
                    1 if !ctx => {
                        let b =
                            if self.judge_dice() % 3 == 0 { self.judge_tweak_var(b) } else { self.judge_tweak(b, 0) };
                        if nd(b).range as usize > xs.len() {
                            continue;
                        }
                        key = key >> 32 << 32 | b as u64
                    }
                    1 => {
                        let b =
                            if self.judge_dice() % 3 == 0 { self.judge_tweak_var(b) } else { self.judge_tweak(b, 0) };
                        q.dom = b;
                        key = key >> 32 << 32 | (b | CONTEXT) as u64;
                    }
                    2 => q.f = self.judge_tweak_arg(f),
                    _ if !ctx => q.x = self.judge_tweak_arg(q.x),
                    _ => q.x = 1 + self.judge_dice() % 2,
                }
                cross().twisted += 1;
                if self.audit_run(key, q) {
                    cross().twisted_yes += 1;
                    self.audit_judge(key, q)
                }
            }
        }
        crate::level::KEEPS.set(false);
        forget();
        super::one::forget_one();
    }
    fn audit_size(&self, n: u32, max: u32) -> u32 {
        let r = nd(n);
        let kid = |m: u32, left: u32| if left == 0 { 0 } else { self.audit_size(m, left) };
        let mut s = 1;
        let ks: &[u32] = match r.tag {
            APP | LAM | PI => &[r.a, r.b],
            LET => &[r.a, r.b, r.c],
            PROJ => &[r.c],
            _ => &[],
        };
        for &k in ks {
            if s >= max {
                return s;
            }
            s += kid(k, max - s)
        }
        s
    }
    /// n, d binders inside, with variables of the context and here and there a subterm replaced by variables that stand
    /// for the new entries of `out`, and levels that the head h has replaced by its parameters.
    fn audit_abstract(&mut self, n: u32, d: u32, h: u32, out: &mut Vec<u32>) -> u32 {
        let r = *nd(n);
        let z = self.judge_dice();
        // nothing below names one of the d binders
        let free = d == 0 || r.flags & F_WIDE == 0 && d < 64 && r.mask & ((1 << d) - 1) == 0;
        if r.tag == BVAR && r.a >= d || free && out.len() < 20 && z % 7 == 0 {
            let x = (0..d).fold(n, |x, _| self.judge_lower(x, 0));
            let i = out.iter().position(|&y| y == x && z >> 8 & 3 != 0).unwrap_or(out.len());
            if i == out.len() {
                out.push(x)
            }
            return self.mk_bvar(d + i as u32);
        }
        let ps = self.lv.params(inf(nd(h).a).up).to_vec();
        let ls = self.lv.list(nd(h).b).to_vec();
        let mut level = |k: &mut Kernel, l: u32| {
            if k.judge_dice() % 4 == 0 && !k.lv.has_param(l) {
                return l;
            }
            if let crate::level::LNode::Succ(m) = k.lv.get(l) {
                if let Some(i) = ls.iter().position(|&x| x == m) {
                    let p = k.lv.mk(crate::level::LNode::Param(ps[i]));
                    return k.lv.mk(crate::level::LNode::Succ(p));
                }
            }
            match ls.iter().position(|&x| x == l) {
                Some(i) => k.lv.mk(crate::level::LNode::Param(ps[i])),
                None => 0,
            }
        };
        match r.tag {
            APP => {
                let a = self.audit_abstract(r.a, d, h, out);
                let b = self.audit_abstract(r.b, d, h, out);
                self.mk_app(a, b)
            }
            LAM => {
                let a = self.audit_abstract(r.a, d, h, out);
                let b = self.audit_abstract(r.b, d + 1, h, out);
                self.mk_lam(a, b)
            }
            PI => {
                let a = self.audit_abstract(r.a, d, h, out);
                let b = self.audit_abstract(r.b, d + 1, h, out);
                self.mk_pi(a, b)
            }
            LET => {
                let a = self.audit_abstract(r.a, d, h, out);
                let b = self.audit_abstract(r.b, d, h, out);
                let c = self.audit_abstract(r.c, d + 1, h, out);
                self.mk_let(a, b, c)
            }
            PROJ => {
                let c = self.audit_abstract(r.c, d, h, out);
                self.mk_proj(r.a, r.b, c)
            }
            SORT => {
                let l = level(self, r.a);
                self.mk_sort(l)
            }
            CONST if r.b != 0 => {
                let v: Vec<u32> = self.lv.list(r.b).to_vec().iter().map(|&l| level(self, l)).collect();
                let l = self.lv.mk_list(&v);
                self.mk_const(r.a, l)
            }
            _ => n,
        }
    }
}

// ------------------------------------------------------------------------------------------------- a program by hand
/// What a program says when it is taken word by word as the comments of `pair_code.rs` describe it, with nothing of the
/// run: no window, no table of heads, lists, operations or lifted terms, no `rest`, no `same_level`. A level comes from
/// the constant's own list, by the parameter's name; an operation is written down as a level; two levels are compared
/// by `Levels::leq` both ways, which asks for no normal form.
pub struct Hand {
    /// None: a lifted term is too large to say
    pub yes: Option<bool>,
    /// The pairs of levels this program compares, in normal form. When their words differ the run asks whether they are
    /// equal, and it must ask about these.
    pub levels: Vec<(u32, u32)>,
}
/// The pairs of levels the run asked about since the last question.
pub static mut ASKED: Vec<(u32, u32)> = Vec::new();
#[derive(Clone, Copy, PartialEq, Debug)]
enum Place {
    Nothing,
    Level(u32),
    /// a place that holds no level here
    NoLevel,
    Name(u32, u32), // of a slot: which side's head, which slot
}
struct Hands {
    cells: Vec<u32>,
    heads: [u32; 2],
    /// the parameter the program wants in a slot of a head
    names: [[Option<u32>; 8]; 2],
}
/// The node in a word that may be something else; then a record of nothing. Nobody has tested its kind yet, but the
/// program must: the node it was read from is tested, so an answer never rests on such a word.
fn look(n: u32) -> Rec {
    if n & 3 != 0 {
        Rec::default()
    } else {
        *nd(n)
    }
}
impl Hands {
    /// The level that the head of a side has for the parameter that is wanted in slot q.
    fn slot(&self, k: &Kernel, side: u32, q: u32) -> Place {
        let h = nd(self.heads[side as usize]);
        let Some(p) = self.names[side as usize][q as usize] else {
            limit("AUDIT: pair: a level is read from a slot whose name is not tested")
        };
        if h.tag != CONST {
            return Place::NoLevel;
        }
        let i = k.lv.params(inf(h.a).up).iter().position(|&x| x == p);
        i.and_then(|i| k.lv.list(h.b).get(i)).map_or(Place::NoLevel, |&l| Place::Level(l))
    }
    /// Word q of the record of a side's head.
    fn head(&self, k: &mut Kernel, side: u32, q: u32) -> Place {
        match q {
            0..=7 => self.slot(k, side, q),
            8..=15 => Place::Name(side, q - 8),
            16..=23 => match self.slot(k, side, q - 16) {
                Place::Level(l) => Place::Level(k.lv.mk(crate::level::LNode::Succ(l))),
                p => p,
            },
            _ => limit("AUDIT: pair: a program reads a word of a head that is no level"),
        }
    }
    /// The word at (cell c) + o.
    fn at(&self, k: &mut Kernel, c: u32, o: u32) -> Place {
        if o >= W_LISTS {
            let (j, ls) = ((o - W_LISTS) >> 26, self.cells[c as usize]);
            return k.lv.list(ls).get(j as usize).map_or(Place::NoLevel, |&l| Place::Level(l));
        }
        if o >= W_HEADS {
            if c != C_HEAD && c != C_HEAD + 1 {
                limit("AUDIT: pair: a word of a head is read by a number that is no head's")
            }
            return self.head(k, c - C_HEAD, (o - W_HEADS) >> ROW_H);
        }
        if c != C_ZERO {
            limit("AUDIT: pair: a level is read from no place of a program")
        }
        match o {
            C_ZERO => Place::Nothing,
            _ if self.cells[o as usize] == u32::MAX => Place::NoLevel,
            _ => Place::Level(self.cells[o as usize]),
        }
    }
    /// The program's names, before anything else is read.
    fn wants(&mut self, l: Place, r: Place, is: u32) -> Option<bool> {
        let (side, q) = match (l, r) {
            (Place::Name(s, q), Place::Nothing) | (Place::Nothing, Place::Name(s, q)) => (s, q),
            (Place::Name(..), _) | (_, Place::Name(..)) => {
                limit("AUDIT: pair: a slot's name is compared with another place")
            }
            _ => return None,
        };
        self.names[side as usize][q as usize] = Some(is);
        let h = nd(self.heads[side as usize]);
        Some(h.tag == CONST && h.b != 0 && is >> 31 == 0)
    }
}
impl Kernel {
    fn hand_equal(&mut self, l: Place, r: Place, is: u32, h: &mut Hand) -> bool {
        // a constant is the level of the side that has no place
        let (l, r) = match (l, r) {
            (Place::Nothing, Place::Nothing) if is == 0 => return true,
            (Place::Nothing, Place::Nothing) if is == 1 << 31 => return false, // `each_equality` in what fills a block
            (Place::Nothing, Place::Nothing) => limit("AUDIT: pair: a constant is compared with nothing"),
            (Place::Nothing, r) => (Place::Level(is), r),
            (l, Place::Nothing) => (l, Place::Level(is)),
            _ if is << 1 != 0 => limit("AUDIT: pair: a constant between two places"),
            _ if is != 0 => return false, // `each_equality`
            _ => (l, r),
        };
        let (Place::Level(l), Place::Level(r)) = (l, r) else { return false };
        if (l | r) >> 31 != 0 {
            return false;
        }
        h.levels.push((self.lv.canon(l), self.lv.canon(r)));
        self.lv.leq(l, r) && self.lv.leq(r, l)
    }
    /// n is v with every loose variable raised by e. None: more than 20,000 pairs.
    fn hand_lift(&self, n: u32, v: u32, e: u32) -> Option<bool> {
        let (mut left, mut seen) = (vec![(n, v, 0u32)], IdSet::default());
        while let Some((n, v, d)) = left.pop() {
            if !seen.insert(((n as u64) << 32 | v as u64) ^ (d as u64) << 50) {
                continue;
            }
            if seen.len() > 20_000 {
                return None;
            }
            let (p, q) = (nd(n), nd(v));
            if p.tag != q.tag {
                return Some(false);
            }
            match p.tag {
                BVAR => {
                    if p.a != if q.a < d { q.a } else { q.a + e } {
                        return Some(false);
                    }
                }
                APP => left.extend([(p.a, q.a, d), (p.b, q.b, d)]),
                LAM | PI => left.extend([(p.a, q.a, d), (p.b, q.b, d + 1)]),
                LET => left.extend([(p.a, q.a, d), (p.b, q.b, d), (p.c, q.c, d + 1)]),
                PROJ if p.a == q.a && p.b == q.b => left.push((p.c, q.c, d)),
                _ if n == v => {}
                _ => return Some(false),
            }
        }
        Some(true)
    }
    /// The terms of a program for f and x have been said to hold or not, and so on: see `Hand`.
    pub(super) unsafe fn by_hand(&mut self, e: &Ent, f: u32, x: u32) -> Hand {
        let mut h = Hand { yes: Some(false), levels: vec![] };
        let small = match e.kind & 255 {
            0 => return h,
            1 => {
                h.yes = Some(true);
                return h;
            }
            SMALL => true,
            _ => false,
        };
        let mut z = Hands { cells: vec![0; CEND], heads: [nd(f).head, nd(x).head], names: [[None; 8]; 2] };
        let mut equalities: Vec<(Place, Place, u32)> = vec![];
        let mut lifts: Vec<(u32, u32, u32)> = vec![];
        // the names first: a slot is asked for its level by the name that the program wants there
        let mut named = true;
        if small {
            let o = *(e.off as usize as *const Small);
            let args = |mut n: u32| {
                std::array::from_fn::<u32, 15, _>(|_| {
                    let b = if nd(n).tag == APP { nd(n).b } else { 0 };
                    n = if nd(n).tag == APP { nd(n).a } else { 0 };
                    b
                })
            };
            let (a, b) = (args(f), args(x));
            let arg = |v: &[u32; 15], c: u32| (c != NO_BYTES).then(|| v[(c & 255) as usize / 4]);
            for i in 0..4 {
                let holds = match (arg(&a, o.f[i]), arg(&b, o.x[i])) {
                    (None, None) => o.is[i] == 0,
                    (Some(n), None) | (None, Some(n)) => n == o.is[i],
                    (Some(n), Some(m)) => n == m && o.is[i] == 0,
                };
                if !holds {
                    return h;
                }
            }
            if e.kind >> 16 & 1 != 0 {
                for round in 0..2 {
                    for i in 0..8 {
                        let is_name = o.lf[i] / 8 == 1 || o.lx[i] / 8 == 1;
                        if is_name != (round == 0) {
                            continue;
                        }
                        let word = |k: &mut Kernel, side: u32, q: u8| match q {
                            31 => Place::Nothing,
                            _ => z.head(k, side, q as u32),
                        };
                        let (l, r) = (word(self, 0, o.lf[i]), word(self, 1, o.lx[i]));
                        match z.wants(l, r, o.lis[i]) {
                            Some(is) => named &= is,
                            None => equalities.push((l, r, o.lis[i])),
                        }
                    }
                }
            }
        } else {
            let o = *(e.off as usize as *const Prog);
            z.cells[..4].copy_from_slice(&[nd(f).a, nd(f).b, nd(x).a, nd(x).b]);
            // four visits a layer, two words each
            let layers = (e.off as usize as *const [u16; 4]).sub(o.layers as usize);
            for t in 0..o.layers as usize {
                for (i, c) in (*layers.add(t)).into_iter().enumerate() {
                    if c as usize >= 8 * (t + 1) {
                        limit("AUDIT: pair: a visit reads a cell that is not there yet")
                    }
                    let n = look(z.cells[c as usize]);
                    z.cells[8 * (t + 1) + 2 * i] = n.a;
                    z.cells[8 * (t + 1) + 2 * i + 1] = n.b;
                }
            }
            let consts = (e.off as usize + std::mem::size_of::<Prog>()) as *const Consts;
            let pairs = consts.add((o.s + o.k) as usize) as *const Pairs;
            let mut holds = true;
            for i in 0..8 * (o.s + o.k) as usize {
                let b = &*consts.add(i / 8);
                let (w, is) = (z.cells[b.at[i % 8] as usize], b.is[i % 8]);
                holds &= if i < 8 * o.s as usize { look(w).tag as u32 | (look(w).nargs as u32) << 16 == is } else { w == is }
            }
            for i in 0..8 * (o.c + o.o) as usize {
                let b = &*pairs.add(i / 8);
                let (l, r, is) = (b.l[i % 8] as u32, b.r[i % 8] as u32, b.is[i % 8]);
                let (v, w) = (z.cells[l as usize], z.cells[r as usize]);
                holds &= if i >= 8 * o.c as usize {
                    // the filler of a last block: node 0 has no arguments, like itself
                    let (n, m) = (look(v), look(w));
                    n.tag as u32 == is & 255 && n.nargs as u32 == m.nargs as u32 + (is >> 16) && n.nargs != 255
                } else if r == C_ZERO {
                    v == is
                } else if l == C_ZERO {
                    w == is
                } else {
                    v == w && is == 0
                }
            }
            if !holds {
                return h;
            }
            let ops = o.levels as usize as *const LevelOp;
            let blocks = ops.add(o.ops as usize) as *const Levels8;
            let each: Vec<(u32, u32, u32, u32, u32)> = (0..8 * o.lv as usize)
                .map(|i| {
                    let (b, j) = (&*blocks.add(i / 8), i % 8);
                    let r = if b.r[j] == NO_BYTES { C_ZERO } else { C_HEAD + (b.r[j] & 255) / 4 };
                    (b.l[j] as u32, b.ol[j], r, b.or[j], b.is[j])
                })
                .collect();
            let is_name = |o: u32| (row_head(8)..row_head(16)).contains(&o);
            for &(c, o, c2, o2, is) in each.iter().filter(|e| is_name(e.1) || is_name(e.3)) {
                let (l, r) = (z.at(self, c, o), z.at(self, c2, o2));
                named &= z.wants(l, r, is) == Some(true)
            }
            for i in 0..o.ops as usize {
                let m = *ops.add(i);
                let mut one = |c: u16, o: u32, is: u32| match z.at(self, c as u32, o) {
                    Place::Nothing => Some(is),
                    Place::Level(l) if is == 0 => Some(l),
                    Place::NoLevel => None,
                    _ => limit("AUDIT: pair: an operation on a name, or on a place and a constant"),
                };
                let (l, r) = (one(m.bx, m.ox, m.cx), one(m.by, m.oy, m.cy & OFF));
                use crate::level::LNode;
                z.cells[m.to as usize] = match (l, r) {
                    (Some(l), Some(r)) => self.lv.mk(match m.cy >> 28 {
                        1 => LNode::Succ(l),
                        2 => LNode::Max(l, r),
                        3 => LNode::IMax(l, r),
                        _ => limit("AUDIT: pair: an operation that is none"),
                    }),
                    _ => u32::MAX,
                }
            }
            for &(c, o, c2, o2, is) in each.iter().filter(|e| !is_name(e.1) && !is_name(e.3)) {
                equalities.push((z.at(self, c, o), z.at(self, c2, o2), is))
            }
            for i in 0..o.nlifts as usize {
                let m = *(o.lifts as usize as *const Lifted).add(i);
                lifts.push((z.cells[m.x as usize], z.cells[m.v as usize], m.by))
            }
        }
        let mut holds = named;
        for (l, r, is) in equalities {
            holds &= self.hand_equal(l, r, is, &mut h)
        }
        h.yes = Some(holds);
        for (n, v, by) in lifts {
            match self.hand_lift(n, v, by) {
                Some(true) => {}
                Some(false) => h.yes = Some(false),
                None if h.yes == Some(true) => h.yes = None,
                None => {}
            }
        }
        h
    }
    /// The run said `yes`. By hand it must be the same, and the levels it asked about are levels of this program.
    pub(super) fn hand_check(&mut self, h: &Hand, yes: bool, who: &str, q: (u64, u32, u32)) {
        let asked = unsafe { std::mem::take(&mut *std::ptr::addr_of_mut!(ASKED)) };
        for (l, r) in asked {
            // a sort's node has its level as the file wrote it
            let a = (self.lv.canon(l), self.lv.canon(r));
            if !h.levels.contains(&a) && !h.levels.contains(&(a.1, a.0)) {
                limit(&format!(
                    "AUDIT: pair: {who} compares two levels the program does not name: {a:?}, not one of {:?}: {q:x?}",
                    h.levels
                ))
            }
        }
        let c = cross();
        match h.yes {
            Some(b) if b == yes => c.by_hand += 1,
            Some(false) => limit(&format!("AUDIT: pair: {who} says yes, and by hand the program says no: {q:x?}")),
            Some(true) => c.by_hand_more += 1,
            None => c.by_hand_open += 1,
        }
    }
}
/// Words that are no level: each belongs to one list or one head's record. Two lists that have no levels here must not
/// look equal.
pub fn no_level_word(w: u32, whose: (u32, u32)) {
    static mut WHOSE: Option<IdMap<u32, (u32, u32)>> = None;
    let m = unsafe { (*std::ptr::addr_of_mut!(WHOSE)).get_or_insert_with(IdMap::default) };
    if w >> 31 != 0 && *m.entry(w).or_insert(whose) != whose {
        limit("AUDIT: pair: one word stands for two places that hold no level")
    }
}
