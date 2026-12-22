//! Programs: their tables and how they are run.
//!
//! One array of 32-bit words. Its first `CEND` words are the *cells* of the check that runs: the last arguments of both
//! spines, inner spines, levels by slot of the parameter's name. The words from `FIRST` on are programs. A program is a
//! list of fetches, then blocks of eight equalities between two words (a cell, or a constant that stands in the
//! program), all of which must hold.
//!
//! A fetch steps through nodes before it knows what they are: every `nd(u32)` can be read (`clo::FREE`), and nothing
//! fetched counts unless the equality on kind and number of arguments (`SIG`) of the same fetch holds too.
use super::compile::Sc;
use super::run::*;
use crate::heap::*;
use crate::info::*;
use crate::kernel::*;
use crate::level::LNode;
use std::arch::x86_64::*;
use std::ptr::{addr_of, addr_of_mut};

/// The build `--cfg tiny` has tables so small that the small tests fill and empty them all the time; `--cfg tiny_pair`
/// only those of this module, so that long runs get through.
pub const TINY: bool = cfg!(any(tiny, tiny_pair));
const fn bits(b: u32, tiny: u32) -> u32 {
    if TINY {
        tiny
    } else {
        b
    }
}
pub const CB: u32 = bits(21, 3); // program cache: entries of 16 bytes
const WORDS: usize = if TINY { FIRST as usize + ROOM + 3000 } else { 1 << 26 };
/// The longest program is shorter.
const ROOM: usize = 8192;
const LISTB: u32 = bits(20, 5);
pub const LAST: usize = (1 << LISTB) - 1;
pub const HEADB: u32 = bits(19, 4);
pub const OPB: u32 = bits(16, 2);
const LIFTB: u32 = bits(18, 2);
// of the left head, then of the right: 8 levels by slot, 8 parameter names, 8 successors of the levels
pub const CL: u32 = 8;
pub const CA: u32 = 56; // left spine, argument j from the end
pub const CX: u32 = 120; // right spine; or the variables of the domain, by slot
pub const CN: u32 = 184; // inner spines
pub const CEND: u32 = 1024;
pub const FIRST: u32 = 1 << 16;
/// From here on a word is no level: one with a larger number has no word, whoever meets it gives up. What stands in its
/// place has bit 31, and two such words that are compared are never equal: `1 << 31` and the head (`no_head`) or the
/// list and position (`see_const`), bit 30 and a count (`level_op2`).
pub const NOLEVEL: u32 = if TINY { 96 } else { 1 << 28 };
/// Kind and number of arguments in the last word of a record.
pub const SIG: u32 = 0x00ff_00ff;

pub const F_LV: u32 = 1 << 31; // the levels of the heads are needed
pub const F_SU: u32 = 1 << 30; // and their successors
pub const OFF: u32 = (1 << 28) - 1;

#[repr(C, align(64))]
pub struct Al<T>(pub T);
/// off: first word of the program, flags above. kind: 0 no answer, 1 always equal, 2 general, 3.. one block of
/// equalities (`run`).
#[repr(C, align(16))]
#[derive(Clone, Copy)]
pub struct Ent {
    pub key: u64, // 0: empty (no node has the id 0)
    pub off: u32,
    pub kind: u32,
}
/// Of a head constant with levels: levels, names, successors, each by slot; then its substitution (`Levels::sub`).
#[repr(C, align(32))]
#[derive(Clone, Copy)]
pub struct Head(pub [u32; 32]);
#[repr(C, align(16))]
#[derive(Clone, Copy)]
pub struct LOp {
    pub key: u64, // 0: empty (operations are 1 to 3)
    pub r: u32,
    z: u32,
}
pub static mut CODE: Al<[u32; WORDS]> = Al([0; WORDS]);
pub static mut CACHE: Al<[Ent; 1 << CB]> = Al([Ent { key: 0, off: 0, kind: 0 }; 1 << CB]);
/// By level list: its first eight levels. The last entry stands for all lists that have none, and holds no level.
pub static mut LISTS: Al<[[u32; 8]; 1 << LISTB]> = Al([[0; 8]; 1 << LISTB]);
pub static mut HEADS: Al<[Head; 1 << HEADB]> = Al([Head([0; 32]); 1 << HEADB]);
pub static mut OPS: Al<[LOp; 1 << OPB]> = Al([LOp { key: 0, r: 0, z: 0 }; 1 << OPB]);
/// Lifted terms found equal: (node, node), by how much (from 1).
static mut LIFT: Al<[(u64, u64); 1 << LIFTB]> = Al([(0, 0); 1 << LIFTB]);
/// The file's node for variable i; 0: there is none yet.
pub const BVS: usize = 1 << 17;
pub static mut BV: Al<[u32; BVS]> = Al([0; BVS]);

#[derive(Default, Clone, Copy, Debug)]
pub struct Stat {
    pub asked: u64,
    pub settled: u64,
    pub ctx: u64,
    pub ctx_settled: u64,
    pub miss: u64,
    pub ctx_miss: u64,
    pub restarts: u64,
    pub by_level: u64,
    pub ops: u64,
    pub lifts: u64,
    pub stop: [u64; 16],
}
pub struct St {
    pub clen: usize,
    heads: IdMap<(u32, u32), u32>,
    nheads: u32,
    slots: IdMap<NameId, u32>, // of a parameter's name
    lists: Vec<bool>,
    /// file nodes of `Nat`, `String`, `ByteArray`, once literals are allowed
    pub lits: [u32; 3],
    pub st: Stat,
}
static mut ST: Option<St> = None;
/// Counts of what happened: only the audit build has them, they cost some instructions a question.
pub const COUNT: bool = cfg!(audit);
#[inline(always)]
pub fn st() -> &'static mut St {
    unsafe {
        let s = &mut *addr_of_mut!(ST);
        if s.is_none() {
            start(s)
        }
        s.as_mut().unwrap_unchecked()
    }
}
#[cold]
#[inline(never)]
fn start(s: &mut Option<St>) {
    *s = Some(St {
        clen: FIRST as usize,
        heads: Default::default(),
        nheads: 1,
        slots: Default::default(),
        lists: vec![],
        lits: [0; 3],
        st: Stat::default(),
    });
    unsafe {
        if !same_places() {
            limit("pair: the machine code reads at other addresses")
        }
        HEADS.0[0] = no_head(0);
        LISTS.0[LAST] = [1 << 31 | 0x3fff_ffff; 8];
    }
}
/// Words that are no levels and no names, others in every entry.
fn no_head(i: u32) -> Head {
    let mut h = Head([1 << 31 | i; 32]);
    h.0[24] = 0;
    h
}
#[inline(always)]
pub fn cells() -> *mut u32 {
    addr_of_mut!(CODE) as *mut u32
}
#[inline(always)]
pub fn head_of(n: u32) -> &'static Head {
    // the head of a spine with a td is a CONST that `see_const` has met
    unsafe { &(*addr_of!(HEADS)).0[(*stamp(nd(n).head) & ((1 << HEADB) - 1)) as usize] }
}

// ------------------------------------------------------------------------------------------------- tables filled while
// nodes come in
impl Kernel {
    /// n is a CONST of the file with levels: its list, and, when the constant is visible, the levels by slot. What has
    /// no room is left out, and who reads it can tell: a list without an entry is read as the last one, a constant
    /// without a stamp has 0.
    #[inline(never)]
    pub(super) fn see_const(&mut self, n: u32) {
        let s = st();
        let (name, ls) = (nd(n).a, nd(n).b);
        if ls as usize >= s.lists.len() {
            s.lists.resize(ls as usize * 2 + 64, false)
        }
        if !s.lists[ls as usize] {
            let mut e = [0; 8];
            for (i, x) in e.iter_mut().enumerate() {
                *x = 1 << 31 | (ls << 3 | i as u32) & 0x3fff_ffff
            }
            for (i, x) in e.iter_mut().enumerate() {
                // levels stand here in normal form, as everywhere in `pair`: equal levels nearly always have equal
                // numbers
                let Some(&l) = self.lv.list(ls).get(i) else { break };
                let l = self.lv.canon(l);
                if l < NOLEVEL {
                    *x = l
                }
            }
            if (ls as usize) < LAST {
                unsafe { LISTS.0[ls as usize] = e }
            }
            s.lists[ls as usize] = true;
        }
        if nd(n).c == 0 {
            return;
        }
        let up = inf(name).up;
        let id = match s.heads.get(&(up, ls)) {
            Some(&i) => i,
            None => {
                let i = self.add_head(up, ls);
                s.heads.insert((up, ls), i);
                i
            }
        };
        // 0: no stamp. A program finds no level for such a constant (`HEADS[0]` has no name in any slot), `pair_sub`
        // makes the substitution
        unsafe { *stamp(n) = id }
    }
    fn add_head(&mut self, up: u32, ls: u32) -> u32 {
        let s = st();
        let id = s.nheads;
        if id >> HEADB != 0 {
            return 0;
        }
        let mut h = no_head(id);
        for i in 0..self.lv.params(up).len().min(self.lv.list(ls).len()) {
            let (p, l) = (self.lv.params(up)[i], self.lv.list(ls)[i]);
            // a slot for each name, the same in every list that has room for it there
            let fresh = s.slots.len() as u32;
            let mut q = *s.slots.entry(p).or_insert(fresh) as usize & 7;
            for _ in 0..8 {
                if h.0[8 + q] >> 31 != 0 {
                    let l = self.lv.canon(l);
                    let su = self.lv.mk(LNode::Succ(l));
                    let su = self.lv.canon(su);
                    if l >= NOLEVEL || su >= NOLEVEL {
                        return 0;
                    }
                    h.0[q] = l;
                    h.0[8 + q] = p;
                    h.0[16 + q] = su;
                    break;
                }
                q = (q + 1) & 7;
            }
        }
        h.0[24] = self.lv.sub(up, ls);
        unsafe { HEADS.0[id as usize] = h }
        s.nheads += 1;
        id
    }
    /// The substitution of a head: `Levels::sub(its parameters, its levels)`. n: a CONST of the file with td != 0, once
    /// `pair_block` has seen it.
    #[inline(always)]
    pub fn pair_sub(&mut self, n: u32) -> u32 {
        debug_assert!(nd(n).tag == CONST && nd(n).c != 0);
        // 0: `see_const` left none
        if unsafe { *stamp(n) } == 0 {
            return self.sub_of(n);
        }
        head_of(n).0[24]
    }
    #[inline(never)]
    fn sub_of(&mut self, n: u32) -> u32 {
        let r = nd(n);
        if r.b == 0 {
            0
        } else {
            self.lv.sub(inf(r.a).up, r.b)
        }
    }
}

// ------------------------------------------------------------------------------------------------- the run
/// A word of a node's record, where nobody knows yet whether it is a node: what a cell holds may be a number of another
/// kind until all equalities of the program hold. Any 32 bits can be read (`NODES`, `MEMOS` behind it), as the machine
/// code does; a reference to a record needs a node.
#[inline(always)]
unsafe fn word_of(n: u32, i: usize) -> u32 {
    *(rec(n) as *const u32).add(i)
}
const A: usize = 2;
const B: usize = 3;
const _: () = assert!(
    std::mem::offset_of!(Rec, a) == 4 * A
        && std::mem::offset_of!(Rec, b) == 4 * B
        && std::mem::offset_of!(Rec, tag) == 28
);
/// The last N arguments of a spine, from the end; the node that is left.
#[inline(always)]
unsafe fn args_n<const N: usize>(mut e: u32, d: *mut u32) -> u32 {
    let mut i = 0;
    while i < N {
        *d.add(i) = word_of(e, B);
        e = word_of(e, A);
        i += 1;
    }
    e
}
#[cold]
#[inline(never)]
unsafe fn args_long(mut e: u32, m: u32, d: *mut u32) -> u32 {
    for i in 0..m as usize {
        *d.add(i) = word_of(e, B);
        e = word_of(e, A);
    }
    e
}
/// The variables of a domain: slot i holds variable `vs[i]` of the domain, which is variable x + vs[i] of the present
/// context.
#[inline(always)]
unsafe fn vars_n<const N: usize>(x: u32, vs: *const u32, d: *mut u32) {
    let mut i = 0;
    while i < N {
        *d.add(i) = *(addr_of!(BV) as *const u32).add((x + *vs.add(i)) as usize & (BVS - 1));
        i += 1;
    }
}
macro_rules! by_number {
    ($m:expr, $f:ident($($a:expr),*), $long:expr) => {
        match $m { 0 => $f::<0>($($a),*), 1 => $f::<1>($($a),*), 2 => $f::<2>($($a),*), 3 => $f::<3>($($a),*), 4 => $f::<4>($($a),*),
            5 => $f::<5>($($a),*), 6 => $f::<6>($($a),*), 7 => $f::<7>($($a),*), 8 => $f::<8>($($a),*), 9 => $f::<9>($($a),*), 10 => $f::<10>($($a),*),
            11 => $f::<11>($($a),*), 12 => $f::<12>($($a),*), 13 => $f::<13>($($a),*), 14 => $f::<14>($($a),*), 15 => $f::<15>($($a),*), _ => $long }
    };
}
/// LV: 0 none, 1 levels and names, 2 successors too. In a context the right side's levels stand as they are.
#[inline(always)]
unsafe fn copy_levels<const LV: u32, const CTX: bool>(f: u32, x: u32, s: *mut u32) {
    if LV == 0 {
        return;
    }
    let one = |n: u32, d: *mut u32| {
        let p = head_of(n) as *const Head as *const __m256i;
        let d = d as *mut __m256i;
        _mm256_storeu_si256(d, _mm256_load_si256(p));
        _mm256_storeu_si256(d.add(1), _mm256_load_si256(p.add(1)));
        if LV == 2 {
            _mm256_storeu_si256(d.add(2), _mm256_load_si256(p.add(2)))
        }
    };
    one(f, s.add(CL as usize));
    if !CTX {
        one(x, s.add(CL as usize + 24))
    }
}
/// Eight equalities at p: true if all hold.
#[inline(always)]
unsafe fn same(s: *mut u32, p: *const u32) -> bool {
    let l = _mm256_i32gather_epi32::<4>(s as *const i32, _mm256_loadu_si256(p as *const __m256i));
    let r = _mm256_i32gather_epi32::<4>(s as *const i32, _mm256_loadu_si256(p.add(8) as *const __m256i));
    let d = _mm256_xor_si256(l, r);
    _mm256_testz_si256(d, d) != 0
}
/// What the pair `key` = (domain << 32 | type of the argument) says about the spine f and the argument: its node x, or
/// in a context (CTX) the number of the variable + 1 and the domain's variables `vs`. True: equal. False: not known.
#[inline(always)]
pub unsafe fn settle<const CTX: bool>(k: &mut Kernel, key: u64, f: u32, x: u32, vs: *const u32) -> bool {
    let yes = settle_plain::<CTX>(k, key, f, x, vs);
    #[cfg(audit)]
    if !CTX {
        twin_block(k, key, f, x, yes)
    }
    yes
}
/// A pair met for the first time gets no program: making one costs more than the one check it would settle, which the
/// walk makes then as any other. True: it was met before. Two pairs may share a place or a mark: a program is made
/// earlier or later then, no answer depends on it.
#[inline(always)]
pub unsafe fn again(key: u64) -> bool {
    // the build `tiny` makes every program at first sight: forged files whose pair occurs once must still reach it
    if TINY {
        return true;
    }
    const BITS: u32 = 22;
    static mut MET: [u32; 1 << BITS] = [0; 1 << BITS];
    let h = key.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let p = (addr_of_mut!(MET) as *mut u32).add((h >> (64 - BITS)) as usize);
    let mark = h as u32 | 1;
    if *p == mark {
        return true;
    }
    *p = mark;
    false
}
/// The program of a pair is made, or made again.
#[inline(always)]
pub unsafe fn program(k: &mut Kernel, key: u64, f: u32, x: u32) -> *const Ent {
    let ep = (addr_of_mut!(CACHE) as *mut Ent).add(_mm_crc32_u64(0, key) as usize & ((1 << CB) - 1));
    if (*ep).key != key {
        *ep = k.pair_compile(key, f, x)
    }
    ep
}
#[inline(always)]
unsafe fn settle_plain<const CTX: bool>(k: &mut Kernel, key: u64, f: u32, x: u32, vs: *const u32) -> bool {
    let ep = program(k, key, f, x);
    let s = cells();
    let off = (*ep).off;
    macro_rules! arm {
        ($da:literal, $db:literal, $lv:literal) => {{
            args_n::<$da>(f, s.add(CA as usize));
            if CTX {
                vars_n::<$db>(x, vs, s.add(CX as usize))
            } else {
                args_n::<$db>(x, s.add(CX as usize));
            }
            copy_levels::<$lv, CTX>(f, x, s);
            let o = s.add((off & OFF) as usize);
            same(s, o.add(2)) || $lv != 0 && by_levels(k, o.add(2), 0, *o.add(1) & 0xffff)
        }};
    }
    macro_rules! arms { ($($n:literal $da:literal $db:literal $lv:literal),*) => { match (*ep).kind { 0 => false, 1 => true, $($n => arm!($da, $db, $lv),)* 2 => general::<CTX>(k, off, f, x, vs), _ => no_kind() } } }
    arms!(3 0 0 0, 4 0 1 0, 5 0 2 0, 6 0 3 0, 7 0 4 0, 8 1 0 0, 9 1 1 0, 10 1 2 0, 11 1 3 0, 12 1 4 0, 13 2 0 0, 14 2 1 0, 15 2 2 0, 16 2 3 0, 17 2 4 0, 18 3 0 0, 19 3 1 0, 20 3 2 0, 21 3 3 0, 22 3 4 0, 23 4 0 0, 24 4 1 0, 25 4 2 0, 26 4 3 0, 27 4 4 0,
        28 0 0 1, 29 0 1 1, 30 0 2 1, 31 0 3 1, 32 0 4 1, 33 1 0 1, 34 1 1 1, 35 1 2 1, 36 1 3 1, 37 1 4 1, 38 2 0 1, 39 2 1 1, 40 2 2 1, 41 2 3 1, 42 2 4 1, 43 3 0 1, 44 3 1 1, 45 3 2 1, 46 3 3 1, 47 3 4 1, 48 4 0 1, 49 4 1 1, 50 4 2 1, 51 4 3 1, 52 4 4 1,
        53 0 0 2, 54 0 1 2, 55 0 2 2, 56 0 3 2, 57 0 4 2, 58 1 0 2, 59 1 1 2, 60 1 2 2, 61 1 3 2, 62 1 4 2, 63 2 0 2, 64 2 1 2, 65 2 2 2, 66 2 3 2, 67 2 4 2, 68 3 0 2, 69 3 1 2, 70 3 2 2, 71 3 3 2, 72 3 4 2, 73 4 0 2, 74 4 1 2, 75 4 2 2, 76 4 3 2, 77 4 4 2)
}
/// `pair_compile` makes no other kinds than 0 to 77.
#[inline(always)]
unsafe fn no_kind() -> bool {
    #[cfg(any(audit, tiny))]
    limit("AUDIT: pair: a program of no kind");
    #[cfg(not(any(audit, tiny)))]
    std::hint::unreachable_unchecked()
}
/// Any other program. Header: left depth, right depth, fetches, blocks (a byte each); term equalities (16 bits),
/// specials, level operations. The machine code of `pair_run.rs` answers, or it says how far it came and `finish` goes
/// on, or the plain twin runs from the start.
#[inline(always)]
unsafe fn general<const CTX: bool>(k: &mut Kernel, off: u32, f: u32, x: u32, vs: *const u32) -> bool {
    let o = cells().add((off & OFF) as usize);
    // without a context only what `lke_pair_block` leaves comes here, and the audit
    if !CTX {
        let d = fetch_plain::<CTX>(off, f, x, vs);
        return finish(k, o, d, false);
    }
    let r = lke_pair_run_ctx(f as u64, x as u64, o, off, vs);
    #[cfg(audit)]
    if super::audit::TWINS || !k.audit_skip() {
        twins::<CTX>(k, off, f, x, vs, r)
    }
    if r < BAIL {
        return r != 0;
    }
    if r == BAIL {
        let d = fetch_plain::<CTX>(off, f, x, vs);
        return finish(k, o, d, false);
    }
    finish(k, o, (r & !3) as *mut u32, r & 1 != 0)
}
/// Both ways to run a program leave the same cells and give the same answer.
#[cfg(audit)]
unsafe fn twins<const CTX: bool>(k: &mut Kernel, off: u32, f: u32, x: u32, vs: *const u32, r: u64) {
    let s = cells();
    let o = s.add((off & OFF) as usize);
    let was: [u32; CEND as usize] = std::ptr::read(s as *const _);
    let d = fetch_plain::<CTX>(off, f, x, vs);
    let n = d.offset_from(s) as usize;
    // behind these cells the machine code has written the results of level operations
    let now = std::slice::from_raw_parts(s, n);
    if r == 1 || r > BAIL {
        if r > BAIL && r & 1 == 0 && r as *mut u32 != d {
            limit("AUDIT: pair: the machine code stopped at another cell")
        }
        // cells between the parts hold what earlier runs left, the same for both
        if was[..n] != *now {
            limit("AUDIT: pair: the machine code left other cells")
        }
    }
    if r != BAIL {
        let yes = finish(k, o, d, false);
        if r < BAIL && yes != (r == 1) {
            limit("AUDIT: pair: the machine code gives another answer")
        }
        if r & 1 != 0 && r > BAIL && yes != finish(k, o, d, true) {
            limit("AUDIT: pair: the machine code gives other blocks")
        }
    }
    std::ptr::copy_nonoverlapping(was.as_ptr(), s, CEND as usize);
}
/// The question that the plain code answered with `yes`, asked of the machine code: it goes through one node made for
/// that, `f x` with the domain and the type of `key` as td. So the judge's wrong questions, for which the file has no
/// node, reach every shape of a program there, too.
#[cfg(audit)]
pub unsafe fn twin_block(k: &mut Kernel, key: u64, f: u32, x: u32, yes: bool) {
    if key as u32 & 3 != 0 {
        return;
    }
    let id = |i: u32| id_of(number_of(E0) * 2 - 8 + i); // behind every node of the engine
    let node = |i: u32| &mut *rec(id(i));
    *node(1) = Rec { tag: PI, a: (key >> 32) as u32, ..Default::default() };
    *node(2) = Rec { c: id(1), ..*nd(f) };
    *node(3) = Rec { c: key as u32, tag: APP, flags: F_TD | F_OK, ..*nd(x) };
    if nd(x).tag == CONST {
        node(3).tag = CONST
    }
    *node(4) = Rec { tag: APP, a: id(2), b: id(3), c: 1, ..Default::default() };
    let r = lke_pair_block(rec(id(5)), -32);
    let said = match r.at as u64 & 7 {
        END => node(4).flags & F_ARG != 0,
        REST => finish(k, (r.rest >> 32) as *const u32, (r.rest & 0xffff_fffc) as *mut u32, r.rest & 1 != 0),
        BAIL => yes,
        _ => limit("AUDIT: pair: the machine code does not find the program"),
    };
    if said != yes {
        limit(&format!("AUDIT: pair: the machine code says {said}, the plain code {yes}: key {key:x} f {f} x {x}"))
    }
    // Another key's program lies at the same place, one that says yes to everything: the machine code must not take it.
    // No file shows that: in what is well typed the answer to every question would be yes anyway.
    let ep = &mut *(addr_of_mut!(CACHE) as *mut Ent).add(_mm_crc32_u64(0, key) as usize & ((1 << CB) - 1));
    let mine = *ep;
    for other in [key ^ 1, key ^ 1 << 32, key ^ 1 << 63] {
        *ep = Ent { key: other, off: 0, kind: 1 };
        node(4).flags = 0;
        if lke_pair_block(rec(id(5)), -32).at as u64 & 7 != MISS {
            limit("AUDIT: pair: the machine code takes the program of another key")
        }
    }
    *ep = mine;
    // The same for the result of its first level operation: what stands for another one there is as good as nothing.
    let s = cells();
    let o = s.add((mine.off & OFF) as usize);
    if mine.kind != 2 || *o.add(1) >> 24 == 0 {
        return;
    }
    let (w, y) = (*o.add(2 + (*o >> 16 & 255) as usize), *o.add(3 + (*o >> 16 & 255) as usize));
    let op = (*s.add((w & OFF) as usize) as u64) << 32 | (w >> 28 << 28) as u64 ^ *s.add(y as usize) as u64;
    let z = &mut *(addr_of_mut!(OPS) as *mut LOp).add(_mm_crc32_u64(0, op) as usize & ((1 << OPB) - 1));
    let mine = *z;
    let mut none = None;
    for other in [0, op ^ 1, op ^ 1 << 32, op ^ 1 << 63] {
        *z = LOp { key: other, r: 0, z: 0 };
        node(4).flags = 0;
        let r = lke_pair_block(rec(id(5)), -32);
        if *none.get_or_insert((r.at, r.rest)) != (r.at, r.rest) {
            limit("AUDIT: pair: the machine code takes the result of another level operation")
        }
    }
    *z = mine;
}
/// The arguments of both spines, the levels of the heads and the inner spines go to their cells: the next free cell.
#[inline(never)]
unsafe fn fetch_plain<const CTX: bool>(off: u32, f: u32, x: u32, vs: *const u32) -> *mut u32 {
    let s = cells();
    let o = s.add((off & OFF) as usize);
    let h = *o;
    let (da, db) = (h & 255, h >> 8 & 255);
    by_number!(da, args_n(f, s.add(CA as usize)), args_long(f, da, s.add(CA as usize)));
    if CTX {
        by_number!(
            db,
            vars_n(x, vs, s.add(CX as usize)),
            for i in 0..db as usize {
                *s.add(CX as usize + i) = BV.0[(x + *vs.add(i)) as usize & (BVS - 1)]
            }
        )
    } else {
        by_number!(db, args_n(x, s.add(CX as usize)), args_long(x, db, s.add(CX as usize)));
    }
    if off & F_LV != 0 {
        copy_levels::<2, CTX>(f, x, s)
    }
    let mut p = o.add(2) as *const u32;
    let mut d = s.add(CN as usize);
    let pe = p.add((h >> 16 & 255) as usize);
    while p != pe {
        let w = *p;
        p = p.add(1);
        let n = *s.add((w & 0xffff) as usize);
        *d = word_of(n, 7) & SIG;
        let a = d.add(2);
        macro_rules! plain {
            ($m:literal) => {{
                *d.add(1) = args_n::<$m>(n, a);
                d = d.add(2 + $m)
            }};
        }
        macro_rules! head {
            ($m:literal) => {{
                let e = args_n::<$m>(n, a);
                d = levels_at(e, d, $m)
            }};
        }
        // number of arguments, + 16: the end is a constant with levels; 32: a sort
        match w >> 16 {
            0 => plain!(0),
            1 => plain!(1),
            2 => plain!(2),
            3 => plain!(3),
            4 => plain!(4),
            5 => plain!(5),
            6 => plain!(6),
            7 => plain!(7),
            8 => plain!(8),
            9 => plain!(9),
            10 => plain!(10),
            11 => plain!(11),
            12 => plain!(12),
            13 => plain!(13),
            14 => plain!(14),
            15 => plain!(15),
            16 => head!(0),
            17 => head!(1),
            18 => head!(2),
            19 => head!(3),
            20 => head!(4),
            21 => head!(5),
            22 => head!(6),
            23 => head!(7),
            24 => head!(8),
            25 => head!(9),
            26 => head!(10),
            27 => head!(11),
            28 => head!(12),
            29 => head!(13),
            30 => head!(14),
            31 => head!(15),
            32 => {
                *d.add(1) = word_of(n, A);
                d = d.add(2)
            }
            w => {
                // long: 64 + 2 m + (with levels)
                let m = (w - 64) >> 1;
                let e = args_long(n, m, a);
                if w & 1 != 0 {
                    d = levels_at(e, d, m as usize)
                } else {
                    *d.add(1) = e;
                    d = d.add(2 + m as usize)
                }
            }
        }
    }
    d
}
/// What is left of a program when its fetches are done; d: the next free cell. blocks: the level operations are done
/// and all blocks hold.
#[inline(never)]
pub unsafe fn finish(k: &mut Kernel, o: *const u32, mut d: *mut u32, blocks: bool) -> bool {
    let s = cells();
    let (h, h2) = (*o, *o.add(1));
    let mut p = o.add(2 + (h >> 16 & 255) as usize);
    if blocks {
        return specials(p.add(2 * (h2 >> 24) as usize + 16 * (h >> 24) as usize), h2 >> 16 & 255);
    }
    for _ in 0..h2 >> 24 {
        let (w, y) = (*p, *p.add(1));
        p = p.add(2);
        *d = level_op(k, *s.add((w & OFF) as usize), w >> 28, *s.add(y as usize));
        d = d.add(1);
    }
    let first = p;
    let pe = p.add(16 * (h >> 24) as usize);
    while p != pe {
        if !same(s, p) {
            let (done, terms) = (p.offset_from(first) as u32 / 2, h2 & 0xffff);
            if terms >= (h >> 24) * 8 || !by_levels(k, p, pe.offset_from(p) as u32 / 16 - 1, terms.saturating_sub(done))
            {
                return false;
            }
            p = pe;
            break;
        }
        p = p.add(16);
    }
    h2 >> 16 & 255 == 0 || specials(p, h2 >> 16 & 255)
}
#[inline(always)]
unsafe fn levels_at(e: u32, d: *mut u32, m: usize) -> *mut u32 {
    // The word is a constant's name. Any other head (a lambda, a variable, a projection) has a number of another kind
    // there, which a file can make equal to a name: it gives its own number instead, with a bit that no name has (names
    // are below 2^26).
    *d.add(1) = if word_of(e, 7) as u8 == CONST { word_of(e, A) } else { 1 << 31 | number_of(e) };
    let l = (addr_of!(LISTS) as *const __m256i).add((word_of(e, B) as usize).min(LAST));
    _mm256_storeu_si256(d.add(2 + m) as *mut __m256i, _mm256_load_si256(l));
    d.add(10 + m)
}
/// Successor (1), max (2), imax (3) of levels, in the form `Levels::mk` gives them; what is no level gives no level.
#[inline(always)]
unsafe fn level_op(k: &mut Kernel, x: u32, op: u32, y: u32) -> u32 {
    let key = (x as u64) << 32 | (op << 28) as u64 ^ y as u64;
    let z = &*(addr_of!(OPS) as *const LOp).add(_mm_crc32_u64(0, key) as usize & ((1 << OPB) - 1));
    if z.key == key {
        z.r
    } else {
        level_op2(k, x, op, y)
    }
}
/// Not a level, and not equal to any other word of the check that runs.
unsafe fn no_level() -> u32 {
    static mut N: u32 = 0;
    N = N.wrapping_add(1);
    1 << 31 | 1 << 30 | N & 0x3fff_ffff
}
#[cold]
#[inline(never)]
unsafe fn level_op2(k: &mut Kernel, x: u32, op: u32, y: u32) -> u32 {
    // `x` or `y` may be no level where the names of the slots do not hold: then the answer is no, whatever comes out
    // here
    if x >= NOLEVEL || y >= NOLEVEL {
        return no_level();
    }
    if COUNT {
        st().st.ops += 1
    }
    let r = k.lv.mk(match op {
        1 => LNode::Succ(x),
        2 => LNode::Max(x, y),
        _ => LNode::IMax(x, y),
    });
    let r = k.lv.canon(r);
    if r >= NOLEVEL {
        return no_level();
    }
    let key = (x as u64) << 32 | (op << 28) as u64 ^ y as u64;
    *(addr_of_mut!(OPS) as *mut LOp).add(_mm_crc32_u64(0, key) as usize & ((1 << OPB) - 1)) = LOp { key, r, z: 0 };
    r
}
/// Which of the eight equalities at p do not hold, a bit each.
#[inline(always)]
unsafe fn differ(s: *mut u32, p: *const u32) -> u32 {
    let l = _mm256_i32gather_epi32::<4>(s as *const i32, _mm256_loadu_si256(p as *const __m256i));
    let r = _mm256_i32gather_epi32::<4>(s as *const i32, _mm256_loadu_si256(p.add(8) as *const __m256i));
    !_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(l, r))) as u32 & 255
}
/// The block at p failed; it and the `more` blocks behind it are left. The first `terms` equalities, counted from p,
/// must hold as they are; the others are between levels, and different ids of levels may be equal levels. True:
/// everything holds. The cells are still those of the run.
#[cold]
#[inline(never)]
unsafe fn by_levels(k: &mut Kernel, mut p: *const u32, more: u32, mut terms: u32) -> bool {
    let s = cells();
    let end = p.add(16 * (more as usize + 1));
    while p != end {
        let mut m = differ(s, p);
        if m & ((1 << terms.min(8)) - 1) != 0 {
            return false;
        }
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            let (l, r) = (*s.add(*p.add(i) as usize), *s.add(*p.add(i + 8) as usize));
            if l >= NOLEVEL || r >= NOLEVEL || !k.lv.eq(l, r) {
                return false;
            }
        }
        terms = terms.saturating_sub(8);
        p = p.add(16);
    }
    if COUNT {
        st().st.by_level += 1
    }
    true
}
/// Below e binders of an inner term. (0, c, v, e): the node in cell c is the node in cell v lifted by e. (1, c, v, m):
/// the node in c is the one in v with m more arguments, as far as kind and number go. These stand first: only then is
/// every cell known to hold a node.
#[inline(never)]
unsafe fn specials(mut p: *const u32, n: u32) -> bool {
    let s = cells();
    for _ in 0..n {
        let (what, c, v, e) = (*p, *p.add(1), *p.add(2), *p.add(3));
        p = p.add(4);
        let (x, v) = (*s.add(c as usize), *s.add(v as usize));
        let (rx, rv) = (nd(x), nd(v));
        if what == 1 {
            if rx.tag != APP || rx.nargs == crate::heap::NARGS_MAX || rx.nargs as u32 != rv.nargs as u32 + e {
                return false;
            }
            continue;
        }
        if rv.range == 0 {
            if x != v {
                return false;
            }
            continue;
        }
        let key = (x as u64) << 32 | v as u64;
        let z = &mut *(addr_of_mut!(LIFT) as *mut (u64, u64))
            .add(_mm_crc32_u64(e as u64, key) as usize & ((1 << LIFTB) - 1));
        if z.0 != key || z.1 != e as u64 {
            if !lift_eq(x, v, e) {
                return false;
            }
            if is_file(x) && is_file(v) {
                *z = (key, e as u64)
            }
        }
    }
    true
}
/// Is n the term v with every loose variable raised by e (from 1)? No: no, or too much work.
///
/// The same pairs come again and again, inside one comparison and in later ones, so pairs of arguments go into `LIFT`
/// when their comparison begins. Inside the comparison that is right: it says yes only when every pair holds. When it
/// ends with no, what it wrote is taken out again.
#[inline(never)]
unsafe fn lift_eq(n: u32, v: u32, e: u32) -> bool {
    if COUNT {
        st().st.lifts += 1
    }
    let mut made = Made { slots: [std::mem::MaybeUninit::uninit(); 128], n: 0 };
    // nodes of the engine die, and their numbers are given out again: nothing is kept of them. Below a node of the file
    // there are none
    let ok = if is_file(n) && is_file(v) {
        lift_go::<true>(n, v, e, &mut made)
    } else {
        lift_go::<false>(n, v, e, &mut made)
    };
    if !ok {
        for i in 0..made.n {
            LIFT.0[made.slots[i].assume_init() as usize].0 = 0
        }
    }
    ok
}
/// The places in `LIFT` that a comparison wrote.
struct Made {
    slots: [std::mem::MaybeUninit<u32>; 128],
    n: usize,
}
#[inline(always)]
unsafe fn lift_go<const KEEP: bool>(mut n: u32, mut v: u32, e: u32, made: &mut Made) -> bool {
    // pairs that are left, each with the binders above it; the pair at hand is n, v, d
    let mut stack = [std::mem::MaybeUninit::<(u32, u32, u32)>::uninit(); 256];
    let (mut sp, mut left, mut d) = (0usize, 2000u32, 0u32);
    // a pair whose v has nothing loose here is decided by its ids
    macro_rules! put {
        ($n:expr, $v:expr, $d:expr) => {
            if nd($v).range as u32 <= $d {
                if $n != $v {
                    return false;
                }
            } else {
                stack[sp].write(($n, $v, $d));
                sp += 1
            }
        };
    }
    loop {
        let (p, q) = (nd(n), nd(v));
        if q.range as u32 <= d {
            if n != v {
                return false;
            }
        } else {
            if left == 0 || sp + 4 > 256 || p.tag != q.tag || q.range == RANGE_MAX || p.range == RANGE_MAX {
                return false;
            }
            left -= 1;
            match q.tag {
                BVAR => {
                    if p.a != q.a + e {
                        return false;
                    }
                }
                APP => {
                    put!(p.b, q.b, d);
                    n = p.a;
                    v = q.a;
                    continue;
                }
                LAM | PI => {
                    put!(p.b, q.b, d + 1);
                    n = p.a;
                    v = q.a;
                    continue;
                }
                LET => {
                    put!(p.c, q.c, d + 1);
                    put!(p.b, q.b, d);
                    n = p.a;
                    v = q.a;
                    continue;
                }
                PROJ => {
                    if p.a != q.a || p.b != q.b {
                        return false;
                    }
                    n = p.c;
                    v = q.c;
                    continue;
                }
                _ => return false,
            }
        }
        loop {
            if sp == 0 {
                return true;
            }
            sp -= 1;
            (n, v, d) = stack[sp].assume_init();
            if !KEEP || nd(v).tag == BVAR {
                break;
            }
            let (key, how) = ((n as u64) << 32 | v as u64, (d as u64) << 32 | e as u64);
            let i = _mm_crc32_u64(how, key) as usize & ((1 << LIFTB) - 1);
            let z = &mut LIFT.0[i];
            if z.0 == key && z.1 == how {
                continue;
            }
            if made.n < 128 {
                *z = (key, how);
                made.slots[made.n].write(i as u32);
                made.n += 1;
            }
            break;
        }
    }
}
/// Room for one more program; if there is none, all programs go and the table with them (condition 25).
pub fn room() -> usize {
    if st().clen + ROOM > WORDS {
        forget()
    }
    st().clen
}
#[cold]
pub fn forget() {
    unsafe {
        for e in (*addr_of_mut!(CACHE)).0.iter_mut() {
            e.key = 0
        }
    }
    st().clen = FIRST as usize;
    if COUNT {
        st().st.restarts += 1
    }
}
pub static mut SC: Sc = unsafe { std::mem::zeroed() };
