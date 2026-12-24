//! The walk's own comparison of closures: "yes" or "I do not know". It opens variables,
//! `let` and beta, never a constant. The judge of it, in the audit build only, is walk_audit.rs.
//!
//! Local binders: when both sides have passed the same binder its variable is position `top` of the context, one more
//! than anything in use. `Cl::k` counts the binders passed since the closure's environment was made, so a loose index i
//! < k is position `top - 1 - i`: absolute, whatever moves (condition 18). A closure that goes into a new environment
//! gets its local variables as slots `(0, position)` first (`flat`). A position at or above the length of the context
//! is local, it has no cell: such closures never leave this file.
use super::cl;
use crate::clo::*;
use crate::heap::*;
use crate::info::*;
use crate::kernel::*;
#[path = "walk_flow.rs"]
mod flow;

/// Pairs one comparison may look at.
const PAIRS: u32 = if cfg!(tiny) { 200 } else { 4000 };
/// After so many pairs a comparison remembers the pairs of large spines (`WORK`) it has met.
const REMEMBER: u32 = if cfg!(any(tiny, narrow, audit, flow_attack, flow_small)) { 1 } else { 2 };
const WORK: u8 = if cfg!(tiny) { 0 } else { 4 };
/// The last number of binders passed on one side, and of all open: there the comparison is handed over.
const LOCALS: u32 = if cfg!(tiny) { 100 } else { u32::MAX };
/// Sizes of the two memos, as powers of two. `--cfg tiny`: entries push each other out all the time.
const MEMO_BITS: u32 = if cfg!(tiny) { 3 } else { 12 };
const SEEN_BITS: u32 = if cfg!(tiny) { 3 } else { 18 };
const MEMO: usize = 1 << MEMO_BITS;
/// Spines that wait to be compared: each pair adds one at most.
const STACK: usize = PAIRS as usize + 128;
const SEEN: usize = 1 << SEEN_BITS;
/// How many local binders x and y of a pair have passed (k, l) and how many are open in all (top) lie in one word `at`,
/// below the flag REST. One pair may pass whole telescopes and count none of them, so nothing is assumed about how many
/// there are: a counter at its last value ends the comparison where it would be counted up (`pass`). A carry gives a
/// wrong yes (the test files named carry-*). `--cfg tiny`: so few bits that small files get there.
const KB: u32 = if cfg!(tiny) { 4 } else { 20 };
const TB: u32 = if cfg!(tiny) { 7 } else { 20 };
const KX: u64 = (1 << KB) - 1;
const KY: u64 = KX << KB;
const TX: u64 = ((1 << TB) - 1) << (2 * KB);
const BINDER: u64 = 1 | 1 << KB | 1 << (2 * KB);
/// In `todo`: what is left of the two spines when one of them ends is to be compared too.
const REST: u64 = 1 << (2 * KB + TB);

/// What the walk keeps between calls. One thread runs the checker (`main`), so one of it is enough.
pub struct Walk {
    /// (constant node of the file, its substitution)
    pub subs: [[u32; 2]; 1 << 14],
    pairs: u32,
    round: u32, // the number of the comparison: entries of `memo` with another one are empty
    memo: [[u64; 4]; MEMO],
    /// x, y, `at`, proof positions (the last argument's bit on top); the first `sp` wait
    todo: [[u64; 4]; STACK],
    sp: usize,
    /// Pairs of file nodes found equal in this run, whatever the context (`known`); those of this comparison wait in
    /// `found`.
    pub seen: [[u64; 2]; SEEN],
    pub found: [[u64; 2]; STACK],
    pub nf: usize,
    /// The spine whose arguments are compared, or 0.
    below: Cl,
    pub count: [u64; 16],
    /// `REMEMBER` in the audit build, which tries others
    #[cfg(audit)]
    pub remember: u32,
    /// Nodes below it may be kept for the run: those of the file. The judge lets its own in for a while.
    #[cfg(audit)]
    pub end: u32,
}
static mut WALK: Walk = Walk {
    subs: [[0; 2]; 1 << 14],
    pairs: 0,
    round: 0,
    memo: [[0; 4]; MEMO],
    todo: [[0; 4]; STACK],
    sp: 0,
    seen: [[0; 2]; SEEN],
    found: [[0; 2]; STACK],
    nf: 0,
    below: Cl { n: 0, e: 0, k: 0 },
    count: [0; 16],
    #[cfg(audit)]
    remember: REMEMBER,
    #[cfg(audit)]
    end: E0,
};
#[inline(always)]
pub fn w() -> &'static mut Walk {
    unsafe { &mut *std::ptr::addr_of_mut!(WALK) }
}
#[inline(always)]
pub fn tick(_i: usize) {
    #[cfg(walkstats)]
    {
        w().count[_i] += 1
    }
}
/// A comparison is over: 5 yes, 6 handed over; pairs of both in 7 and 8; from 9 on: yes after 1, 2, 3-4, 5-8, 9-64,
/// more pairs.
#[inline(always)]
pub fn pairs(_yes: bool) {
    #[cfg(walkstats)]
    {
        let w = w();
        let p = w.pairs as u64;
        w.count[if _yes { 5 } else { 6 }] += 1;
        w.count[if _yes { 7 } else { 8 }] += p;
        if _yes {
            w.count[match p {
                0..=1 => 9,
                2 => 10,
                3..=4 => 11,
                5..=8 => 12,
                9..=64 => 13,
                _ => 14,
            }] += 1
        }
    }
}
#[inline(always)]
pub fn report() {
    #[cfg(walkstats)]
    {
        let c = &mut w().count;
        c[15] += 1;
        if c[15] % 1_000 == 0 {
            eprintln!("walk: roots {} visits {} arguments {} compared {} yes {} handed over {} pairs yes {} no {} yes by pairs (1, 2, -4, -8, -64, more) {:?}",
                c[15], c[2], c[3], c[4], c[5], c[6], c[7], c[8], &c[9..15]);
        }
    }
}
/// The build that counts the walk alone: the engine is not asked, and the program ends with 2 whatever it found.
#[cfg(walkonly)]
pub fn count_only() -> bool {
    extern "C" {
        fn atexit(f: extern "C" fn()) -> i32;
        fn _exit(code: i32) -> !;
    }
    extern "C" fn never_accept() {
        eprintln!("walkonly: checks were left out, this is no answer");
        unsafe { _exit(2) }
    }
    if w().count[0] == 0 {
        w().count[0] = 1;
        if unsafe { atexit(never_accept) } != 0 {
            crate::heap::limit("atexit")
        }
    }
    true
}

impl Walk {
    /// The memo of pairs is empty.
    #[inline(always)]
    fn forget(&mut self) {
        self.round = self.round.wrapping_add(1) & LAST_ROUND;
        if self.round <= 1 {
            self.begin()
        }
    }
    /// The first round, of the run or after `LAST_ROUND` others.
    #[cold]
    fn begin(&mut self) {
        self.memo = [[0; 4]; MEMO];
        self.round = 1;
    }
}
impl Kernel {
    /// True: x and y, closures of the present context, are equal, provided both are well typed. False says nothing. The
    /// caller releases the environments.
    pub(crate) fn walk_eq(&mut self, x: Cl, y: Cl) -> bool {
        #[cfg(audit)]
        self.both_ways(x, y);
        let w = w();
        w.pairs = 0;
        w.sp = 0;
        w.nf = 0;
        w.forget();
        #[cfg(not(flow_audit))]
        let ok = self.flow_eq(x, y) && !self.cl.full;
        #[cfg(flow_trace)]
        trace_end(ok);
        #[cfg(flow_audit)]
        let ok = {
            let Some(at) = pack(x.k, y.k, self.cl.chain.len() as u32) else { return false };
            w.below = cl(0, 0);
            let old = self.meet(word(x), word(y), at) && self.drain(0) && !self.cl.full;
            let (p, nf, found) = (w.pairs, w.nf, w.found[..if old { w.nf } else { 0 }].to_vec());
            (w.pairs, w.nf) = (0, 0);
            w.forget();
            unsafe { flow::NO_SHAPES = true }
            let new = self.flow_eq(x, y);
            unsafe { flow::NO_SHAPES = false }
            w.count[0] += 1;
            w.count[1] += old as u64;
            w.count[2] += p as u64;
            w.count[3] += w.pairs as u64;
            if old != new || old && (p != w.pairs || found[..] != w.found[..w.nf]) || !old && p != w.pairs {
                w.count[4 + (old != new) as usize] += 1;
                if old != new || w.count[4] < 20 {
                    eprintln!(
                        "FLOW old {old} pairs {p} kept {nf}, new {new} pairs {} kept {}: {x:?} {y:?}",
                        w.pairs, w.nf
                    )
                }
            }
            if w.count[0] % 200_000 == 0 || w.count[0].is_power_of_two() && w.count[0] < 65 {
                eprintln!("FLOW comparisons {} yes {} pairs old {} new {}; same answer, other count {}; other answer {}; slots read as the plain version reads them {}, environments looked through {}; with the numbers of shapes: pairs {}, more pairs than without {}, yes for a no within the limit {}, no for a yes {}", w.count[0], w.count[1], w.count[2], w.count[3], w.count[4], w.count[5], unsafe { flow::ASKED[0] }, unsafe { flow::ASKED[1] }, w.count[6], w.count[7], w.count[8], w.count[9])
            }
            // again as the program does it, with the numbers of shapes: what they leave out holds, so a yes stays a yes
            let without = w.pairs;
            (w.pairs, w.nf) = (0, 0);
            w.forget();
            let shaped = self.flow_eq(x, y) && !self.cl.full;
            w.count[6] += w.pairs as u64;
            if without <= PAIRS {
                w.count[7] += (w.pairs > without) as u64;
                w.count[8] += (shaped && !old) as u64;
                if old && !shaped {
                    w.count[9] += 1;
                    eprintln!("FLOW shapes: no for a yes, pairs {without} and {}: {x:?} {y:?}", w.pairs)
                }
            }
            shaped
        };
        if ok || flow::broken("kept_early") {
            for i in 0..w.nf {
                let key = w.found[i];
                w.seen[place(&key)] = key
            }
        }
        ok
    }
    /// A closure of the present context, its head opened by variables, `let` and beta as far as that goes without a new
    /// node.
    #[inline(always)]
    pub(crate) fn core(&mut self, x: Cl) -> Cl {
        let (w, k) = self.core_at(word(x), x.k, self.cl.chain.len() as u32);
        clo(w, k as u32)
    }

    /// Variables looked up: never at a BVAR. A variable of the context is `n = 0, e = position`.
    #[inline(always)]
    fn look(mut x: Cl, top: u32) -> Cl {
        loop {
            let r = nd(x.n);
            if r.tag != BVAR {
                return x;
            }
            if r.a < x.k {
                return cl(0, top - 1 - r.a);
            }
            let [n, e] = entry(x.e, r.a - x.k);
            x = cl(n, e);
        }
    }
    /// The same closure with k = 0.
    #[inline(always)]
    fn flat(&mut self, x: Cl, top: u32) -> Cl {
        if x.k == 0 {
            x
        } else {
            self.flat_slow(x, top)
        }
    }
    #[cold]
    #[inline(never)]
    fn flat_slow(&mut self, x: Cl, top: u32) -> Cl {
        let o = *env(x.e);
        let (e, off) = self.cl.new_env(o.len + x.k, o.ls);
        copy_slots(o.off, off, o.len);
        for j in 0..x.k {
            *slot(off + o.len + j) = [0, top - x.k + j]
        }
        cl(x.n, e)
    }
    /// `core_at` in registers: the closure as (word, k), the result as (word, k) in rax and rdx. The common way is a
    /// variable whose slot is a lambda, one argument; the rest is cold.
    #[inline(never)]
    fn core_at(&mut self, word: u64, mut k: u32, top: u32) -> (u64, u64) {
        let mut n = word as u32;
        let mut e = over(word);
        loop {
            // look: variables looked up; never at a BVAR
            let mut r = nd(n);
            let mut tag = r.tag;
            if tag == BVAR {
                loop {
                    let a = r.a;
                    if a < k {
                        return (((top - 1 - a) as u64) << 32, 0);
                    }
                    let [n2, e2] = entry(e, a - k);
                    n = n2;
                    e = e2;
                    k = 0;
                    r = nd(n);
                    tag = r.tag;
                    if tag != BVAR {
                        break;
                    }
                }
            }
            if n == 0 {
                return (((e as u64) << 32), k as u64);
            }
            if tag == APP {
                let head = r.head;
                let mut q = nd(head);
                let mut qtag = q.tag;
                if qtag == CONST {
                    return (n as u64 | ((e as u64) << 32), k as u64);
                }
                let mut fn_ = head;
                let mut fe = e;
                let mut fk = k;
                if k == 0 {
                    while qtag == BVAR {
                        let [n2, e2] = entry(fe, q.a);
                        fn_ = n2;
                        fe = e2;
                        q = nd(fn_);
                        qtag = q.tag;
                    }
                } else {
                    while qtag == BVAR {
                        let a = q.a;
                        if a < fk {
                            // a binder of the comparison: nothing to open
                            fn_ = 0;
                            fe = top - 1 - a;
                            fk = 0;
                            break;
                        }
                        let [n2, e2] = entry(fe, a - fk);
                        fn_ = n2;
                        fe = e2;
                        fk = 0;
                        q = nd(fn_);
                        qtag = q.tag;
                    }
                }
                if fn_ == 0 {
                    return (n as u64 | ((e as u64) << 32), k as u64);
                }
                if qtag != LAM {
                    if qtag != APP && qtag != LET {
                        return (n as u64 | ((e as u64) << 32), k as u64);
                    }
                    crate::tables::deep();
                    let (w2, k2) = self.core_at(fn_ as u64 | ((fe as u64) << 32), fk, top);
                    fn_ = w2 as u32;
                    fe = over(w2);
                    fk = k2 as u32;
                    if nd(fn_).tag != LAM {
                        return (n as u64 | ((e as u64) << 32), k as u64);
                    }
                }
                // beta_clo: the lambda is open; one argument is the common way
                if r.nargs == 1 {
                    // flatten what has passed binders, the lambda first as `beta_clo` does
                    if fk != 0 {
                        let f = self.flat_slow(Cl { n: fn_, e: fe, k: fk }, top);
                        fe = f.e;
                    }
                    let mut ae = e;
                    if k != 0 {
                        let a = self.flat_slow(Cl { n, e, k }, top);
                        ae = a.e;
                    }
                    let b = nd(fn_).b;
                    let o = *env(fe);
                    let (ne, off) = self.cl.new_env(o.len + 1, o.ls);
                    copy_slots(o.off, off, o.len);
                    let (vn, ve) = look0(r.b, ae);
                    *slot(off + o.len) = [vn, ve];
                    n = b;
                    e = ne;
                    k = 0;
                    continue;
                }
                match self.beta_slow(n, e, k, fn_, fe, fk, top) {
                    Some((w2, k2)) => {
                        n = w2 as u32;
                        e = over(w2);
                        k = k2 as u32;
                    }
                    None => return (n as u64 | ((e as u64) << 32), k as u64),
                }
            } else if tag == LET {
                let (w2, k2) = self.core_let(n, e, k, top);
                n = w2 as u32;
                e = over(w2);
                k = k2 as u32;
            } else {
                return (n as u64 | ((e as u64) << 32), k as u64);
            }
        }
    }
    #[cold]
    #[inline(never)]
    fn core_let(&mut self, n: u32, e: u32, k: u32, top: u32) -> (u64, u64) {
        let r = nd(n);
        let f = self.flat(Cl { n, e, k }, top);
        let c = cl(r.c, self.extend(f.e, [r.b, f.e]));
        (word(c), 0)
    }
    /// x is an application whose head is the lambda f. None: more arguments than lambdas.
    #[cold]
    #[inline(never)]
    fn beta_slow(&mut self, n: u32, e: u32, k: u32, fn_: u32, fe: u32, fk: u32, top: u32) -> Option<(u64, u64)> {
        let argc = nargs(n) as u32;
        let mut b = fn_;
        for _ in 0..argc {
            if nd(b).tag != LAM {
                return None;
            }
            b = nd(b).b;
        }
        let f = self.flat(Cl { n: fn_, e: fe, k: fk }, top);
        let a = self.flat(Cl { n, e, k }, top);
        let o = *env(f.e);
        let (ne, off) = self.cl.new_env(o.len + argc, o.ls);
        copy_slots(o.off, off, o.len);
        let mut m = n;
        for i in (0..argc).rev() {
            let r = nd(m);
            let v = Self::look(cl(r.b, a.e), top);
            *slot(off + o.len + i) = [v.n, v.e];
            m = r.a;
        }
        Some((b as u64 | ((ne as u64) << 32), 0))
    }

    #[inline(always)]
    fn same_list(&mut self, a: LevelsId, s: u32, b: LevelsId, t: u32) -> bool {
        a == b && (s == t || a == 0) || self.same_list_slow(a, s, b, t)
    }
    #[inline(never)]
    fn same_list_slow(&mut self, a: LevelsId, s: u32, b: LevelsId, t: u32) -> bool {
        if a == b && !self.lv.list_has_param(a) {
            return true;
        }
        let (a, b) = (self.lv.sub_list(a, s), self.lv.sub_list(b, t));
        self.lv.eq_lists(a, b)
    }

    // The comparison itself is one conjunction: all pairs it meets must be equal, or the answer is "I do not know". So
    // a pair may be taken for equal from the moment it is met (`memo`): it waits in `todo` or is being compared, and if
    // it fails, all fails. A pair cannot wait for itself: what is compared later is a part or a reduct of what was
    // compared before, and well typed terms have no endless chain of these. The one place where a no is not the end is
    // `same_node`, which forgets the memo then.

    /// Two closures meet (one word each, `at` for their binders): false, or they are equal once the spines put into
    /// `todo` are. Heads are compared here, before anything beside them.
    #[inline(never)]
    fn meet(&mut self, mut x: u64, mut y: u64, mut at: u64) -> bool {
        let w = w();
        w.pairs += 1;
        if w.pairs > PAIRS {
            return false;
        }
        (x, at) = look_x(x, at);
        (y, at) = look_y(y, at);
        let (r, q) = (nd(x as u32), nd(y as u32));
        if r.tag != APP || q.tag != APP {
            return self.meet_slow(x, y, at);
        }
        let (hf, hg) = (nd(r.head), nd(q.head));
        if hf.tag != CONST || hg.tag != CONST || r.nargs >= NARGS_64 {
            return self.meet_slow(x, y, at);
        }
        #[cfg(audit)]
        {
            asked::spine(x as u32);
            if q.nargs < NARGS_64 {
                asked::spine(y as u32)
            }
        }
        // the common case: both heads stay
        if hf.a != hg.a || r.nargs != q.nargs || !self.same_list(hf.b, env(over(x)).ls, hg.b, env(over(y)).ls) {
            return false;
        }
        if x as u32 == y as u32 && (x == y && level(at) || self.same_node(x, y, at)) {
            return true;
        }
        // argument i is a proof whatever the levels are: equal, because the arguments before it are (conditions 15 to
        // 17)
        let n = r.nargs as usize;
        let Some(m) = self.rec_first(hf.a, n, clo(x, kx(at)), clo(y, ky(at))) else { return false };
        self.wait(x, r, y, q, at, m << (64 - r.nargs))
    }
    /// `meet` for all other forms; variables are looked up.
    #[inline(never)]
    fn meet_slow(&mut self, mut x: u64, mut y: u64, mut at: u64) -> bool {
        loop {
            let (mut r, mut q) = (nd(x as u32), nd(y as u32));
            // a head that is no constant, or a `let`: opened first
            if r.tag == LET || r.tag == APP && nd(r.head).tag != CONST {
                let (cw, ck) = self.core_at(x, kx(at), top(at));
                if cw != x && self.below(w().below, clo(x, kx(at))) {
                    return false;
                }
                #[cfg(audit)]
                asked::that(ck == 0 || ck == kx(at) as u64, "`core_at` gives another number of binders");
                (x, r) = (cw, nd(cw as u32));
                if ck == 0 {
                    at &= !KX
                }
            }
            if q.tag == LET || q.tag == APP && nd(q.head).tag != CONST {
                let (cw, ck) = self.core_at(y, ky(at), top(at));
                if cw != y && self.below(w().below, clo(y, ky(at))) {
                    return false;
                }
                #[cfg(audit)]
                asked::that(ck == 0 || ck == ky(at) as u64, "`core_at` gives another number of binders");
                (y, q) = (cw, nd(cw as u32));
                if ck == 0 {
                    at &= !KY
                }
            }
            if x == y && level(at) {
                return true;
            }
            if r.tag != q.tag {
                return (x as u32 == 0 || y as u32 == 0) && self.same_var(clo(x, kx(at)), clo(y, ky(at)));
            }
            if x as u32 == y as u32 && x as u32 != 0 && self.same_node(x, y, at) {
                return true;
            }
            match r.tag {
                APP => {
                    let ((f, n), (g, m)) =
                        (Self::head_of(clo(x, kx(at)), top(at)), Self::head_of(clo(y, ky(at)), top(at)));
                    let (hf, hg) = (nd(f.n), nd(g.n));
                    if n != m || hf.tag != hg.tag {
                        return false;
                    }
                    let mut proofs = 0;
                    // a head behind a variable: its own arguments are compared when both spines are done with
                    let mut rest = n != nargs(x as u32) || n != nargs(y as u32);
                    if hf.tag == CONST {
                        if hf.a != hg.a || !self.same_list(hf.b, env(f.e).ls, hg.b, env(g.e).ls) {
                            return false;
                        }
                        let Some(m) = self.rec_first(hf.a, n, clo(x, kx(at)), clo(y, ky(at))) else { return false };
                        if n <= 64 {
                            proofs = m << (64 - n)
                        }
                    } else if hf.tag == NIL {
                        if f != g {
                            return false;
                        }
                    } else {
                        rest = true;
                    }
                    return self.wait(x, r, y, q, if rest { at | REST } else { at }, proofs);
                }
                CONST => return r.a == q.a && self.same_list(r.b, env(over(x)).ls, q.b, env(over(y)).ls),
                SORT => {
                    let (a, b) = (self.lv.sub_level(r.a, env(over(x)).ls), self.lv.sub_level(q.a, env(over(y)).ls));
                    return self.lv.eq(a, b);
                }
                LAM | PI => {
                    let Some(below) = pass(at) else { return false };
                    #[cfg(audit)]
                    asked::binders(at, below);
                    if !self.leaf(with(x, r.a), with(y, q.a), at) {
                        return false;
                    }
                    (x, y, at) = (with(x, r.b), with(y, q.b), below);
                }
                PROJ => {
                    if r.a != q.a || r.b != q.b {
                        return false;
                    }
                    (x, y) = (with(x, r.c), with(y, q.c));
                }
                _ => return false,
            }
            (x, at) = look_x(x, at);
            (y, at) = look_y(y, at);
            if x == y && level(at) {
                return true;
            }
        }
    }
    /// The arguments of two spines are to be compared, unless this pair was met before.
    #[inline(always)]
    fn wait(&mut self, x: u64, r: &Rec, y: u64, q: &Rec, at: u64, proofs: u64) -> bool {
        let w = w();
        #[cfg(audit)]
        let remember = w.remember;
        #[cfg(not(audit))]
        let remember = REMEMBER;
        if w.pairs > remember && r.work >= WORK && q.work >= WORK && met(x, r, y, q, at) {
            return true;
        }
        // room for as many as there are pairs
        #[cfg(audit)]
        asked::that(w.sp < STACK, "the stack of pairs is full");
        unsafe { *w.todo.get_unchecked_mut(w.sp) = [x, y, at, proofs] };
        w.sp += 1;
        true
    }
    /// Compare what waits above `base`, the last one first.
    fn drain(&mut self, base: usize) -> bool {
        let w = w();
        while w.sp > base {
            w.sp -= 1;
            let [x, y, at, proofs] = unsafe { *w.todo.get_unchecked(w.sp) };
            let outer = std::mem::replace(&mut w.below, clo(x, kx(at)));
            let ok = if at & (KX | KY) == 0 {
                self.spines::<true>(x, y, at, proofs)
            } else {
                self.spines::<false>(x, y, at, proofs)
            };
            w.below = outer;
            if !ok {
                return false;
            }
        }
        true
    }
    /// The arguments of two spines, the last one first, up to where the rest is the same or one spine ends. LOW: no
    /// local binders yet.
    #[inline(always)]
    fn spines<const LOW: bool>(&mut self, x: u64, y: u64, at: u64, mut proofs: u64) -> bool {
        let (k, l) = if LOW { (0, 0) } else { (kx(at), ky(at)) };
        let same_env = x >> 32 == y >> 32 && k == l;
        let (bx, by) = (base_of(over(x), k), base_of(over(y), l));
        let (mut a, mut b) = (nd(x as u32), nd(y as u32));
        let rest = at & REST != 0;
        let at = at & !REST;
        loop {
            if proofs >> 63 == 0 {
                let (mut u, mut v, mut now) = (with(x, a.b), with(y, b.b), at);
                let (ru, rv) = (nd(a.b), nd(b.b));
                #[cfg(audit)]
                {
                    asked::args(x, k, u as u32);
                    asked::args(y, l, v as u32)
                }
                if ru.tag == BVAR {
                    u = if LOW || ru.a >= k { slot_word(bx.wrapping_sub(ru.a)) } else { local(at, ru.a) };
                    now &= !KX;
                }
                if rv.tag == BVAR {
                    v = if LOW || rv.a >= l { slot_word(by.wrapping_sub(rv.a)) } else { local(at, rv.a) };
                    now &= !KY;
                }
                // the last: closed and without level parameters
                if !(u == v && (LOW || level(now)) || u as u32 == v as u32 && u as u32 != 0 && nd(u as u32).work == 0) {
                    if !self.meet(u, v, now) {
                        return false;
                    }
                }
            }
            proofs <<= 1;
            if a.a == b.a && same_env {
                return true;
            }
            let (f, g) = (nd(a.a), nd(b.a));
            #[cfg(audit)]
            asked::that(rest || (f.tag == APP) == (g.tag == APP), "one spine is longer, and nobody looks at the rest");
            if f.tag != APP || g.tag != APP {
                return !rest || self.meet(with(x, a.a), with(y, b.a), at);
            }
            (a, b) = (f, g);
        }
    }
    /// `meet` for a part of a pair: the cheap answers without a call.
    #[inline(always)]
    fn leaf(&mut self, x: u64, y: u64, at: u64) -> bool {
        x == y && level(at)
            || x as u32 == y as u32 && nd(x as u32).work == 0 && nd(x as u32).tag > BVAR
            || self.meet(x, y, at)
    }
    /// One of the two is a variable of the context: the other may be the engine's node for it.
    #[inline(never)]
    fn same_var(&mut self, x: Cl, y: Cl) -> bool {
        let (v, n) = if x.n == 0 { (x.e, y.n) } else { (y.e, x.n) };
        n != 0
            && (v as usize) < self.cl.chain.len()
            && self.cl.cells[self.cl.chain[v as usize] as usize].node == n
            && nd(n).tag == CELL
    }
    /// The same node in two environments: equal if every variable it reads and its level parameters are. False: nothing
    /// is known, and nothing of this attempt is kept.
    #[inline(never)]
    fn same_node(&mut self, x: u64, y: u64, at: u64) -> bool {
        let r = nd(x as u32);
        #[cfg(audit)]
        asked::facts(x as u32);
        if r.flags & F_LP != 0 && env(over(x)).ls != env(over(y)).ls || r.flags & F_WIDE != 0 {
            return false;
        }
        let mut m = r.mask;
        while m != 0 {
            let i = m.trailing_zeros();
            if var_x(x, at, i) != var_y(y, at, i) {
                return self.same_slots(x, y, at, m);
            }
            m &= m - 1;
        }
        true
    }
    #[inline(never)]
    fn same_slots(&mut self, x: u64, y: u64, at: u64, mut m: u64) -> bool {
        let w = w();
        let (base, nf) = (w.sp, w.nf);
        let outer = std::mem::replace(&mut w.below, clo(x, kx(at)));
        while m != 0 {
            let i = m.trailing_zeros();
            m &= m - 1;
            let (a, b) = (var_x(x, at, i), var_y(y, at, i));
            if a != b && !(self.meet(a, b, at & !(KX | KY)) && self.drain(base)) {
                (w.sp, w.nf, w.below) = (base, nf, outer);
                w.forget();
                return false;
            }
        }
        w.below = outer;
        true
    }
    /// A step was made at x, below a spine (`above`; 0: below none). A number that Lean's kernel refuses may stand above
    /// it, and that the two sides are equal then does not settle what it says: it computes terms without a variable of
    /// the context, so x has none. Below recursors `rec_first` has asked before.
    #[inline(never)]
    fn below(&self, above: Cl, x: Cl) -> bool {
        above.n != 0 && !self.cl_open(x, 3, false)
    }
    /// The proofs among the n arguments of the constant c, at the head of x and y. None: c is a recursor, and what it takes
    /// apart is still to be reduced. Lean's kernel does that first, whatever stands in the other arguments, and may
    /// refuse a number there: the engine is asked.
    #[inline(always)]
    fn rec_first(&mut self, c: NameId, n: usize, x: Cl, y: Cl) -> Option<u64> {
        let i = self.tele(c);
        if i.kind == K_REC && (self.takes_apart(i, x, n) || self.takes_apart(i, y, n)) {
            return None;
        }
        Some(i.pmask)
    }
    /// x has the recursor i at its head and n arguments in all, the last ones in its own node: is what the recursor takes
    /// apart still to be reduced? Not so for a constructor, a literal, a variable or a constant without a value.
    #[inline(never)]
    pub(crate) fn takes_apart(&self, i: &Info, x: Cl, n: usize) -> bool {
        let at = i.np as usize + i.nm as usize + i.ni as usize;
        if n <= at {
            return false;
        }
        let behind = n - 1 - at;
        if behind >= nargs(x.n) {
            return true;
        }
        let mut s = x.n;
        for _ in 0..behind {
            s = nd(s).a
        }
        let mut m = Cl { n: nd(s).b, ..x };
        while nd(m.n).tag == BVAR && nd(m.n).a >= m.k {
            m = self.e_look(m.n, m.e, m.k)
        }
        let h = nd(nd(m.n).head);
        match h.tag {
            CONST => matches!(inf(h.a).kind, K_DEF | K_REC) || inf(h.a).computed(),
            LAM => nd(m.n).tag == APP,
            LET | PROJ => true,
            // a variable that stands for a function
            BVAR => h.a >= m.k && self.e_look(nd(m.n).head, m.e, m.k).n != 0,
            _ => false,
        }
    }
    /// At the head of n stands an operation on numbers, or an abbreviation, and n is a number or a boolean: Lean's
    /// kernel computes such a term before it looks at the arguments, and there it may refuse a number. So a step in an
    /// argument is no yes here: the engine is asked.
    #[inline(never)]
    pub(crate) fn computes(&self, n: u32) -> bool {
        let h = nd(nd(n).head);
        if h.tag != CONST {
            return false;
        }
        let i = inf(h.a);
        i.op != 0 || i.computed() && {
            // the type of n, if it stands at the end of the constant's type or is one of the arguments
            let (mut t, mut k) = (nd(i.ty), 0);
            while t.tag == PI {
                (t, k) = (nd(t.b), k + 1)
            }
            if t.tag != CONST && t.tag != BVAR {
                inf_mut(h.a).seen |= S_OTHER;
                return false;
            }
            let have = nargs(n) as u32;
            if t.tag == BVAR && t.a < k && k - 1 - t.a < have {
                let mut m = n;
                for _ in k - t.a..have {
                    m = nd(m).a
                }
                t = nd(nd(m).b)
            }
            let (nat, tru) = (nd(self.en.k.nat), nd(self.en.k.tru));
            t.tag == CONST && (nat.tag == CONST && t.a == nat.a || tru.tag == CONST && t.a == inf(tru.a).ind)
        }
    }
    /// What stands at the head of an application, and how many arguments it has in all. The head is opened before
    /// (`core_at`), so it is a constant, a variable of the context, or something nobody looks into here (`NIL` as the
    /// node).
    fn head_of(x: Cl, top: u32) -> (Cl, usize) {
        let r = nd(x.n);
        let mut h = Cl { n: r.head, ..x };
        let mut k = nargs(x.n);
        while nd(h.n).tag == BVAR {
            h = Self::look(h, top);
            if h.n == 0 {
                break;
            }
            let r = nd(h.n);
            if r.tag != APP {
                break;
            }
            k += nargs(h.n);
            h.n = r.head;
        }
        (h, k)
    }
}

/// Variables looked up with k = 0: never at a BVAR.
#[inline(always)]
fn look0(mut n: u32, mut e: u32) -> (u32, u32) {
    loop {
        let r = nd(n);
        if r.tag != BVAR {
            return (n, e);
        }
        let [n2, e2] = entry(e, r.a);
        n = n2;
        e = e2;
    }
}
// a closure without its k in one word: the node below, the environment above; a slot of an environment is the same word
#[inline(always)]
fn word(x: Cl) -> u64 {
    x.n as u64 | (x.e as u64) << 32
}
#[inline(always)]
fn clo(x: u64, k: u32) -> Cl {
    Cl { n: x as u32, e: over(x), k }
}
#[inline(always)]
fn over(x: u64) -> u32 {
    (x >> 32) as u32
}
/// Another node in the environment of x.
#[inline(always)]
fn with(x: u64, n: u32) -> u64 {
    x >> 32 << 32 | n as u64
}
#[inline(always)]
fn pack(k: u32, l: u32, top: u32) -> Option<u64> {
    if k as u64 > KX || l as u64 > KX || top as u64 > TX >> (2 * KB) {
        return None;
    }
    Some(k as u64 | (l as u64) << KB | (top as u64) << (2 * KB))
}
/// One binder further on both sides. None: a counter has no room for it.
#[inline(always)]
fn pass(at: u64) -> Option<u64> {
    if at & KX == KX || at & KY == KY || at & TX == TX {
        return None;
    }
    Some(at + BINDER)
}
#[inline(always)]
fn kx(at: u64) -> u32 {
    (at & KX) as u32
}
#[inline(always)]
fn ky(at: u64) -> u32 {
    (at >> KB & KX) as u32
}
#[inline(always)]
fn top(at: u64) -> u32 {
    ((at & TX) >> (2 * KB)) as u32
}
/// Both sides have passed equally many binders.
#[inline(always)]
fn level(at: u64) -> bool {
    (at ^ at >> KB) & KX == 0
}
/// The local variable i.
#[inline(always)]
fn local(at: u64, i: u32) -> u64 {
    ((top(at) - 1 - i) as u64) << 32
}
#[inline(always)]
fn slot_word(i: u32) -> u64 {
    let [n, e] = *slot(i);
    n as u64 | (e as u64) << 32
}
/// The slot of variable i >= k of a closure in environment e lies at `base_of(e, k) - i`.
#[inline(always)]
fn base_of(e: u32, k: u32) -> u32 {
    let v = env(e);
    (v.off + v.len + k).wrapping_sub(1)
}
#[inline(always)]
fn var(x: u64, k: u32, at: u64, i: u32) -> u64 {
    #[cfg(audit)]
    asked::slot(x, k, i);
    if i < k {
        local(at, i)
    } else {
        slot_word(base_of(over(x), k).wrapping_sub(i))
    }
}
#[inline(always)]
fn var_x(x: u64, at: u64, i: u32) -> u64 {
    var(x, kx(at), at, i)
}
#[inline(always)]
fn var_y(y: u64, at: u64, i: u32) -> u64 {
    var(y, ky(at), at, i)
}
/// Variables looked up, as `Kernel::look`.
#[inline(always)]
fn look_x(mut x: u64, mut at: u64) -> (u64, u64) {
    loop {
        let r = nd(x as u32);
        if r.tag != BVAR {
            return (x, at);
        }
        x = var_x(x, at, r.a);
        at &= !KX;
    }
}
#[inline(always)]
fn look_y(mut y: u64, mut at: u64) -> (u64, u64) {
    loop {
        let r = nd(y as u32);
        if r.tag != BVAR {
            return (y, at);
        }
        y = var_y(y, at, r.a);
        at &= !KY;
    }
}
/// Where a pair of closures stands in `Walk::memo`.
#[inline(always)]
fn memo_place(x: u64, y: u64) -> usize {
    use std::arch::x86_64::_mm_crc32_u64;
    unsafe { _mm_crc32_u64(_mm_crc32_u64(0, x), y) as usize & (MEMO - 1) }
}
/// Was this pair of spines met before, in this comparison under the same binders or anywhere in this run (`known`)? If
/// not it counts as met now.
#[inline(never)]
fn met(x: u64, r: &Rec, y: u64, q: &Rec, at: u64) -> bool {
    let w = w();
    let m = &mut w.memo[memo_place(x, y)];
    let key = [x, y, at, w.round as u64];
    if *m == key {
        return true;
    }
    if let Some(key) = known(x, r, y, q, at) {
        if w.seen[place(&key)] == key {
            return true;
        }
        w.found[w.nf] = key;
        w.nf += 1;
    }
    *m = key;
    false
}
/// Where the variables of a closure of a file node lie when all are variables of the context without a value, or local,
/// and their positions differ by as much as their numbers: the position of the lowest one; 0 when it reads none.
#[inline(always)]
fn shift(x: u64, k: u32, r: &Rec, at: u64) -> Option<u32> {
    let mut m = r.mask;
    if m == 0 {
        return Some(0);
    }
    let i = m.trailing_zeros();
    let v = var(x, k, at, i);
    if v as u32 != 0 {
        return None;
    }
    let p = over(v);
    m &= m - 1;
    while m != 0 {
        let j = m.trailing_zeros();
        m &= m - 1;
        let v = var(x, k, at, j);
        if v as u32 != 0 || over(v) + j != p + i {
            return None;
        }
    }
    Some(p)
}
/// The key of a pair whose answer is the same in every context: two file nodes that read plain variables only, each
/// under a shift, the lowest ones at one place. No value of a `let` and no node of the engine can have had a part in
/// the answer.
#[inline(always)]
fn known(x: u64, r: &Rec, y: u64, q: &Rec, at: u64) -> Option<[u64; 2]> {
    #[cfg(not(audit))]
    let end = E0;
    // a cell stands for one place of the context; the file has none
    #[cfg(audit)]
    let end = if r.cell | q.cell != 0 { 0 } else { w().end };
    if (r.flags | q.flags) & F_WIDE != 0 || x as u32 >= end || y as u32 >= end || at & REST != 0 {
        return None;
    }
    let at = at & !REST;
    #[cfg(audit)]
    {
        asked::facts(x as u32);
        asked::facts(y as u32)
    }
    let p = shift(x, kx(at), r, at)?;
    if shift(y, ky(at), q, at)? != p {
        return None;
    }
    let ls = |x: u64, r: &Rec| if r.flags & F_LP != 0 { env(over(x)).ls } else { 0 };
    Some([x as u32 as u64 | y << 32, ls(x, r) as u64 | (ls(y, q) as u64) << 32])
}
#[inline(always)]
pub fn place(key: &[u64; 2]) -> usize {
    ((key[0] ^ key[1].rotate_left(23)).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - SEEN_BITS)) as usize
}
/// The tests this file leaves out because an argument says they cannot fail; the audit build makes them (a test may be
/// left out only if an audit build asks it).
#[cfg(audit)]
mod asked {
    use super::*;
    pub fn that(ok: bool, what: &str) {
        if !ok {
            limit(&format!("AUDIT: walk_eq: {what}"))
        }
    }
    /// A variable that is read has a slot: closures are well scoped.
    pub fn slot(x: u64, k: u32, i: u32) {
        that(i < k || i - k < env(over(x)).len, "a variable outside its environment")
    }
    /// An argument a: as `slot`, and `work` is 0 only when the environment does not matter.
    pub fn args(x: u64, k: u32, a: u32) {
        if nd(a).tag == BVAR {
            slot(x, k, nd(a).a)
        }
        facts(a)
    }
    pub fn facts(n: u32) {
        let r = nd(n);
        that(
            r.work != 0 || r.mask == 0 && r.range == 0 && r.flags & F_LP == 0 && r.tag != BVAR,
            "a node that needs its environment has work 0",
        );
        that(
            r.flags & F_WIDE != 0 || r.range as u32 == 64 - r.mask.leading_zeros(),
            "the mask of a node is not its variables",
        );
    }
    /// `nargs` and `head` of an application of 1 to 63 arguments are exact.
    pub fn spine(n: u32) {
        let (mut m, mut k) = (n, 0);
        while nd(m).tag == APP {
            m = nd(m).a;
            k += 1
        }
        that(k > 0 && k == nd(n).nargs as u32 && m == nd(n).head, "the number of arguments or the head of a spine");
    }
    /// Each counter is one more, and nothing else has changed.
    pub fn binders(at: u64, below: u64) {
        that(
            kx(below) == kx(at) + 1
                && ky(below) == ky(at) + 1
                && top(below) == top(at) + 1
                && (at | below) >> (2 * KB + TB) == 0
                && kx(at).max(ky(at)) <= top(at),
            "a counter of binders is full",
        );
    }
}
/// A comparison is over. The trace is printed when the program ends.
#[cfg(flow_trace)]
fn trace_end(ok: bool) {
    extern "C" {
        fn atexit(f: extern "C" fn()) -> i32;
    }
    extern "C" fn print() {
        eprintln!("trace {:08x} comparisons {} pairs {} yes {}", flow::traced(), w().count[0], w().count[1], w().count[2])
    }
    let w = w();
    if w.count[0] == 0 {
        unsafe { atexit(print) };
    }
    w.count[0] += 1;
    w.count[1] += w.pairs as u64;
    w.count[2] += ok as u64;
    flow::trace(&[ok as u64, w.pairs as u64, w.nf as u64]);
    if ok {
        for i in 0..w.nf {
            flow::trace(&w.found[i])
        }
    }
}
