//! From a pair (domain A, type B) to the program that says when they are equal.
//!
//! A is read under the spine of the function (side 0: its variable j is argument j from the end, its level parameters
//! those of the head), B under the spine of the argument (side 1), or it is the domain of a variable of the context:
//! then its variable is a slot (`St::shape`) and its levels stand as they are (side 2). The walk goes through both
//! terms at once. Where both show the same structure it goes down; where one shows a variable, the argument in that
//! variable's cell must match what the other side shows (`matchp`). Everything it asks for is written down as an
//! equality of two words. What it cannot write down ends in `stop`: no program, no answer.
use super::code::*;
use super::dom::{doms, CONTEXT, LEVEL, LITERAL, SHAPE, VMAX};
use crate::heap::*;
use crate::kernel::*;
use crate::level::LNode;

const MAXC: usize = 496;
const MAXS: usize = 160;
const MSP: usize = 256;
const LO: u32 = 1 << 15; // results of level operations, until it is known where they lie: behind the last fetch
/// Constants a program may have (`room` keeps more words free than these and the rest of a program take), and steps of
/// the compiler for one.
const CONSTS: usize = 4096;
const WORK: u32 = 10_000;
/// The compiler's memos, powers of two.
const LM: usize = if TINY { 2 } else { 32 };
const CM: usize = if TINY { 2 } else { 64 };
const PM: usize = if TINY { 2 } else { 64 };
const WM: usize = if TINY { 2 } else { 64 };
const PMEM: usize = if TINY { 2 } else { 128 };
const TM: usize = if TINY { 1 } else { 16 };
/// The number of a program in the memos' keys has this many bits (19 is the room there is); then they are emptied.
const GENB: u32 = if TINY { 3 } else { 19 };
const S_LIMIT: u32 = 1;
const S_ARITY: u32 = 2;
const S_HEAD: u32 = 3;
const S_LEVEL: u32 = 4;
const S_ETA: u32 = 5;
const S_LOCAL: u32 = 6;
const S_OUTER: u32 = 7;
const S_PAT: u32 = 8;
const S_MODE: u32 = 9;
const S_LIT: u32 = 10;
const S_PROJ: u32 = 11;
const S_KIND: u32 = 12;
const S_VAR: u32 = 13;

/// What the compiler works with; one of it, kept from one program to the next.
pub struct Sc {
    cl: [u32; MAXC + 16], // equalities that must hold as they are
    cr: [u32; MAXC + 16],
    n: usize,
    lx: [u32; 136], // equalities of levels: ids first, then the complete comparison
    ly: [u32; 136],
    nl: usize,
    fo: [u32; 64],
    nf: usize,
    lo: [(u32, u32); 32], // cell | operation << 28, cell
    nlo: usize,
    sp: [[u32; 4]; MAXS],
    nsp: usize,
    ps: [(u32, u32, u32); 256],
    psp: usize,
    ms: [(u32, u32, u32); MSP],
    nm: [(u32, u32); 32], // cell of a parameter's name, name
    nnm: usize,
    lm: [(u32, u32, u32); LM],      // pairs of levels: (level, level, program and sides)
    cm: [(u32, u32, u32); CM],      // cell of a level: (level, side and program, cell)
    pm: [(u32, u32, u32); PM],      // cell of a parameter: (name, side and program, cell)
    wm: [(u32, u32, u32, u32); WM], // pairs met in this program
    pmem: [(u32, u32, u32); PMEM],  // patterns met: (node, side, depths and program, cell)
    tm: [(u64, u32); TM],
    ntm: usize,
    vv: u64,
    vmap: [u8; VMAX],
    head: [u32; 2], // a node whose spine has the head, for the levels by slot
    s1: u32,        // 1, or 2: B's levels stand as they are
    ctx: bool,
    da: u32,
    db: u32,
    ncell: u32,
    start: usize,
    clen: usize,
    gen: u32,
    stop: u32,
    /// Steps of the compiler: levels and terms share subterms, a walk through them need not end soon.
    work: u32,
    lv: bool,
    su: bool,
    long: bool,
}
struct Comp<'a> {
    k: &'a mut Kernel,
    s: &'static mut Sc,
    code: *mut u32,
}
/// r has no variable from d on that is loose, and no level parameter that would have to be read through a list: an id
/// says what it is.
#[inline(always)]
fn fixed(r: &Rec, d: u32, side: u32) -> bool {
    r.range as u32 <= d && (side == 2 || r.flags & F_LP == 0)
}
#[inline(always)]
fn lnode(k: &Kernel, l: u32) -> (u32, u32, u32) {
    match k.lv.get(l) {
        LNode::Zero => (0, 0, 0),
        LNode::Succ(a) => (1, a, 0),
        LNode::Max(a, b) => (2, a, b),
        LNode::IMax(a, b) => (3, a, b),
        LNode::Param(p) => (4, p, 0),
    }
}
impl<'a> Comp<'a> {
    /// The cell of variable j of a side.
    #[inline(always)]
    fn cell(&mut self, side: u32, j: u32) -> u32 {
        let s = &mut *self.s;
        if side == 0 {
            if j >= 64 {
                s.stop = S_LIMIT;
                return 0;
            }
            s.da = s.da.max(j + 1);
            return CA + j;
        }
        let j = if s.ctx {
            let z = if (j as usize) < VMAX { s.vmap[j as usize] as u32 } else { 0 };
            if z == 0 {
                s.stop = S_LIMIT;
                return 0;
            }
            z - 1
        } else {
            j
        };
        if j >= 64 {
            s.stop = S_LIMIT;
            return 0;
        }
        s.db = s.db.max(j + 1);
        CX + j
    }
    #[inline(always)]
    fn cmp(&mut self, l: u32, r: u32) {
        let s = &mut *self.s;
        if s.n >= MAXC {
            s.stop = S_LIMIT;
            return;
        }
        s.cl[s.n] = l;
        s.cr[s.n] = r;
        s.n += 1;
    }
    /// A constant of the program.
    #[inline(always)]
    fn word(&mut self, v: u32) -> u32 {
        let c = self.s.clen;
        if c >= self.s.start + CONSTS {
            self.s.stop = S_LIMIT;
            return 0;
        }
        unsafe { *self.code.add(c) = v }
        self.s.clen = c + 1;
        c as u32
    }
    #[inline(always)]
    fn cmpc(&mut self, l: u32, v: u32) {
        let c = self.word(v);
        self.cmp(l, c)
    }

    /// `cmp` and `cmpc` where `matchp` has made sure that there is room.
    #[inline(always)]
    fn eq(&mut self, l: u32, r: u32) {
        let s = &mut *self.s;
        debug_assert!(s.n < MAXC);
        unsafe {
            *s.cl.get_unchecked_mut(s.n) = l;
            *s.cr.get_unchecked_mut(s.n) = r;
        }
        s.n += 1;
    }
    #[inline(always)]
    fn put(&mut self, l: u32, v: u32) {
        let c = self.s.clen;
        debug_assert!(c < self.s.start + CONSTS);
        unsafe { *self.code.add(c) = v }
        self.s.clen = c + 1;
        self.eq(l, c as u32)
    }

    // --------------------------------------------------------------------------------------------- levels
    /// Two words must hold equal levels.
    #[inline(always)]
    fn leq(&mut self, l: u32, r: u32) {
        let s = &mut *self.s;
        if s.nl >= 120 {
            s.stop = S_LIMIT;
            return;
        }
        s.lx[s.nl] = l;
        s.ly[s.nl] = r;
        s.nl += 1;
    }
    /// The cell with the level of parameter p on a side; the program tests that the slot belongs to p.
    fn pcell(&mut self, p: u32, side: u32) -> u32 {
        let g = self.s.gen << 1 | side;
        let i = (p << 1 | side) as usize & (PM - 1);
        if self.s.pm[i].0 == p && self.s.pm[i].1 == g {
            return self.s.pm[i].2;
        }
        let h = head_of(self.s.head[side as usize]);
        let Some(q) = (0..8).find(|&q| h.0[8 + q] == p) else {
            self.s.stop = S_LEVEL;
            return 0;
        };
        let c = CL + 24 * side + q as u32;
        let s = &mut *self.s;
        s.lv = true;
        if s.nnm >= 32 {
            s.stop = S_LIMIT;
            return 0;
        }
        s.nm[s.nnm] = (c + 8, p);
        s.nnm += 1;
        s.pm[i] = (p, g, c);
        c
    }
    /// The word that holds level l of a side: a constant, a parameter's level, its successor, or the result of an
    /// operation.
    #[inline(always)]
    fn lcell(&mut self, l: u32, side: u32) -> u32 {
        let k = self.s.gen << 2 | side;
        let i = (l << 1 ^ side) as usize & (CM - 1);
        let m = self.s.cm[i];
        if m.0 == l && m.1 == k {
            return m.2;
        }
        let c = self.lcell_new(l, side);
        // after a stop the word means nothing, and no program comes of it
        self.s.cm[i] = (l, k, c);
        c
    }
    fn lcell_new(&mut self, l: u32, side: u32) -> u32 {
        if !self.go_on() {
            return 0;
        }
        if side == 2 || !self.k.lv.has_param(l) {
            // no word may stand for a level with such a number (`NOLEVEL`)
            let l = self.k.lv.canon(l);
            if l >= NOLEVEL {
                self.s.stop = S_LIMIT;
                return 0;
            }
            return self.word(l);
        }
        let (t, a, b) = lnode(self.k, l);
        if t == 4 {
            return self.pcell(a, side);
        }
        if t == 1 {
            if let (4, p, _) = lnode(self.k, a) {
                self.s.su = true;
                return self.pcell(p, side) + 16;
            }
        }
        let x = self.lcell(a, side);
        let y = if t == 1 { 0 } else { self.lcell(b, side) };
        let s = &mut *self.s;
        let w = (x | t << 28, y);
        for i in 0..s.nlo {
            if s.lo[i] == w {
                return LO + i as u32;
            }
        }
        if s.nlo >= 32 {
            s.stop = S_LIMIT;
            return 0;
        }
        s.lo[s.nlo] = w;
        s.nlo += 1;
        LO + s.nlo as u32 - 1
    }
    /// Level l of a side is the level in cell z.
    fn level_is(&mut self, z: u32, l: u32, side: u32) {
        let c = self.lcell(l, side);
        self.leq(z, c)
    }
    /// One more step; false when the compiler has stopped.
    #[inline(always)]
    fn go_on(&mut self) -> bool {
        self.s.work += 1;
        if self.s.work > WORK && self.s.stop == 0 {
            self.s.stop = S_LIMIT
        }
        self.s.stop == 0
    }
    /// Level l of side s against level m of side t.
    #[inline(always)]
    fn levels(&mut self, l: u32, s: u32, m: u32, t: u32) {
        // the same two levels meet at each constant of a type
        let key = (l, m, self.s.gen << 4 | s << 2 | t);
        let z = &mut self.s.lm[(l ^ m << 2) as usize & (LM - 1)];
        if *z == key {
            return;
        }
        *z = key;
        self.levels_new(l, s, m, t)
    }
    fn levels_new(&mut self, l: u32, s: u32, m: u32, t: u32) {
        if !self.go_on() {
            return;
        }
        let hl = s < 2 && self.k.lv.has_param(l);
        let hm = t < 2 && self.k.lv.has_param(m);
        if !hl && !hm {
            if l != m && !self.k.lv.eq(l, m) {
                self.s.stop = S_LEVEL
            }
            return;
        }
        if l == m && s == t {
            return;
        }
        if let (LNode::Succ(a), LNode::Succ(b)) = (self.k.lv.get(l), self.k.lv.get(m)) {
            return self.levels_new(a, s, b, t);
        }
        let (x, y) = (self.lcell(l, s), self.lcell(m, t));
        if x != y {
            self.leq(x, y)
        }
    }
    /// A list of at most eight levels: a program has slots for no more.
    #[inline(always)]
    fn few(&self, i: u32) -> Option<([u32; 8], usize)> {
        let l = self.k.lv.list(i);
        let mut a = [0; 8];
        if l.len() > 8 {
            return None;
        }
        for q in 0..l.len() {
            a[q] = l[q]
        }
        Some((a, l.len()))
    }
    fn lists(&mut self, i: u32, j: u32) {
        if i == j && !self.k.lv.list_has_param(i) {
            return;
        }
        let (Some((x, n)), Some((y, m))) = (self.few(i), self.few(j)) else {
            self.s.stop = S_LIMIT;
            return;
        };
        if n != m {
            self.s.stop = S_LEVEL;
            return;
        }
        for q in 0..n {
            if self.s.stop != 0 {
                return;
            }
            self.levels(x[q], 0, y[q], self.s.s1);
        }
    }

    // --------------------------------------------------------------------------------------------- a cell against a
    // pattern
    /// Fetch the node in cell c: its sig and its end after m arguments, these, and with `kind` 1 the end's name and
    /// levels; kind 2: a sort's level.
    fn fetch(&mut self, c: u32, m: u32, kind: u32) -> u32 {
        let s = &mut *self.s;
        let base = s.ncell;
        s.ncell += m + if kind == 1 { 10 } else { 2 };
        if s.ncell > CEND || s.nf >= 64 || m > 127 || c >= CEND {
            s.stop = S_LIMIT;
            return base;
        }
        s.fo[s.nf] = c
            | (if kind == 2 {
                32
            } else if m > 15 {
                s.long = true;
                64 + 2 * m + kind
            } else {
                m + 16 * kind
            }) << 16;
        s.nf += 1;
        base
    }
    fn special(&mut self, x: [u32; 4]) {
        let s = &mut *self.s;
        if s.nsp >= MAXS {
            s.stop = S_LIMIT;
            return;
        }
        s.sp[s.nsp] = x;
        s.nsp += 1;
    }
    /// The cell of a pattern's variable i, e binders inside the pattern, d binders of the walk above it. A binder of
    /// the walk cannot occur in an argument.
    #[inline(always)]
    fn pvar(&mut self, i: u32, e: u32, d: u32, side: u32) -> u32 {
        if i < e + d {
            self.s.stop = S_OUTER;
            return 0;
        }
        self.cell(side, i - e - d)
    }
    /// The node in cell z, e binders inside, is what the variable's cell v holds.
    #[inline(always)]
    fn is_var(&mut self, z: u32, v: u32, e: u32) {
        if e == 0 {
            self.eq(z, v)
        } else {
            self.special([0, z, v, e])
        }
    }
    /// The node in cell c0, a term of the context, is the pattern p0 of a side, which stands below d binders of the
    /// walk.
    fn matchp(&mut self, c0: u32, p0: u32, side: u32, d: u32) {
        let key = (c0 as u64 | (p0 as u64) << 32, d);
        for i in 0..self.s.ntm {
            if self.s.tm[i] == key {
                return;
            }
        }
        if self.s.ntm < TM {
            self.s.tm[self.s.ntm] = key;
            self.s.ntm += 1
        }
        let mut msp = 0usize;
        let (mut c, mut p, mut e) = (c0, p0, 0u32);
        loop {
            let r = nd(p);
            let nargs = r.nargs as u32;
            // one pattern puts down at most nargs + 3 equalities, as many constants, and as many patterns that wait:
            // `put` and `eq` do not ask again
            let few = nargs as usize + 4;
            if nargs == crate::heap::NARGS_MAX as u32
                || r.range == RANGE_MAX
                || msp + few > MSP
                || self.s.n + few > MAXC
                || self.s.clen + few > self.s.start + CONSTS
            {
                self.s.stop = S_LIMIT
            }
            if self.s.stop != 0 {
                return;
            }
            if fixed(r, e, side) {
                self.put(c, p)
            } else if r.tag == BVAR {
                let v = self.pvar(r.a, e, d, side);
                self.is_var(c, v, e)
            } else if r.range as u32 > e && r.range as u32 <= e + d {
                self.s.stop = S_OUTER
            } else {
                match r.tag {
                    APP | CONST => {
                        let h = nd(r.head);
                        let mask = if h.tag == CONST && nargs <= 64 { self.k.tele(h.a).pmask } else { 0 };
                        // the arguments from the end, down to a prefix that an id settles
                        let base = self.s.ncell;
                        let (mut q, mut w, mut pos, mut z) = (r, p, nargs, base + 2);
                        while pos != 0 && !fixed(q, e, side) {
                            pos -= 1;
                            if mask >> (pos & 63) & 1 == 0 {
                                let y = nd(q.b);
                                if fixed(y, e, side) {
                                    self.put(z, q.b)
                                } else if y.tag == BVAR {
                                    let v = self.pvar(y.a, e, d, side);
                                    self.is_var(z, v, e)
                                } else {
                                    let o = self.met(q.b, side, d, e, z);
                                    if o != 0 {
                                        self.eq(z, o)
                                    } else {
                                        self.s.ms[msp] = (z, q.b, e);
                                        msp += 1
                                    }
                                }
                            }
                            z += 1;
                            w = q.a;
                            q = nd(w);
                        }
                        let whole = fixed(q, e, side);
                        let poly = !whole && q.tag == CONST;
                        self.fetch(c, nargs - pos, poly as u32);
                        if whole || poly {
                            self.put(base, r.tag as u32 | nargs << 16)
                        }
                        if whole {
                            self.put(base + 1, w)
                        } else if poly {
                            self.put(base + 1, q.a);
                            let Some((ls, n)) = self.few(q.b) else {
                                self.s.stop = S_LIMIT;
                                return;
                            };
                            for j in 0..n {
                                self.level_is(z + j as u32, ls[j], side)
                            }
                        } else if q.tag == BVAR && pos == 0 && q.a >= e {
                            let v = self.pvar(q.a, e, d, side);
                            self.is_var(base + 1, v, e);
                            self.special([1, c, v, nargs]);
                        } else {
                            self.s.stop = S_PAT
                        }
                    }
                    PI | LAM => {
                        let base = self.fetch(c, 1, 0);
                        self.put(base, r.tag as u32);
                        self.s.ms[msp] = (base + 1, r.a, e);
                        self.s.ms[msp + 1] = (base + 2, r.b, e + 1);
                        msp += 2;
                    }
                    SORT => {
                        let base = self.fetch(c, 0, 2);
                        self.put(base, SORT as u32);
                        self.level_is(base + 1, r.a, side);
                    }
                    _ => self.s.stop = S_PAT,
                }
            }
            if self.s.stop != 0 || msp == 0 {
                return;
            }
            msp -= 1;
            (c, p, e) = self.s.ms[msp];
        }
    }
    /// Was this pattern matched before in this program, at the same depths? Then the cell it was matched with; if not,
    /// z is noted, and 0.
    #[inline(always)]
    fn met(&mut self, p: u32, side: u32, d: u32, e: u32, z: u32) -> u32 {
        if d > 31 || e > 63 {
            return 0;
        }
        let k = self.s.gen << 13 | d << 8 | e << 2 | side;
        let m = &mut self.s.pmem[number_of(p) as usize & (PMEM - 1)];
        if m.0 == p && m.1 == k {
            return m.2;
        }
        *m = (p, k, z);
        0
    }

    // --------------------------------------------------------------------------------------------- both terms at once
    #[inline(always)]
    fn push(&mut self, x: u32, y: u32, d: u32) {
        let (p, q) = (nd(x), nd(y));
        if x == y && fixed(p, d, 0) {
            return;
        }
        if p.tag == BVAR && q.tag == BVAR && p.a >= d && q.a >= d {
            return self.two_vars(p.a - d, q.a - d);
        }
        let s = &mut *self.s;
        let z = &mut s.wm[number_of(x ^ y << 1) as usize & (WM - 1)];
        if *z == (x, y, d, s.gen) {
            return;
        }
        *z = (x, y, d, s.gen);
        s.ps[s.psp] = (x, y, d);
        s.psp += 1;
    }
    /// Variable i of A against variable j of B.
    #[inline(always)]
    fn two_vars(&mut self, i: u32, j: u32) {
        let l = self.cell(0, i);
        let r = self.cell(1, j);
        if self.s.stop != 0 {
            return;
        }
        let (i, j) = (l - CA, r - CX);
        if i | j < 8 {
            let m = 1u64 << (i << 3 | j);
            if self.s.vv & m != 0 {
                return;
            }
            self.s.vv |= m;
        }
        self.cmp(l, r);
    }
    fn walk(&mut self, a: u32, b: u32) {
        self.push(a, b, 0);
        while self.s.psp > 0 && self.go_on() {
            self.s.psp -= 1;
            let (mut x, mut y, d) = self.s.ps[self.s.psp];
            let (mut p, mut q) = (nd(x), nd(y));
            if p.range == RANGE_MAX || q.range == RANGE_MAX || self.s.psp + p.nargs as usize + 4 > 256 {
                self.s.stop = S_LIMIT;
                return;
            }
            if p.tag == BVAR && p.a >= d {
                let l = self.cell(0, p.a - d);
                if self.s.stop == 0 {
                    let s1 = self.s.s1;
                    self.matchp(l, y, s1, d)
                }
                continue;
            }
            if q.tag == BVAR && q.a >= d {
                // a variable of the context is no application, constant or binder
                if self.s.ctx {
                    self.s.stop = S_VAR;
                    return;
                }
                let r = self.cell(1, q.a - d);
                if self.s.stop == 0 {
                    self.matchp(r, x, 0, d)
                }
                continue;
            }
            if p.tag != q.tag {
                self.s.stop = if p.tag == LAM || q.tag == LAM { S_ETA } else { S_KIND };
                return;
            }
            match p.tag {
                APP => {
                    if p.nargs != q.nargs || p.nargs == crate::heap::NARGS_MAX {
                        self.s.stop = S_ARITY;
                        return;
                    }
                    let mut pos = p.nargs as u32;
                    let (g, h) = (nd(p.head), nd(q.head));
                    let mut mask = 0;
                    if g.tag == CONST && h.tag == CONST {
                        if g.a != h.a {
                            self.s.stop = S_HEAD;
                            return;
                        }
                        if pos <= 64 {
                            mask = self.k.tele(g.a).pmask
                        }
                    }
                    while pos > 0 {
                        if x == y && fixed(p, d, 0) {
                            break;
                        }
                        pos -= 1;
                        if mask >> (pos & 63) & 1 == 0 {
                            self.push(p.b, q.b, d)
                        }
                        x = p.a;
                        y = q.a;
                        p = nd(x);
                        q = nd(y);
                    }
                    if pos == 0 {
                        self.push(x, y, d)
                    }
                }
                PI | LAM => {
                    self.push(p.b, q.b, d + 1);
                    self.push(p.a, q.a, d)
                }
                LET => {
                    self.push(p.c, q.c, d + 1);
                    self.push(p.b, q.b, d);
                    self.push(p.a, q.a, d)
                }
                SORT => {
                    let s1 = self.s.s1;
                    self.levels(p.a, 0, q.a, s1)
                }
                CONST => {
                    if p.a != q.a {
                        self.s.stop = S_HEAD;
                        return;
                    }
                    self.lists(p.b, q.b)
                }
                PROJ => {
                    if p.a != q.a || p.b != q.b {
                        self.s.stop = S_PROJ;
                        return;
                    }
                    self.push(p.c, q.c, d)
                }
                BVAR => {
                    self.s.stop = S_LOCAL;
                    return;
                }
                _ => {
                    if x != y {
                        self.s.stop = S_LIT;
                        return;
                    }
                }
            }
        }
    }
}
impl Kernel {
    /// The program of a pair. f, x: the spines it is asked for (their heads show where a parameter's level lies).
    /// key: domain << 32 | the type of the argument, its lowest two bits the mode: see `CONTEXT` in `pair_dom.rs`.
    #[cold]
    #[inline(never)]
    pub(super) unsafe fn pair_compile(&mut self, key: u64, f: u32, x: u32) -> Ent {
        let start = room();
        let (a, mode, b) = ((key >> 32) as u32, key as u32 & 3, key as u32 & !3);
        let s = &mut *std::ptr::addr_of_mut!(SC);
        s.n = 0;
        s.nl = 0;
        s.nf = 0;
        s.nlo = 0;
        s.nsp = 0;
        s.psp = 0;
        s.nnm = 0;
        s.ntm = 0;
        s.vv = 0;
        s.da = 0;
        s.db = 0;
        s.ncell = CN;
        s.stop = 0;
        s.lv = false;
        s.su = false;
        s.long = false;
        s.gen = (s.gen + 1) & ((1 << GENB) - 1);
        if s.gen == 0 {
            // the memos hold the number of the program: it starts again, they are emptied
            s.pm = [(0, 0, 0); PM];
            s.lm = [(0, 0, 0); LM];
            s.cm = [(0, 0, 0); CM];
            s.wm = [(0, 0, 0, 0); WM];
            s.pmem = [(0, 0, 0); PMEM];
            s.gen = 1;
        }
        s.head = [f, x];
        s.start = start;
        s.clen = start;
        s.work = 0;
        s.ctx = mode == CONTEXT;
        s.s1 = if mode == 0 { 1 } else { 2 };
        if s.ctx {
            st().st.ctx_miss += 1
        } else {
            st().st.miss += 1
        }
        let code = cells();
        let mut c = Comp { k: self, s, code };
        match mode {
            0 => c.walk(a, b),
            LEVEL => {
                let (r, b) = (nd(a), b >> 2);
                if r.tag == SORT {
                    c.levels(r.a, 0, b, 2)
                } else if r.tag == BVAR {
                    let l = c.cell(0, r.a);
                    if c.s.stop == 0 {
                        let z = c.fetch(l, 0, 2);
                        c.cmpc(z, SORT as u32);
                        let w = c.word(b);
                        c.leq(z + 1, w);
                    }
                } else {
                    c.s.stop = S_MODE
                }
            }
            LITERAL => {
                let r = nd(a);
                if a == b {
                } else if r.tag == BVAR {
                    let l = c.cell(0, r.a);
                    c.cmpc(l, b)
                } else {
                    c.s.stop = S_MODE
                }
            }
            _ => {
                if is_file(b) {
                    c.walk(a, b)
                } else {
                    let sh = doms().shapes[((key as u32 ^ SHAPE) >> 2) as usize];
                    let vs = &doms().vars[sh.vars as usize..][..sh.nv as usize];
                    for (i, &v) in vs.iter().enumerate() {
                        c.s.vmap[v as usize] = i as u8 + 1
                    }
                    c.walk(a, sh.rep);
                    for &v in vs {
                        c.s.vmap[v as usize] = 0
                    }
                }
            }
        }
        let s = c.s;
        if s.n + s.nnm + s.nl > MAXC || s.ncell + s.nlo as u32 > CEND {
            s.stop = if s.stop == 0 { S_LIMIT } else { s.stop }
        }
        if s.stop != 0 {
            if COUNT {
                st().st.stop[s.stop as usize] += 1
            }
            return Ent { key, off: 0, kind: 0 };
        }
        // the names stand with the equalities that must hold as they are
        for i in 0..s.nnm {
            let (l, p) = s.nm[i];
            *code.add(s.clen) = p;
            s.cl[s.n] = l;
            s.cr[s.n] = s.clen as u32;
            s.n += 1;
            s.clen += 1;
        }
        let nt = s.n;
        let base = s.ncell;
        let place = |c: u32| if c >= LO && c < FIRST { c - LO + base } else { c };
        // only results of level operations have to be placed
        if s.nlo == 0 {
            for i in 0..s.nl {
                s.cl[s.n + i] = s.lx[i];
                s.cr[s.n + i] = s.ly[i]
            }
        } else {
            for i in 0..s.nl {
                s.cl[s.n + i] = place(s.lx[i]);
                s.cr[s.n + i] = place(s.ly[i])
            }
        }
        s.n += s.nl;
        let nb = (s.n + 7) / 8;
        for i in s.n..nb * 8 {
            s.cl[i] = 0;
            s.cr[i] = 0
        }
        let o = s.clen;
        let one = s.nf + s.nlo + s.nsp == 0 && nb == 1 && s.da <= 4 && s.db <= 4;
        let kind = if nb == 0 && s.nsp == 0 {
            1
        } else if one {
            3 + 5 * s.da
                + s.db
                + if s.su {
                    50
                } else if s.lv {
                    25
                } else {
                    0
                }
        } else {
            2
        };
        if kind == 1 {
            s.clen = start;
            return Ent { key, off: 0, kind };
        }
        *code.add(o) = s.da | s.db << 8 | (s.nf as u32) << 16 | (nb as u32) << 24;
        *code.add(o + 1) = nt as u32 | (s.nsp as u32) << 16 | (s.nlo as u32) << 24;
        let mut w = o + 2;
        for i in 0..s.nf {
            *code.add(w) = s.fo[i];
            w += 1
        }
        for i in 0..s.nlo {
            let (x, y) = s.lo[i];
            *code.add(w) = place(x & OFF) | x >> 28 << 28;
            *code.add(w + 1) = place(y);
            w += 2;
        }
        for i in 0..nb {
            for j in 0..8 {
                *code.add(w + j) = s.cl[8 * i + j];
                *code.add(w + 8 + j) = s.cr[8 * i + j]
            }
            w += 16;
        }
        // heads that are variables first: after them every cell is known to hold a node
        for what in [1, 0] {
            for i in 0..s.nsp {
                if s.sp[i][0] == what {
                    for j in 0..4 {
                        *code.add(w + j) = s.sp[i][j]
                    }
                    w += 4
                }
            }
        }
        st().clen = w;
        Ent { key, off: o as u32 | if s.lv { F_LV } else { 0 } | if s.su { F_SU } else { 0 }, kind }
    }
}
