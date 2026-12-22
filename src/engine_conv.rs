//! Engine: equality of nodes without loose variables. The order of the rules was found by counting: of the orders
//! tried, this one took the fewest instructions on mathlib.
use crate::clo::*;
use crate::engine::*;
use crate::engine_head::*;
use crate::engine_inst::*;
use crate::heap::*;
use crate::info::*;
use crate::kernel::*;
use crate::nat::Nat;

/// Steps for the comparison of the arguments of one definition: a probe that says "equal" or hands over to unfolding.
const B_ABBREV: u64 = 512;
const B_DEF: u64 = 4096;
/// So many forms of one side are looked at while the value of the other waits.
const WAIT: usize = 64;
/// Steps for the value of a closed number before the terms are compared as they stand: what both sides share need not
/// be computed.
const B_NUM: u64 = 1024;

/// What the native operations at two heads say: an answer, nothing moves any more, or the two terms as they are now.
enum Ops {
    Said(bool),
    Stuck,
    Now(u32, u32),
}

impl Kernel {
    #[inline(always)]
    pub(crate) fn e_find(&mut self, mut x: u32) -> u32 {
        loop {
            let p = me(x).uf;
            if p == 0 {
                return x;
            }
            let q = me(p).uf;
            if q == 0 {
                return p;
            }
            me(x).uf = q;
            x = q;
        }
    }
    fn e_union(&mut self, a: u32, b: u32) {
        let (a, b) = (self.e_find(a), self.e_find(b));
        if a != b {
            if a < b {
                me(b).uf = a
            } else {
                me(a).uf = b
            }
        }
    }
    /// Half of all questions end at the first line or the second; they are asked where they come up.
    #[inline(always)]
    pub(crate) fn e_conv(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let (x, y) = (self.e_find(a), self.e_find(b));
        x == y || self.e_conv_new(a, b, x, y)
    }
    /// x and y stand for the classes of a and b, and differ.
    #[inline(never)]
    fn e_conv_new(&mut self, a: u32, b: u32, x: u32, y: u32) -> bool {
        if self.en.over {
            return false;
        }
        self.e_deep();
        if let Some(r) = self.e_quick(a, b) {
            if self.en.over {
                return false;
            }
            if r {
                self.audit_nodes("quick", a, b);
                self.e_union(x, y)
            }
            return r;
        }
        let (x, y) = if x < y { (x, y) } else { (y, x) };
        let key = (x as u64) << 32 | y as u64;
        let s = (key.wrapping_mul(0x9E3779B97F4A7C15) >> 44) as usize;
        if self.en.neg[s] == key {
            return false;
        }
        if self.e_tick() {
            return false;
        }
        let r = self.e_conv_slow(a, b);
        if self.en.over {
            return false;
        }
        if r {
            self.audit_nodes("conv_slow", a, b);
            self.e_union(a, b)
        } else {
            self.en.neg[s] = key
        }
        r
    }
    /// Answers that need no reduction.
    #[inline(always)]
    fn e_quick(&mut self, a: u32, b: u32) -> Option<bool> {
        let (x, y) = (nd(a), nd(b));
        match (x.tag, y.tag) {
            (SORT, SORT) => Some(self.e_level_eq(x.a, y.a)),
            (LAM, LAM) | (PI, PI) => Some(self.e_conv_binder(a, b)),
            // two ids may be one number: by value (condition 53)
            (NAT, NAT) => Some(
                x.a == y.a && x.b == y.b && x.c == y.c
                    || x.c != 0 && y.c != 0 && self.ex.natval(a) == self.ex.natval(b),
            ),
            (STR, STR) => Some(x.a == y.a || self.ex.str(x.a) == self.ex.str(y.a)),
            (BYTES, BYTES) => Some(x.a == y.a || self.ex.bytes(x.a) == self.ex.bytes(y.a)),
            (SORT, PI) | (PI, SORT) => Some(false),
            _ => None,
        }
    }
    /// Two binders of one kind: a comparison of closures with its own local variables.
    fn e_conv_binder(&mut self, a: u32, b: u32) -> bool {
        let (lf, lb) = (self.en.lf, self.en.lbase);
        self.en.lf = self.en.ln;
        self.en.lbase = nd(a).cell.max(nd(b).cell) as u32;
        let r = self.cw(Cl { n: a, e: 0, k: 0 }, Cl { n: b, e: 0, k: 0 });
        self.en.ln = self.en.lf;
        self.en.lf = lf;
        self.en.lbase = lb;
        r
    }

    // ------------------------------------------------------------------------------------------ arguments under a
    // budget
    #[inline(always)]
    pub(crate) fn e_budget(&self, i: &Info) -> u64 {
        if i.kind != K_DEF {
            u64::MAX
        } else if i.height == u32::MAX || i.height == 0 {
            B_ABBREV
        } else {
            B_DEF
        }
    }
    #[inline(always)]
    pub(crate) fn e_open_probe(&mut self, budget: u64) -> u64 {
        let lim = self.en.limit;
        if budget != u64::MAX {
            self.en.limit = lim.min(self.en.steps.saturating_add(budget))
        }
        lim
    }
    /// True when the probe ran out of its own budget, and not of the budget around it. Only here `over` is ever
    /// cleared, and never when something else than a budget set it.
    #[inline(always)]
    pub(crate) fn e_close_probe(&mut self, lim: u64) -> bool {
        self.en.limit = lim;
        if self.en.over && self.en.steps <= lim && self.en.dead == "" {
            self.en.over = false;
            return true;
        }
        false
    }
    /// Pairs whose arguments were compared in vain (different, or the budget ran out): not again.
    #[inline(always)]
    fn e_fp_slot(a: u32, b: u32) -> usize {
        (((a as u64) << 32 | b as u64).wrapping_mul(0x9E3779B97F4A7C15) >> 46) as usize
    }
    #[inline(always)]
    fn e_failed(&self, a: u32, b: u32) -> bool {
        self.en.fp[Self::e_fp_slot(a, b)] == [a, b]
    }
    #[inline(always)]
    pub(crate) fn e_set_failed(&mut self, a: u32, b: u32) {
        self.en.fp[Self::e_fp_slot(a, b)] = [a, b]
    }
    /// The k arguments of two spines pairwise, the first one first; positions of the mask are proofs of one proposition
    /// when the others are equal.
    fn e_conv_args(&mut self, a: u32, b: u32, k: usize, mask: u64) -> bool {
        if k == 1 {
            return mask & 1 != 0 || self.e_conv(nd(a).b, nd(b).b);
        }
        let p0 = self.en.ptop;
        let (mut x, mut y) = (a, b);
        let mut m = 0;
        for i in (0..k).rev() {
            if x == y {
                break;
            }
            let (rx, ry) = (nd(x), nd(y));
            if rx.b != ry.b && !(i < 64 && mask >> i & 1 != 0) {
                self.e_push_pool(rx.b);
                self.e_push_pool(ry.b);
                m += 1;
            }
            x = rx.a;
            y = ry.a;
        }
        let mut ok = true;
        while m > 0 {
            m -= 1;
            let (u, v) = (self.en.pool[(p0 + 2 * m) as usize], self.en.pool[(p0 + 2 * m + 1) as usize]);
            if !self.e_conv(u, v) {
                ok = false;
                break;
            }
        }
        self.en.ptop = p0;
        ok
    }
    /// Two applications of one constant: true when the arguments are equal, false when that settles it (an inductive
    /// type), None: unfold.
    fn e_probe(&mut self, a: u32, b: u32, k: usize, name: u32) -> Option<bool> {
        if self.e_failed(a, b) {
            return None;
        }
        let i = self.tele(name);
        let lim = self.e_open_probe(self.e_budget(i));
        let r = self.e_conv_args(a, b, k, if k <= i.arity as usize { i.pmask } else { 0 });
        let dry = self.e_close_probe(lim);
        if self.en.over {
            return None;
        }
        if r && !dry {
            return Some(true);
        }
        if !dry && i.kind == K_IND {
            return Some(false);
        }
        self.e_set_failed(a, b);
        None
    }
    #[inline(always)]
    fn e_def_of(&self, n: u32) -> Option<&'static Info> {
        let h = nd(nd(n).head);
        if h.tag == CONST {
            let i = inf(h.a);
            if i.kind == K_DEF {
                return Some(i);
            }
        }
        None
    }

    // ------------------------------------------------------------------------------------------ successors
    /// Successors both sides show, taken away at once: x + k = y + l is x + (k - m) = y + (l - m). None when a side
    /// shows none.
    #[inline(always)]
    fn e_cancel(&mut self, a: u32, b: u32) -> Option<bool> {
        let (ra, rb) = (nd(a), nd(b));
        if ra.tag != NAT && ra.tag != APP || rb.tag != NAT && rb.tag != APP {
            return None;
        }
        if !self.e_shows(a) || !self.e_shows(b) {
            return None;
        }
        self.e_cancel_(a, b)
    }
    #[inline(always)]
    fn e_shows(&self, n: u32) -> bool {
        let r = nd(n);
        r.tag == NAT
            || r.nargs == 1 && self.e_is_const(r.a, self.en.k.succ_name)
            || r.nargs == 2 && nd(r.b).tag == NAT && self.e_is_const(r.head, self.en.k.add_name)
    }
    #[inline(never)]
    fn e_cancel_(&mut self, a: u32, b: u32) -> Option<bool> {
        let ((x, k), (y, l)) = (self.e_offset(a), self.e_offset(b));
        let big = |x: u32| x != 0 && nd(x).tag == NAT;
        if big(x) || big(y) || k >> 120 != 0 || l >> 120 != 0 {
            let ((x, k), (y, l)) = (self.e_offset_big(a), self.e_offset_big(b));
            if x == 0 && y == 0 {
                return Some(k == l);
            }
            let m = if k.cmp(&l) == std::cmp::Ordering::Greater { l.clone() } else { k.clone() };
            if m.is_zero() {
                return None;
            }
            let (u, v) = (self.e_plus_big(x, k.sub(&m)), self.e_plus_big(y, l.sub(&m)));
            return Some(self.e_conv(u, v));
        }
        if x == 0 && y == 0 {
            return Some(k == l);
        }
        let m = k.min(l);
        if m == 0 {
            return None;
        }
        let (u, v) = (self.e_plus(x, k - m), self.e_plus(y, l - m));
        Some(self.e_conv(u, v))
    }
    fn e_offset_big(&self, n: u32) -> (u32, Nat) {
        let (mut x, mut k) = (n, Nat::from_u64(0));
        loop {
            let r = nd(x);
            if let Some(v) = self.e_numeral(x) {
                return (0, k.add(&v));
            }
            if r.tag != APP {
                return (x, k);
            }
            if self.e_is_const(r.a, self.en.k.succ_name) {
                k = k.add(&Nat::from_u64(1));
                x = r.b;
                continue;
            }
            if r.nargs == 2 && nd(r.b).tag == NAT && self.e_is_const(r.head, self.en.k.add_name) {
                k = k.add(&self.ex.natval(r.b));
                x = nd(r.a).b;
                continue;
            }
            return (x, k);
        }
    }
    fn e_plus_big(&mut self, x: u32, k: Nat) -> u32 {
        if k.is_zero() && x != 0 {
            return x;
        }
        let l = self.mk_nat(k);
        if x == 0 {
            l
        } else {
            self.e_add_lit(x, l)
        }
    }

    // ------------------------------------------------------------------------------------------ the long way
    /// Its head never moves.
    fn e_rigid(&self, n: u32) -> bool {
        let r = nd(n);
        match r.tag {
            SORT | PI | LAM | NAT | STR | BYTES => true,
            CELL => r.c == 0,
            APP | CONST => {
                let h = nd(r.head);
                h.tag == CELL && h.c == 0 || h.tag == CONST && matches!(inf(h.a).kind, K_INERT | K_IND | K_CTOR | K_QMK)
            }
            _ => false,
        }
    }
    fn e_conv_slow(&mut self, a0: u32, b0: u32) -> bool {
        let (mut a, mut b) = (a0, b0);
        let (ra, rb) = (nd(a), nd(b));
        // closed numbers are computed, not compared part by part
        if ra.cell == 0
            && rb.cell == 0
            && self.en.k.nat != 0
            && self.e_def_of(a).is_some()
            && self.e_def_of(b).is_some()
        {
            let t = self.e_type(a);
            if self.en.over {
                return false;
            }
            if t == self.en.k.nat {
                // common successors first: a sum that has no value would give them back one by one
                if let Some(r) = self.e_cancel(a, b) {
                    return r;
                }
                if let Some((x, y)) = self.e_values(a, b) {
                    if x != a || y != b {
                        return self.e_conv(x, y);
                    }
                }
                if self.en.over {
                    return false;
                }
            }
        }
        // same constant at the head: arguments, before anything else
        let mut tried = false;
        if ra.tag == APP && rb.tag == APP && ra.nargs == rb.nargs {
            let (ha, hb) = (nd(ra.head), nd(rb.head));
            if ha.tag == CONST && hb.tag == CONST && ha.a == hb.a && self.e_levels_eq(ha.b, hb.b) {
                tried = true;
                let k = nargs(a);
                if k == nargs(b) {
                    if let Some(r) = self.e_probe(a, b, k, ha.a) {
                        return r;
                    }
                    if self.en.over {
                        return false;
                    }
                }
            }
        }
        // a proof is equal to every proof of the same proposition (rule 4, final)
        if self.e_is_proof(a) {
            let (t, u) = (self.e_type(a), self.e_type(b));
            return !self.en.over && self.e_conv(t, u);
        }
        // the last forms of both sides (R8)
        let (mut past, mut np) = ([(0u32, 0u32); 8], 1);
        past[0] = (a, b);
        loop {
            if self.e_tick() {
                return false;
            }
            let (pa, pb) = (nd(a), nd(b));
            if pa.tag == PROJ
                && pb.tag == PROJ
                && pa.b == pb.b
                && pa.a == pb.a
                && self.e_find(pa.c) == self.e_find(pb.c)
            {
                return true;
            }
            let (a1, b1) = (self.e_core(a), self.e_core(b));
            if self.en.over {
                return false;
            }
            if a1 != a || b1 != b {
                a = a1;
                b = b1;
                if let Some(r) = self.e_same(a, b) {
                    return r;
                }
                tried = false;
            }
            if let Some(r) = self.e_cancel(a, b) {
                return r;
            }
            let (da, db) = (self.e_def_of(a), self.e_def_of(b));
            let (ia, ib) = match (da, db) {
                (None, None) => break,
                (Some(_), None) if self.e_rigid(b) => {
                    let w = self.e_whnf(a);
                    if self.en.over {
                        return false;
                    }
                    if w == a {
                        break;
                    }
                    a = w;
                    tried = false;
                    if let Some(r) = self.e_same(a, b) {
                        return r;
                    }
                    if self.e_def_of(a).is_some() {
                        break;
                    }
                    continue;
                }
                (None, Some(_)) if self.e_rigid(a) => {
                    let w = self.e_whnf(b);
                    if self.en.over {
                        return false;
                    }
                    if w == b {
                        break;
                    }
                    b = w;
                    tried = false;
                    if let Some(r) = self.e_same(a, b) {
                        return r;
                    }
                    if self.e_def_of(b).is_some() {
                        break;
                    }
                    continue;
                }
                x => x,
            };
            let (ha, hb) = (ia.map_or(-1, |i| i.height as i64), ib.map_or(-1, |i| i.height as i64));
            if !tried && ia.is_some() && ib.is_some() {
                let (x, y) = (nd(nd(a).head), nd(nd(b).head));
                if x.a == y.a {
                    let k = nargs(a);
                    if k == nargs(b) && self.e_levels_eq(x.b, y.b) {
                        if k == 0 {
                            return true;
                        }
                        if let Some(r) = self.e_probe(a, b, k, x.a) {
                            return r;
                        }
                        if self.en.over {
                            return false;
                        }
                    }
                }
            }
            tried = false;
            let mut moved = false;
            let (oa, ob) = (ia.map_or(0, |i| i.op), ib.map_or(0, |i| i.op));
            if oa | ob != 0 {
                let r = self.e_ops(a, b, oa, ob, ia.is_some() && ib.is_some() && np < WAIT);
                if self.en.over {
                    return false;
                }
                match r {
                    Ops::Said(r) => return r,
                    Ops::Stuck => break,
                    Ops::Now(x, y) => {
                        moved = x != a || y != b;
                        a = x;
                        b = y
                    }
                }
            }
            if !moved
                && ia.map_or(false, |i| i.op == O_SUB)
                && ib.map_or(false, |i| i.op == O_SUB)
                && nargs(a) == 2
                && nargs(b) == 2
            {
                // two differences that cannot be computed: (x - k) - l = x - (k + l)
                let ((x, k), (y, l)) = (self.e_sub_norm(a), self.e_sub_norm(b));
                if self.en.over {
                    return false;
                }
                if k > 0 && l > 0 {
                    if k == l && self.e_conv(x, y) {
                        return true;
                    }
                    if self.en.over {
                        return false;
                    }
                }
                if (k == 0) != (l == 0) {
                    let f = nd(nd(a).head).a;
                    let f = self.mk_const(f, 0);
                    let (u, v) = if k == 0 {
                        let kl = self.e_plus(0, l);
                        let g = self.mk_app(f, y);
                        (x, self.mk_app(g, kl))
                    } else {
                        let kl = self.e_plus(0, k);
                        let g = self.mk_app(f, x);
                        (self.mk_app(g, kl), y)
                    };
                    if u != a || v != b {
                        return self.e_conv(u, v);
                    }
                }
            }
            if !moved {
                let (x, y) = (a, b);
                if ha > hb {
                    a = self.e_step(a, if hb < 0 { u32::MAX } else { hb as u32 })
                } else if hb > ha {
                    b = self.e_step(b, if ha < 0 { u32::MAX } else { ha as u32 })
                } else {
                    a = self.e_step(a, u32::MAX);
                    if self.en.over {
                        return false;
                    }
                    b = self.e_step(b, u32::MAX)
                }
                if self.en.over {
                    return false;
                }
                if a == x && b == y {
                    break;
                }
            }
            if let Some(r) = self.e_same(a, b) {
                return r;
            }
            // a side that lands on a form the other side has left behind
            let (fa, fb) = (self.e_find(a), self.e_find(b));
            for i in 0..8 {
                let (p, q) = past[i];
                if p == 0 {
                    break;
                }
                if self.e_find(p) == fb || self.e_find(q) == fa {
                    return true;
                }
            }
            past[np & 7] = (a, b);
            np += 1;
        }
        if self.en.over {
            return false;
        }
        self.e_stuck(a, b)
    }
    #[inline(always)]
    fn e_number_budget(&self) -> u64 {
        // the audit meets every second number as if it took long, so that the rules for those are asked too
        if cfg!(tiny) || cfg!(audit) && self.en.steps & 1 == 1 {
            4
        } else {
            B_NUM
        }
    }
    /// The weak head forms of two closed numbers, unless one of them takes too many steps: such a number is noted and
    /// not tried again.
    fn e_values(&mut self, a: u32, b: u32) -> Option<(u32, u32)> {
        if self.e_failed(a, a) || self.e_failed(b, b) {
            return None;
        }
        let mut r = [0; 2];
        for (i, n) in [a, b].into_iter().enumerate() {
            let lim = self.e_open_probe(self.e_number_budget());
            r[i] = self.e_whnf(n);
            let dry = self.e_close_probe(lim);
            if self.en.over {
                return None;
            }
            if dry {
                self.e_set_failed(n, n);
                return None;
            }
        }
        Some((r[0], r[1]))
    }
    /// Native operations at the heads of a and b (0: none) are computed before anything is unfolded. But a value that
    /// takes long waits while the other side is a definition that can be unfolded (`wait`): both may show the same
    /// parts.
    #[inline(never)]
    fn e_ops(&mut self, mut a: u32, mut b: u32, oa: u8, ob: u8, wait: bool) -> Ops {
        if wait && (oa == 0 || ob == 0) {
            let n = if oa != 0 { a } else { b };
            if !self.e_failed(n, n) {
                let lim = self.e_open_probe(self.e_number_budget());
                let r = self.e_nat_node(oa | ob, n);
                let dry = self.e_close_probe(lim);
                if self.en.over {
                    return Ops::Stuck;
                }
                if !dry {
                    return match r {
                        None => Ops::Now(a, b),
                        Some(STUCK) => Ops::Stuck,
                        Some(r) => {
                            if oa != 0 {
                                Ops::Now(r, b)
                            } else {
                                Ops::Now(a, r)
                            }
                        }
                    };
                }
                self.e_set_failed(n, n)
            }
            let (x, y) = if oa != 0 { (a, self.e_step(b, u32::MAX)) } else { (self.e_step(a, u32::MAX), b) };
            if self.en.over || x != a || y != b {
                return Ops::Now(x, y);
            }
        } else if oa == O_ADD && ob == O_ADD && nargs(a) == 2 && nargs(b) == 2 && self.e_values(a, b).is_none() {
            if self.en.over {
                return Ops::Stuck;
            }
            if let Some(r) = self.e_same_base(a, b) {
                return Ops::Said(r);
            }
        }
        for (n, op) in [(&mut a, oa), (&mut b, ob)] {
            if op == 0 {
                continue;
            }
            if let Some(r) = self.e_nat_node(op, *n) {
                if r == STUCK {
                    return Ops::Stuck;
                }
                *n = r
            }
            if self.en.over {
                return Ops::Stuck;
            }
        }
        Ops::Now(a, b)
    }
    /// Two sums whose values take long: x + u against x + v is u against v, and x + k against x + l is k = l. None: the
    /// two are no such sums.
    #[cold]
    fn e_same_base(&mut self, a: u32, b: u32) -> Option<bool> {
        let (ra, rb) = (nd(a), nd(b));
        if self.e_find(nd(ra.a).b) == self.e_find(nd(rb.a).b) {
            return Some(self.e_conv(ra.b, rb.b));
        }
        let (x, k) = self.e_base(a)?;
        let (y, l) = self.e_base(b)?;
        if self.e_find(x) == self.e_find(y) {
            Some(k == l)
        } else {
            None
        }
    }
    /// n as x + k: what stands on the right of a sum is counted when its value comes quickly.
    fn e_base(&mut self, mut n: u32) -> Option<(u32, Nat)> {
        let mut k = Nat::from_u64(0);
        for _ in 0..64 {
            let r = nd(n);
            if r.nargs == 1 && self.e_is_const(r.a, self.en.k.succ_name) {
                k = k.add(&Nat::from_u64(1));
                n = r.b;
                continue;
            }
            let Some(i) = self.e_def_of(n) else { break };
            if i.op == O_ADD && r.nargs == 2 {
                let Some((v, _)) = self.e_values(r.b, r.b) else { break };
                let Some(v) = self.e_numeral(v) else { break };
                k = k.add(&v);
                n = nd(r.a).b;
                continue;
            }
            // `HAdd.hAdd` and what else is only a name of the operation
            if i.op != 0 || i.height != u32::MAX {
                break;
            }
            let m = self.e_step(n, u32::MAX);
            if m == n || self.en.over {
                break;
            }
            n = m;
        }
        if self.en.over {
            None
        } else {
            Some((n, k))
        }
    }
    /// The native operation at the head of n, when it has its arguments and nothing more.
    fn e_nat_node(&mut self, op: u8, n: u32) -> Option<u32> {
        let r = nd(n);
        let k = nargs(n);
        if op == O_SIZE {
            return if k == 1 { self.e_nat_op(op, r.b, 0) } else { None };
        }
        if k != 2 {
            return None;
        }
        self.e_nat_op(op, nd(r.a).b, r.b)
    }
    #[inline(always)]
    fn e_same(&mut self, a: u32, b: u32) -> Option<bool> {
        if self.e_find(a) == self.e_find(b) {
            return Some(true);
        }
        self.e_quick(a, b)
    }
    /// Neither side moves.
    fn e_stuck(&mut self, a: u32, b: u32) -> bool {
        let (ra, rb) = (nd(a), nd(b));
        let (ka, kb) = (nargs(a), nargs(b));
        let (ha, hb) = (ra.head, rb.head);
        if ka == kb {
            let (x, y) = (nd(ha), nd(hb));
            let mut mask = 0;
            let same = ha == hb
                || match (x.tag, y.tag) {
                    (CONST, CONST) => x.a == y.a && self.e_levels_eq(x.b, y.b),
                    (PROJ, PROJ) => x.a == y.a && x.b == y.b && self.e_conv(x.c, y.c),
                    _ => false,
                };
            if self.en.over {
                return false;
            }
            if same {
                if x.tag == CONST {
                    let i = self.tele(x.a);
                    if ka <= i.arity as usize {
                        mask = i.pmask
                    }
                }
                if ka == 0 || self.e_conv_args(a, b, ka, mask) {
                    return true;
                }
            }
        }
        if self.en.over {
            return false;
        }
        // function eta: the other side must be a function on the same type
        if ra.tag == LAM || rb.tag == LAM {
            let (l, o) = if ra.tag == LAM { (a, b) } else { (b, a) };
            if matches!(nd(o).tag, LAM | SORT | PI | NAT | STR | BYTES) {
                return false;
            }
            let r = nd(l);
            let Some(d) = self.e_dom_of(o) else { return false };
            if d != r.a && !self.e_conv(r.a, d) {
                return false;
            }
            let c = self.mk_cell(r.a, r.cell.max(nd(o).cell) as u32, 0);
            let x = self.e_inst1(r.b, c);
            let y = self.e_apply(o, c);
            return self.e_conv(x, y);
        }
        // literals against constructors
        for (x, y) in [(a, b), (b, a)] {
            if nd(x).tag == NAT {
                // against `succ y` or `y + k` a literal over 0 has lost its successors in `e_cancel`
                return self.e_is0(x) && self.e_is0(y);
            }
        }
        for (x, y) in [(a, b), (b, a)] {
            if (nd(x).tag == STR || nd(x).tag == BYTES) && is_ctor_app(y) {
                match self.lit_to_ctor(x) {
                    Ok(Some(c)) => return self.e_conv(c, y),
                    _ => {
                        self.e_dead("a literal without its type");
                        return false;
                    }
                }
            }
        }
        // structure eta
        for (x, y) in [(a, b), (b, a)] {
            if !is_ctor_app(x) {
                continue;
            }
            let i = inf(nd(nd(x).head).a);
            let s = inf(i.ind);
            if s.kind != K_IND || s.flags & I_ETA == 0 {
                continue;
            }
            let (t, u) = (self.e_type(x), self.e_type(y));
            if self.en.over {
                return false;
            }
            if !self.e_conv(t, u) {
                if self.en.over {
                    return false;
                }
                continue;
            }
            let k = nargs(x);
            // fields that are proofs are equal as soon as the types are (R7)
            let mask = self.tele(nd(nd(x).head).a).pmask;
            for j in 0..i.nf as usize {
                if mask.checked_shr(i.np as u32 + j as u32).unwrap_or(0) & 1 != 0 {
                    continue;
                }
                let u = e_arg(x, k, i.np as usize + j);
                let v = self.e_proj(i.ind, j as u32, y);
                if !self.e_conv(u, v) {
                    return false;
                }
            }
            return true;
        }
        if self.en.over {
            return false;
        }
        // partial applications of constructors and recursors: compare under one more argument
        for (x, y) in [(a, b), (b, a)] {
            let h = nd(nd(x).head);
            if h.tag != CONST {
                continue;
            }
            let i = inf(h.a);
            let k = nargs(x);
            let one = i.kind == K_CTOR && k < i.np as usize + i.nf as usize && inf(i.ind).flags & I_ETA != 0
                || i.kind == K_REC
                    && k == (i.np + i.nm + i.ni) as usize
                    && (i.flags & I_K != 0 || inf(i.ind).flags & I_ETA != 0);
            if !one {
                continue;
            }
            let Some(d) = self.e_dom_of(x) else {
                if self.en.over {
                    return false;
                }
                continue;
            };
            let Some(e) = self.e_dom_of(y) else {
                if self.en.over {
                    return false;
                }
                continue;
            };
            if d != e && !self.e_conv(d, e) {
                if self.en.over {
                    return false;
                }
                continue;
            }
            let c = self.mk_cell(d, ra.cell.max(rb.cell).max(nd(d).cell) as u32, 0);
            let (u, v) = (self.e_apply(a, c), self.e_apply(b, c));
            return self.e_conv(u, v);
        }
        // a type with one value
        let t = self.e_type(a);
        if self.en.over {
            return false;
        }
        if self.e_unit_like(t) {
            let u = self.e_type(b);
            return !self.en.over && self.e_conv(t, u);
        }
        false
    }
    /// The domain of a function's type; None: n is no function.
    fn e_dom_of(&mut self, n: u32) -> Option<u32> {
        let t = self.e_type(n);
        if self.en.over {
            return None;
        }
        let t = self.e_whnf(t);
        if self.en.over || nd(t).tag != PI {
            return None;
        }
        Some(nd(t).a)
    }
}
