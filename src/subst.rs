//! Substitution. All functions share work over the DAG and return the same id when nothing changes.
use crate::heap::{nd, Exprs, Node, Rec, APP, BVAR, CELL, LAM, LET, PI, PROJ, RANGE_MAX};
use crate::kernel::*;

pub const INST_MEMO: usize = 1 << 15;

#[inline]
fn slot(k: &InstKey) -> usize {
    const K: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut h = ((k.e as u64) << 32 | (k.off ^ k.vals[2]) as u64).wrapping_mul(K);
    h = (h ^ (h >> 32) ^ ((k.vals[0] as u64) << 32 | k.vals[1] as u64)).wrapping_mul(K);
    (h >> 40) as usize & (INST_MEMO - 1)
}

/// `loose(e) <= off`, from the record already in hand: `range` is exact unless it is full (`RANGE_MAX`), and then the
/// slow walk decides, as `Exprs::loose` does.
#[inline(always)]
fn loose_le(r: &Rec, e: ExprId, ex: &Exprs, off: u32) -> bool {
    if r.range == RANGE_MAX {
        ex.loose(e) <= off
    } else {
        (r.range as u32) <= off
    }
}

/// One walk of `inst_go`: the kernel, the arguments and the memo stay the same through the recursion, so they go as
/// one pointer and a recursive call carries three registers fewer.
struct Inst<'a> {
    k: &'a mut Kernel,
    vs: &'a [ExprId],
    memo: &'a mut Dmemo,
}
impl<'a> Inst<'a> {
    /// A child: kept without a call when `loose <= off`, else walked. The order of the children stays: a, then b.
    #[inline(always)]
    fn child(&mut self, c: ExprId, off: u32) -> ExprId {
        let r = nd(c);
        if loose_le(r, c, &self.k.ex, off) {
            c
        } else {
            self.body(c, off)
        }
    }
    fn body(&mut self, e: ExprId, off: u32) -> ExprId {
        self.k.look_visit(1);
        let r = nd(e);
        if r.tag == BVAR {
            let i = r.a - off;
            let k = self.vs.len() as u32;
            return if i < k {
                self.k.lift(self.vs[(k - 1 - i) as usize], 0, off)
            } else {
                self.k.mk_bvar(i - k + off)
            };
        }
        // The result depends on `e`, `off` and the values of the variables that occur in `e`. When these are few, it is
        // remembered from one call to the next: most of a body does not mention the arguments that change.
        if let Some(k) = self.k.inst_key(e, r, self.vs, off) {
            let s = slot(&k);
            // `slot` masks with `INST_MEMO - 1`, the length of the table: the mask is the bound.
            let (k2, r2) = unsafe { *self.k.inst_memo.get_unchecked(s) };
            if k2 == k {
                return r2;
            }
            let r2 = self.children(e, r, off);
            unsafe { *self.k.inst_memo.get_unchecked_mut(s) = (k, r2) };
            return r2;
        }
        let key = ((e as u64) << 32) | off as u64;
        let i = Dmemo::slot(key);
        if let Some(r2) = self.memo.get_at(i, key) {
            return r2;
        }
        let r2 = self.children(e, r, off);
        self.memo.put_at(i, key, r2);
        r2
    }
    /// Rebuild the children of `e` (APP, LAM, PI straight to the table; LET and PROJ in a cold function); `e` itself
    /// when no child changed.
    #[inline(always)]
    fn children(&mut self, e: ExprId, r: &Rec, off: u32) -> ExprId {
        crate::tables::deep();
        match r.tag {
            APP => {
                let (a, b) = (r.a, r.b);
                let x = self.child(a, off);
                let y = self.child(b, off);
                if x == a && y == b {
                    e
                } else {
                    self.k.ex.app(x, y)
                }
            }
            LAM | PI => {
                let (a, b) = (r.a, r.b);
                let x = self.child(a, off);
                let y = self.child(b, off + 1);
                if x == a && y == b {
                    e
                } else {
                    self.k.ex.binder(r.tag, x, y)
                }
            }
            LET | PROJ => self.cold(e, off),
            _ => e,
        }
    }
    /// LET and PROJ: the old way, out of the hot path.
    #[cold]
    #[inline(never)]
    fn cold(&mut self, e: ExprId, off: u32) -> ExprId {
        let r = nd(e);
        match r.tag {
            LET => {
                let (a, v, b) = (r.a, r.b, r.c);
                let x = self.child(a, off);
                let w = self.child(v, off);
                let y = self.child(b, off + 1);
                if x == a && w == v && y == b {
                    e
                } else {
                    self.k.mk_let(x, w, y)
                }
            }
            PROJ => {
                let a = r.c;
                let x = self.child(a, off);
                if x == a {
                    e
                } else {
                    self.k.mk_proj(r.a, r.b, x)
                }
            }
            _ => e,
        }
    }
}

/// One walk of `abs_go`: the same, for free variables.
struct Abs<'a> {
    k: &'a mut Kernel,
    fs: &'a [ExprId],
    memo: &'a mut Dmemo,
    /// The lowest serial of `fs`. `Rec::cell` is one above the highest serial of a CELL below a node (`heap::facts`,
    /// exact: a serial from `SERIALS` on ends the run), so a node whose `cell` is at most `min` holds none of `fs`. An
    /// element of `fs` that were no CELL could only lower `min`, and then more is walked, not less.
    min: u32,
}
impl<'a> Abs<'a> {
    /// A child: kept without a call when none of `fs` occurs in it and nothing loose from `off` on, else walked. The
    /// order of the children stays: a, then b.
    #[inline(always)]
    fn child(&mut self, c: ExprId, off: u32) -> ExprId {
        let r = nd(c);
        if r.cell as u32 <= self.min && loose_le(r, c, &self.k.ex, off) {
            c
        } else {
            self.body(c, off)
        }
    }
    fn body(&mut self, e: ExprId, off: u32) -> ExprId {
        self.k.look_visit(1);
        let r = nd(e);
        match r.tag {
            BVAR => return self.k.mk_bvar(r.a + self.fs.len() as u32), // i >= off here
            CELL => {
                // the last position of `e` in `fs`, counted from the end: `off + (fs.len() - 1 - p)`
                let fs = self.fs;
                let mut p = fs.len();
                let mut steps = 0u32;
                while p > 0 {
                    p -= 1;
                    if fs[p] == e {
                        return self.k.mk_bvar(off + steps);
                    }
                    steps += 1;
                }
                return e;
            }
            _ => {}
        }
        let key = ((e as u64) << 32) | off as u64;
        let i = Dmemo::slot(key);
        if let Some(r2) = self.memo.get_at(i, key) {
            return r2;
        }
        crate::tables::deep();
        let r2 = match r.tag {
            APP => {
                let (a, b) = (r.a, r.b);
                let x = self.child(a, off);
                let y = self.child(b, off);
                if x == a && y == b {
                    e
                } else {
                    self.k.ex.app(x, y)
                }
            }
            LAM | PI => {
                let (a, b) = (r.a, r.b);
                let x = self.child(a, off);
                let y = self.child(b, off + 1);
                if x == a && y == b {
                    e
                } else {
                    self.k.ex.binder(r.tag, x, y)
                }
            }
            LET | PROJ => self.cold(e, off),
            _ => e,
        };
        self.memo.put_at(i, key, r2);
        r2
    }
    /// LET and PROJ: the old way, out of the hot path.
    #[cold]
    #[inline(never)]
    fn cold(&mut self, e: ExprId, off: u32) -> ExprId {
        let r = nd(e);
        match r.tag {
            LET => {
                let (a, v, b) = (r.a, r.b, r.c);
                let x = self.child(a, off);
                let w = self.child(v, off);
                let y = self.child(b, off + 1);
                if x == a && w == v && y == b {
                    e
                } else {
                    self.k.mk_let(x, w, y)
                }
            }
            PROJ => {
                let a = r.c;
                let x = self.child(a, off);
                if x == a {
                    e
                } else {
                    self.k.mk_proj(r.a, r.b, x)
                }
            }
            _ => e,
        }
    }
}

impl Kernel {
    /// The loose variable 0 of `e` becomes `v`, the others move down by one. `v` may have loose variables itself only
    /// if `e` is the body of a binder that stays in the same place (then they are lifted correctly).
    pub fn instantiate(&mut self, e: ExprId, v: ExprId) -> ExprId {
        self.instantiate_rev(e, &[v])
    }

    /// The loose variable `i` becomes `vs[n-1-i]` (so `vs` are the arguments in the order of the binders, outermost
    /// first); variables from `n` on move down by `n`.
    pub fn instantiate_rev(&mut self, e: ExprId, vs: &[ExprId]) -> ExprId {
        if self.ex.loose(e) == 0 || vs.is_empty() {
            return e;
        }
        self.dm_inst.start();
        let mut memo = std::mem::take(&mut self.dm_inst);
        let r = self.inst_go(e, vs, 0, &mut memo);
        self.dm_inst = memo;
        r
    }

    /// `inst_go` on the record itself: no enum, no closure, no second look at the record. A child whose loose
    /// variables all lie below `off` is kept without a call; the memo's slot is worked out once for its get and put.
    fn inst_go(&mut self, e: ExprId, vs: &[ExprId], off: u32, memo: &mut Dmemo) -> ExprId {
        let r = nd(e);
        if loose_le(r, e, &self.ex, off) {
            return e;
        }
        Inst { k: self, vs, memo }.body(e, off)
    }

    /// The key of `inst_memo`, if all variables of `e` are known, get a value from `vs`, and are at most three.
    #[inline]
    fn inst_key(&self, e: ExprId, r: &Rec, vs: &[ExprId], off: u32) -> Option<InstKey> {
        if r.flags & crate::heap::F_WIDE != 0 {
            return None;
        }
        if off >= crate::heap::MASK_BITS {
            return None;
        }
        let mut set = r.mask >> off;
        if set.count_ones() > 3 {
            return None;
        }
        let mut k = InstKey { e, off, vals: [0; 3], era: self.ex.era };
        let mut n = 0;
        while set != 0 {
            let i = set.trailing_zeros() as usize;
            if i >= vs.len() {
                return None;
            }
            k.vals[n] = vs[vs.len() - 1 - i];
            n += 1;
            set &= set - 1;
        }
        Some(k)
    }

    /// Loose variables from `from` on move up by `by`.
    pub fn lift(&mut self, e: ExprId, from: u32, by: u32) -> ExprId {
        if by == 0 || self.ex.loose(e) <= from {
            return e;
        }
        self.dm_lift.start();
        let mut memo = std::mem::take(&mut self.dm_lift);
        let r = self.lift_go(e, from, by, &mut memo);
        self.dm_lift = memo;
        r
    }
    fn lift_go(&mut self, e: ExprId, from: u32, by: u32, memo: &mut Dmemo) -> ExprId {
        if self.ex.loose(e) <= from {
            return e;
        }
        self.look_visit(1);
        if let Node::BVar(i) = self.node(e) {
            return self.mk_bvar(i + by);
        }
        let key = ((e as u64) << 32) | from as u64;
        if let Some(r) = memo.get(key) {
            return r;
        }
        let r = self.map_children(e, |k, c, under| k.lift_go(c, from + under, by, memo));
        memo.put(key, r);
        r
    }

    /// Free variables become bound: with `fs = [x, y]` (outermost binder first) `y` becomes the loose variable 0 and
    /// `x` 1; loose variables that were there move up by `fs.len()`.
    pub fn abstract_fvars(&mut self, e: ExprId, fs: &[ExprId]) -> ExprId {
        if fs.is_empty() {
            return e;
        }
        self.abs_all(e, fs, fs.iter().fold(u32::MAX, |m, &x| m.min(nd(x).b)))
    }
    /// `abstract_fvars` with the lowest serial of `fs` in `min` (`Abs::min`), `fs` not empty. A term that stays is
    /// given back before a memo is begun.
    fn abs_all(&mut self, e: ExprId, fs: &[ExprId], min: u32) -> ExprId {
        let r = nd(e);
        if r.cell as u32 <= min && loose_le(r, e, &self.ex, 0) {
            return e;
        }
        self.dm_abs.start();
        let mut memo = std::mem::take(&mut self.dm_abs);
        let r = Abs { k: self, fs, memo: &mut memo, min }.body(e, 0);
        self.dm_abs = memo;
        r
    }

    /// `fun (x : tx) (y : ty) => b` from free variables `fs = [x, y]`; `pi` makes `∀` instead. The variables' own
    /// types are abstracted as well.
    pub fn bind(&mut self, fs: &[ExprId], b: ExprId, pi: bool) -> ExprId {
        // the lowest serial of `fs[..i + 1]` for the first 32 places, and of all of `fs` for those behind them: it is at
        // most the lowest of a part, so no less is walked (`Abs::min`), and it is looked for once, not at each binder
        let mut mins = [u32::MAX; 32];
        let mut m = u32::MAX;
        for (to, &x) in mins.iter_mut().zip(fs) {
            m = m.min(nd(x).b);
            *to = m
        }
        let m = fs.iter().skip(32).fold(m, |m, &x| m.min(nd(x).b));
        let mut r = if fs.is_empty() { self.abstract_fvars(b, fs) } else { self.abs_all(b, fs, m) };
        for i in (0..fs.len()).rev() {
            let Node::FVar(_, ty, _) = self.node(fs[i]) else { panic!("bind: not a free variable") };
            let ty = match i {
                0 => ty, // no variable stands before the first one
                1..=32 => self.abs_all(ty, &fs[..i], mins[i - 1]),
                _ => self.abs_all(ty, &fs[..i], m),
            };
            r = if pi { self.mk_pi(ty, r) } else { self.mk_lam(ty, r) };
        }
        r
    }

    /// Put levels for the level parameters of a constant. `subst_all`: one that is not among `params` is no answer.
    pub fn inst_levels(&mut self, e: ExprId, params: &[NameId], ls: LevelsId) -> ExprId {
        if !self.ex.has_param(e) {
            return e;
        }
        if params.is_empty() {
            crate::level::missing(0);
            return e;
        }
        let mut memo = IdMap::default();
        let r = self.lev_go(e, params, ls, &mut memo);
        if self.ex.look || self.en.write != i64::MAX {
            self.look_spent(8 * memo.len() as u32)
        }
        r
    }
    fn lev_go(&mut self, e: ExprId, ps: &[NameId], ls: LevelsId, memo: &mut IdMap<ExprId, ExprId>) -> ExprId {
        if !self.ex.has_param(e) {
            return e;
        }
        if let Some(&r) = memo.get(&e) {
            return r;
        }
        let r = match self.node(e) {
            Node::Sort(l) => {
                let l = self.lv.subst_all(l, ps, ls);
                self.mk_sort(l)
            }
            Node::Const(n, us) => {
                let us = self.lv.subst_list(us, ps, ls);
                self.mk_const(n, us)
            }
            _ => self.map_children(e, |k, c, _| k.lev_go(c, ps, ls, memo)),
        };
        memo.insert(e, r);
        r
    }

    /// Rebuild a node from its children after `f(self, child, 1 if under a binder of this node else 0)`. Leaves come
    /// back unchanged (a free variable's type is not a child).
    pub fn map_children(&mut self, e: ExprId, mut f: impl FnMut(&mut Kernel, ExprId, u32) -> ExprId) -> ExprId {
        // for all who call themselves through here
        crate::tables::deep();
        match self.node(e) {
            Node::App(a, b) => {
                let (x, y) = (f(self, a, 0), f(self, b, 0));
                if x == a && y == b {
                    e
                } else {
                    self.mk_app(x, y)
                }
            }
            Node::Lam(a, b) => {
                let (x, y) = (f(self, a, 0), f(self, b, 1));
                if x == a && y == b {
                    e
                } else {
                    self.mk_lam(x, y)
                }
            }
            Node::Pi(a, b) => {
                let (x, y) = (f(self, a, 0), f(self, b, 1));
                if x == a && y == b {
                    e
                } else {
                    self.mk_pi(x, y)
                }
            }
            Node::Let(a, v, b) => {
                let (x, w, y) = (f(self, a, 0), f(self, v, 0), f(self, b, 1));
                if x == a && w == v && y == b {
                    e
                } else {
                    self.mk_let(x, w, y)
                }
            }
            Node::Proj(s, i, a) => {
                let x = f(self, a, 0);
                if x == a {
                    e
                } else {
                    self.mk_proj(s, i, x)
                }
            }
            _ => e,
        }
    }

    /// Beta-reduce an application given as head and arguments, as long as the head is a lambda and arguments are left.
    /// The result is given the same way: the applications along its spine are not built.
    pub fn beta_spine(&mut self, mut f: ExprId, mut args: Vec<ExprId>) -> (ExprId, Vec<ExprId>) {
        loop {
            let (mut b, mut n) = (f, 0);
            while n < args.len() {
                let Node::Lam(_, body) = self.node(b) else { break };
                b = body;
                n += 1;
            }
            if n == 0 {
                return (f, args);
            }
            let (h, mut out) = self.spine(b);
            out.reserve_exact(args.len() - n);
            self.dm_inst.start();
            let mut memo = std::mem::take(&mut self.dm_inst);
            for x in out.iter_mut() {
                *x = self.inst_go(*x, &args[..n], 0, &mut memo);
            }
            let h = self.inst_go(h, &args[..n], 0, &mut memo);
            self.dm_inst = memo;
            out.extend_from_slice(&args[n..]);
            // the head may have been a variable: what was put in brings its own spine
            let (h, more) = self.spine(h);
            f = h;
            args = if more.is_empty() { out } else { [more, out].concat() };
        }
    }

    /// `(fun x y => b) a1 a2 a3` to `b[a1, a2] a3`, as long as the head is a lambda and arguments are left.
    pub fn beta(&mut self, mut f: ExprId, mut args: &[ExprId]) -> ExprId {
        loop {
            let (mut b, mut n) = (f, 0);
            while n < args.len() {
                let Node::Lam(_, body) = self.node(b) else { break };
                b = body;
                n += 1;
            }
            let r = self.instantiate_rev(b, &args[..n]);
            args = &args[n..];
            if n > 0 && !args.is_empty() && matches!(self.node(r), Node::Lam(..)) {
                f = r
            } else {
                return self.mk_apps(r, args);
            }
        }
    }
}
