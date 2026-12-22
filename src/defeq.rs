//! Definitional equality.
use crate::env::{Hint, Kind, QuotKind};
use crate::heap::{Node, NONE};
use crate::kernel::*;
use crate::nat::Nat;
use crate::prelude::Op;
use std::cell::{Cell, RefCell};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Out {
    Yes,
    No,
    Exceeded,
}

#[derive(Clone, Copy)]
struct Budget {
    active: bool,
    limit: u64,
    spent: u64,
    learned: u64,
    depth: u32,
}

thread_local! {
    static BUDGET: Cell<Budget> = Cell::new(Budget {
        active: false,
        limit: 0,
        spent: 0,
        learned: 0,
        depth: 0,
    });
    /// Pairs currently being eta-expanded by rule 12 (partial application), to stop rule 9's head
    /// comparison from re-entering the same expansion for ever.
    static ACTIVE_ETA: RefCell<Vec<(ExprId, ExprId)>> = RefCell::new(Vec::new());
}

const INITIAL_BUDGET: u64 = 512;

#[derive(Clone, Copy)]
struct Block {
    name: NameId,
    levels: LevelsId,
    hint: Hint,
}

enum Wrap {
    App(ExprId),
    Proj(NameId, u32),
}

enum Step {
    A,
    B,
    Both,
}

fn op_arity(op: Op) -> usize {
    match op {
        Op::Succ | Op::BytesSize => 1,
        _ => 2,
    }
}

fn hint_rank(h: Hint) -> (u8, u32) {
    match h {
        Hint::Opaque => (0, 0),
        Hint::Regular(n) => (1, n),
        Hint::Abbrev => (2, 0),
    }
}

fn pair_key(a: ExprId, b: ExprId) -> (ExprId, ExprId) {
    if a <= b {
        (a, b)
    } else {
        (b, a)
    }
}

impl Kernel {
    pub fn clear_defeq_memos() {
        ACTIVE_ETA.with(|v| v.borrow_mut().clear());
    }

    fn budget_tick() -> bool {
        BUDGET.with(|c| {
            let mut s = c.get();
            if !s.active {
                return false;
            }
            s.spent += 1;
            let over = s.spent > s.limit;
            c.set(s);
            over
        })
    }
    fn begin_arg_cmp() -> (bool, u64, u64) {
        BUDGET.with(|c| {
            let mut s = c.get();
            let saved = (s.active, s.limit, s.spent);
            // Nested argument comparisons share one budget: nesting counts as work.
            if !s.active {
                s.spent = 0;
            }
            s.active = true;
            s.limit = s.learned;
            c.set(s);
            saved
        })
    }
    fn end_arg_cmp(saved: (bool, u64, u64)) {
        BUDGET.with(|c| {
            let mut s = c.get();
            s.active = saved.0;
            s.limit = saved.1;
            s.spent = saved.2;
            c.set(s);
        });
    }
    fn raise_budget() {
        BUDGET.with(|c| {
            let mut s = c.get();
            s.learned = s.learned.saturating_add(INITIAL_BUDGET);
            s.limit = s.learned;
            c.set(s);
        });
    }

    /// Both sides are well typed (and have the same type, except where the caller compares types or two proofs).
    pub fn def_eq(&mut self, a: ExprId, b: ExprId) -> R<bool> {
        // only for tests of the engine: it answers for the plain modules too
        #[cfg(engine_all)]
        if !self.en.judge {
            return self.conv(crate::clo::Cl { n: a, e: 0, k: 0 }, crate::clo::Cl { n: b, e: 0, k: 0 });
        }
        // A question of its own, also when reduction asks it in the middle of a comparison that has a budget: without
        // one. "Exceeded" would come back as "different", and the reduction would remember a term as stuck because time
        // ran out.
        let outer = BUDGET.with(|c| {
            let mut s = c.get();
            let outer = (s.active, s.limit, s.spent);
            s.active = false;
            s.limit = 0;
            s.spent = 0;
            if s.depth == 0 {
                s.learned = INITIAL_BUDGET
            }
            s.depth += 1;
            c.set(s);
            outer
        });
        let r = self.def_eq_core(a, b);
        BUDGET.with(|c| {
            let mut s = c.get();
            s.depth -= 1;
            (s.active, s.limit, s.spent) = outer;
            c.set(s);
        });
        match r? {
            Out::Yes => Ok(true),
            Out::No | Out::Exceeded => Ok(false),
        }
    }

    fn eq_find(&mut self, x: ExprId) -> ExprId {
        let mut r = x;
        loop {
            match self.c.eq_parent.get(&r).copied() {
                Some(p) if p != r => r = p,
                _ => break,
            }
        }
        let mut cur = x;
        while cur != r {
            match self.c.eq_parent.get(&cur).copied() {
                Some(p) if p != cur => {
                    self.c.eq_parent.insert(cur, r);
                    cur = p;
                }
                _ => break,
            }
        }
        r
    }
    fn eq_union(&mut self, a: ExprId, b: ExprId) {
        let ra = self.eq_find(a);
        let rb = self.eq_find(b);
        if ra != rb {
            if ra < rb {
                self.c.eq_parent.insert(rb, ra);
            } else {
                self.c.eq_parent.insert(ra, rb);
            }
        }
    }
    fn yes(&mut self, a: ExprId, b: ExprId) -> Out {
        self.eq_union(a, b);
        Out::Yes
    }

    fn is_bool_true(&self, e: ExprId) -> bool {
        match self.node(e) {
            Node::Const(n, ls) => n == self.pre.bool_true && ls == 0,
            _ => false,
        }
    }

    fn pred(&mut self, e: ExprId) -> Option<ExprId> {
        match self.node(e) {
            Node::NatLit(i) => {
                if self.ex.natval(i).is_zero() {
                    None
                } else {
                    let m = self.ex.natval(i).sub(&Nat::from_u64(1));
                    Some(self.mk_nat(m))
                }
            }
            Node::App(f, x) => {
                if let Node::Const(n, ls) = self.node(f) {
                    if n == self.pre.nat_succ && ls == 0 && self.env.ctor(n).is_some() {
                        return Some(x);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn blocking_def(&self, e: ExprId) -> Option<Block> {
        let mut cur = e;
        loop {
            match self.node(cur) {
                Node::App(f, _) => cur = f,
                Node::Proj(_, _, s) => cur = s,
                Node::Const(n, ls) => {
                    return match &self.env.get(n)?.kind {
                        Kind::Def { hint, .. } => Some(Block { name: n, levels: ls, hint: *hint }),
                        _ => None,
                    };
                }
                _ => return None,
            }
        }
    }

    fn wrappers(&self, e: ExprId) -> Option<Vec<Wrap>> {
        let mut out = Vec::new();
        let mut cur = e;
        loop {
            match self.node(cur) {
                Node::App(f, a) => {
                    out.push(Wrap::App(a));
                    cur = f;
                }
                Node::Proj(s, i, x) => {
                    out.push(Wrap::Proj(s, i));
                    cur = x;
                }
                Node::Const(..) => {
                    out.reverse();
                    return Some(out);
                }
                _ => return None,
            }
        }
    }

    fn compare_wrappers(&mut self, a: ExprId, b: ExprId) -> R<Out> {
        let Some(wa) = self.wrappers(a) else {
            return Ok(Out::No);
        };
        let Some(wb) = self.wrappers(b) else {
            return Ok(Out::No);
        };
        if wa.len() != wb.len() {
            return Ok(Out::No);
        }
        for (x, y) in wa.iter().zip(wb.iter()) {
            match (x, y) {
                (Wrap::Proj(s1, i1), Wrap::Proj(s2, i2)) => {
                    if s1 != s2 || i1 != i2 {
                        return Ok(Out::No);
                    }
                }
                (Wrap::App(e1), Wrap::App(e2)) => match self.def_eq_core(*e1, *e2)? {
                    Out::Yes => {}
                    Out::No => return Ok(Out::No),
                    Out::Exceeded => return Ok(Out::Exceeded),
                },
                _ => return Ok(Out::No),
            }
        }
        Ok(Out::Yes)
    }

    fn unfold_blocking(&mut self, e: ExprId) -> R<ExprId> {
        let h = self.head(e);
        match self.node(h) {
            Node::Const(..) => match self.unfold(e)? {
                Some(v) => Ok(v),
                None => Ok(e),
            },
            Node::Proj(..) => self.step_proj_chain(e),
            _ => Ok(e),
        }
    }

    fn step_proj_chain(&mut self, e: ExprId) -> R<ExprId> {
        self.guard()?;
        match self.node(e) {
            Node::App(f, a) => {
                let f2 = self.step_proj_chain(f)?;
                Ok(self.mk_app(f2, a))
            }
            Node::Proj(s, i, x) => {
                let x2 = self.step_proj_chain(x)?;
                Ok(self.mk_proj(s, i, x2))
            }
            Node::Const(..) => match self.unfold(e)? {
                Some(v) => Ok(v),
                None => Ok(e),
            },
            _ => Ok(e),
        }
    }

    fn defeq_is_nat_value(&self, e: ExprId) -> bool {
        match self.node(e) {
            Node::NatLit(_) => true,
            Node::Const(n, ls) => n == self.pre.nat_zero && ls == 0,
            _ => false,
        }
    }

    fn defeq_native_stuck(&mut self, e: ExprId) -> R<bool> {
        let h = self.head(e);
        let Node::Const(n, _) = self.node(h) else {
            return Ok(false);
        };
        let Some(&op) = self.pre.ops.get(&n) else {
            return Ok(false);
        };
        if matches!(op, Op::BytesSize | Op::BytesGet) {
            return Ok(false);
        }
        let (_, args) = self.spine(e);
        if args.len() != op_arity(op) {
            return Ok(false);
        }
        for &x in &args {
            let x = self.whnf(x)?;
            if !self.defeq_is_nat_value(x) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// whnf_core, skipping the cases where it is certain to return the term unchanged (avoids spine + rebuild
    /// for constructor- and definition-headed applications, which is most of the work in long chains).
    pub fn whnf_core_fast(&mut self, e: ExprId, cheap: bool) -> R<ExprId> {
        match self.node(e) {
            Node::Sort(_)
            | Node::Pi(..)
            | Node::Lam(..)
            | Node::NatLit(_)
            | Node::StrLit(_)
            | Node::BytesLit(_)
            | Node::Const(..)
            | Node::BVar(_) => Ok(e),
            Node::App(..) => {
                let h = self.head(e);
                match self.node(h) {
                    Node::Const(n, _) => {
                        let is_rc = matches!(
                            self.env.get(n).map(|d| &d.kind),
                            Some(Kind::Rec(_)) | Some(Kind::Quot(QuotKind::Lift)) | Some(Kind::Quot(QuotKind::Ind))
                        );
                        if is_rc {
                            self.whnf_core(e, cheap)
                        } else {
                            Ok(e)
                        }
                    }
                    Node::FVar(_, _, val) if val != NONE => self.whnf_core(e, cheap),
                    Node::FVar(..) => Ok(e),
                    _ => self.whnf_core(e, cheap),
                }
            }
            _ => self.whnf_core(e, cheap),
        }
    }

    fn step_side(&mut self, e: ExprId) -> R<(ExprId, bool)> {
        if let Some(&r) = self.c.step.get(&e) {
            return Ok((r, r != e));
        }
        let r = self.step_side_go(e)?;
        self.c.step.insert(e, r.0);
        Ok(r)
    }

    fn step_side_go(&mut self, e: ExprId) -> R<(ExprId, bool)> {
        let h = self.head(e);
        let is_op = match self.node(h) {
            Node::Const(n, _) => self.pre.ops.contains_key(&n),
            _ => false,
        };
        if is_op {
            // On an open term, try the native operation only when every argument is a numeral, a
            // let-bound variable or a free variable (cheap to bring to whnf); otherwise unfolding has
            // the first chance.
            let cheap = !self.ex.open_fvar(e);
            if cheap {
                if let Some(r) = self.reduce_native(e)? {
                    let w = self.whnf_core_fast(r, true)?;
                    return Ok((w, true));
                }
                if self.defeq_native_stuck(e)? {
                    return Ok((e, false));
                }
            }
        } else if !self.ex.has_fvar(e) {
            // A closed term whose head is not a native operation: compute its weak head normal form.
            let w = self.whnf(e)?;
            if w != e {
                return Ok((w, true));
            }
        }
        let u = self.unfold_blocking(e)?;
        let w = self.whnf_core_fast(u, true)?;
        Ok((w, true))
    }

    fn rule2(&mut self, a: ExprId, b: ExprId) -> R<Option<Out>> {
        match (self.node(a), self.node(b)) {
            (Node::Sort(la), Node::Sort(lb)) => Ok(Some(if self.lv.eq(la, lb) { Out::Yes } else { Out::No })),
            (Node::Lam(da, ba), Node::Lam(db, bb)) => Ok(Some(self.cmp_binder(da, ba, db, bb)?)),
            (Node::Pi(da, ba), Node::Pi(db, bb)) => Ok(Some(self.cmp_binder(da, ba, db, bb)?)),
            // by value: a node of the engine and one of the file can hold the same literal
            (Node::NatLit(_), Node::NatLit(_)) => {
                Ok(Some(if a == b || self.ex.natval(a) == self.ex.natval(b) { Out::Yes } else { Out::No }))
            }
            (Node::StrLit(x), Node::StrLit(y)) => {
                Ok(Some(if x == y || self.ex.strs[x as usize] == self.ex.strs[y as usize] {
                    Out::Yes
                } else {
                    Out::No
                }))
            }
            (Node::BytesLit(x), Node::BytesLit(y)) => {
                Ok(Some(if x == y || self.ex.bytes[x as usize] == self.ex.bytes[y as usize] {
                    Out::Yes
                } else {
                    Out::No
                }))
            }
            _ => Ok(None),
        }
    }

    fn cmp_binder(&mut self, da: ExprId, ba: ExprId, db: ExprId, bb: ExprId) -> R<Out> {
        match self.def_eq_core(da, db)? {
            Out::Yes => {}
            r => return Ok(r),
        }
        let x = self.open(da);
        let ba2 = self.instantiate(ba, x);
        let bb2 = self.instantiate(bb, x);
        let r = self.def_eq_core(ba2, bb2);
        self.close(1);
        r
    }

    fn full_ctor_app(&self, e: ExprId) -> Option<(NameId, u32, u32, Vec<ExprId>)> {
        let (h, args) = self.spine(e);
        let Node::Const(cn, _) = self.node(h) else {
            return None;
        };
        let c = self.env.ctor(cn)?;
        let ind = self.env.induct(c.induct)?;
        if !ind.flags.has_eta {
            return None;
        }
        if args.len() != (c.num_params + c.num_fields) as usize {
            return None;
        }
        Some((c.induct, c.num_params, c.num_fields, args))
    }

    fn induct_has_eta(&mut self, ty: ExprId) -> R<bool> {
        let t = self.whnf(ty)?;
        let (h, args) = self.spine(t);
        let Node::Const(n, _) = self.node(h) else {
            return Ok(false);
        };
        let Some(ind) = self.env.induct(n) else {
            return Ok(false);
        };
        Ok(ind.flags.has_eta && args.len() == ind.num_params as usize)
    }

    fn partial_side(&mut self, e: ExprId) -> R<Option<ExprId>> {
        let (h, args) = self.spine(e);
        let Node::Const(n, _) = self.node(h) else {
            return Ok(None);
        };
        let mut is_ctor = false;
        if let Some(c) = self.env.ctor(n) {
            if let Some(ind) = self.env.induct(c.induct) {
                if ind.flags.has_eta && (args.len() as u32) < c.num_params + c.num_fields {
                    is_ctor = true;
                }
            }
        }
        let mut is_rec = false;
        let mut rec_k = false;
        if let Some(rec) = self.env.rec(n) {
            if args.len() == rec.major_idx() {
                is_rec = true;
                rec_k = rec.k;
            }
        }
        if !is_ctor && !is_rec {
            return Ok(None);
        }
        let ty = self.infer(e, false)?;
        let ty = self.whnf(ty)?;
        let Node::Pi(dom, _) = self.node(ty) else {
            return Ok(None);
        };
        if is_rec && !is_ctor && !rec_k {
            if !self.induct_has_eta(dom)? {
                return Ok(None);
            }
        }
        Ok(Some(dom))
    }

    /// Any two terms of type `ty` are equal: see KERNEL.md, "Unit-like types".
    pub fn unit_like(&mut self, ty: ExprId) -> R<bool> {
        self.guard()?;
        if let Some(&r) = self.c.unit_like.get(&ty) {
            return Ok(r);
        }
        let t = self.whnf(ty)?;
        if t != ty {
            if let Some(&r) = self.c.unit_like.get(&t) {
                self.c.unit_like.insert(ty, r);
                return Ok(r);
            }
        }
        let r = self.unit_like_whnf(t)?;
        self.c.unit_like.insert(ty, r);
        if t != ty {
            self.c.unit_like.insert(t, r);
        }
        Ok(r)
    }

    fn unit_like_whnf(&mut self, t: ExprId) -> R<bool> {
        match self.node(t) {
            Node::Pi(dom, cod) => {
                let x = self.open(dom);
                let c = self.instantiate(cod, x);
                let r = self.unit_like(c);
                self.close(1);
                r
            }
            Node::Const(..) | Node::App(..) => {
                let (h, args) = self.spine(t);
                let Node::Const(s, _) = self.node(h) else {
                    return Ok(false);
                };
                let (has_eta, num_params, ctor) = match self.env.induct(s) {
                    Some(ind) => (ind.flags.has_eta, ind.num_params, ind.ctors.first().copied()),
                    None => return Ok(false),
                };
                if !has_eta || args.len() != num_params as usize {
                    return Ok(false);
                }
                let Some(cname) = ctor else {
                    return Ok(false);
                };
                let (num_fields, cty) = match (self.env.ctor(cname), self.env.get(cname)) {
                    (Some(c), Some(d)) => (c.num_fields, d.ty),
                    _ => return Ok(false),
                };
                let mut t = cty;
                for &p in &args {
                    match self.node(t) {
                        Node::Pi(_, body) => {
                            t = self.instantiate(body, p);
                        }
                        _ => return Ok(false),
                    }
                }
                let mut opened = 0u32;
                let mut res: R<bool> = Ok(true);
                for _ in 0..num_fields {
                    let Node::Pi(field_ty, rest) = self.node(t) else {
                        res = Ok(false);
                        break;
                    };
                    let ok = match self.is_prop(field_ty) {
                        Ok(true) => Ok(true),
                        Ok(false) => self.unit_like(field_ty),
                        Err(e) => Err(e),
                    };
                    match ok {
                        Ok(true) => {}
                        Ok(false) => {
                            res = Ok(false);
                            break;
                        }
                        Err(e) => {
                            res = Err(e);
                            break;
                        }
                    }
                    let x = self.open(field_ty);
                    opened += 1;
                    t = self.instantiate(rest, x);
                }
                self.close(opened);
                res
            }
            _ => Ok(false),
        }
    }

    fn def_eq_core(&mut self, a0: ExprId, b0: ExprId) -> R<Out> {
        let mut a = a0;
        let mut b = b0;
        'restart: loop {
            self.guard()?;
            if Self::budget_tick() {
                return Ok(Out::Exceeded);
            }
            // 1
            if a == b || self.eq_find(a) == self.eq_find(b) {
                return Ok(Out::Yes);
            }
            // 2
            if let Some(r) = self.rule2(a, b)? {
                return Ok(if r == Out::Yes { self.yes(a, b) } else { r });
            }
            // 3
            if self.is_bool_true(b) && !self.ex.has_fvar(a) {
                let wa = self.whnf(a)?;
                if wa == b {
                    return Ok(self.yes(a, b));
                }
            }
            // 4
            let ta = self.infer(a, false)?;
            if self.is_prop(ta)? {
                let tb = self.infer(b, false)?;
                let r = self.def_eq_core(ta, tb)?;
                return Ok(if r == Out::Yes { self.yes(a, b) } else { r });
            }
            // 5
            let a2 = self.whnf_core_fast(a, true)?;
            let b2 = self.whnf_core_fast(b, true)?;
            if a2 != a || b2 != b {
                a = a2;
                b = b2;
                if a == b || self.eq_find(a) == self.eq_find(b) {
                    return Ok(self.yes(a, b));
                }
                if let Some(r) = self.rule2(a, b)? {
                    return Ok(if r == Out::Yes { self.yes(a, b) } else { r });
                }
            }
            // 6
            loop {
                self.guard()?;
                if Self::budget_tick() {
                    return Ok(Out::Exceeded);
                }
                // 6a
                if let (Some(pa), Some(pb)) = (self.pred(a), self.pred(b)) {
                    let r = self.def_eq_core(pa, pb)?;
                    return Ok(if r == Out::Yes { self.yes(a, b) } else { r });
                }
                let ba = self.blocking_def(a);
                let bb = self.blocking_def(b);
                if ba.is_none() && bb.is_none() {
                    // Neither side has a definition to unfold. If both are applications of the same constant
                    // (a recursor, a constructor, a theorem...), compare the arguments first: a recursor whose
                    // major is a constructor would otherwise be unfolded by rule 8 before its arguments are seen.
                    if let (Node::Const(na, la), Node::Const(nb, lb)) =
                        (self.node(self.head(a)), self.node(self.head(b)))
                    {
                        let is_rec = |n: NameId| {
                            matches!(
                                self.env.get(n).map(|d| &d.kind),
                                Some(Kind::Rec(_)) | Some(Kind::Quot(QuotKind::Lift)) | Some(Kind::Quot(QuotKind::Ind))
                            )
                        };
                        if na == nb && is_rec(na) && (la == lb || self.lv.eq_lists(la, lb)) {
                            let key = pair_key(a, b);
                            if !self.c.neq.contains(&key) {
                                let saved = Self::begin_arg_cmp();
                                let r = self.compare_wrappers(a, b);
                                Self::end_arg_cmp(saved);
                                match r? {
                                    Out::Yes => return Ok(self.yes(a, b)),
                                    Out::No => {
                                        self.c.neq.insert(key);
                                    }
                                    Out::Exceeded => {
                                        Self::raise_budget();
                                        self.c.neq.insert(key);
                                    }
                                }
                            }
                        }
                    }
                    break;
                }
                let step = match (ba, bb) {
                    (Some(_), None) => Step::A,
                    (None, Some(_)) => Step::B,
                    (Some(x), Some(y)) => {
                        if x.name == y.name && (x.levels == y.levels || self.lv.eq_lists(x.levels, y.levels)) {
                            let key = pair_key(a, b);
                            if !self.c.neq.contains(&key) {
                                let saved = Self::begin_arg_cmp();
                                let r = self.compare_wrappers(a, b);
                                Self::end_arg_cmp(saved);
                                match r? {
                                    Out::Yes => return Ok(self.yes(a, b)),
                                    Out::No => {
                                        self.c.neq.insert(key);
                                        Step::Both
                                    }
                                    Out::Exceeded => {
                                        Self::raise_budget();
                                        self.c.neq.insert(key);
                                        Step::Both
                                    }
                                }
                            } else {
                                Step::Both
                            }
                        } else {
                            let ha = hint_rank(x.hint);
                            let hb = hint_rank(y.hint);
                            if ha > hb {
                                Step::A
                            } else if hb > ha {
                                Step::B
                            } else {
                                Step::Both
                            }
                        }
                    }
                    (None, None) => unreachable!(),
                };
                let did_step;
                match step {
                    Step::A => {
                        let (na, s) = self.step_side(a)?;
                        a = na;
                        did_step = s;
                    }
                    Step::B => {
                        let (nb, s) = self.step_side(b)?;
                        b = nb;
                        did_step = s;
                    }
                    Step::Both => {
                        let (na, sa) = self.step_side(a)?;
                        let (nb, sb) = self.step_side(b)?;
                        a = na;
                        b = nb;
                        did_step = sa || sb;
                    }
                }
                if !did_step {
                    break;
                }
                // 6f
                if a == b || self.eq_find(a) == self.eq_find(b) {
                    return Ok(self.yes(a, b));
                }
                if let Some(r) = self.rule2(a, b)? {
                    return Ok(if r == Out::Yes { self.yes(a, b) } else { r });
                }
            }
            // 7
            match (self.node(a), self.node(b)) {
                (Node::Const(na, la), Node::Const(nb, lb)) => {
                    if na == nb && (la == lb || self.lv.eq_lists(la, lb)) {
                        return Ok(self.yes(a, b));
                    }
                }
                // the engine numbers variables by type and count: one number under two types is two variables
                (Node::FVar(ia, ta, _), Node::FVar(ib, tb, _)) => {
                    if ia == ib && ta == tb {
                        return Ok(self.yes(a, b));
                    }
                }
                (Node::Proj(sa, ia, xa), Node::Proj(sb, ib, xb)) => {
                    if sa == sb && ia == ib {
                        match self.def_eq_core(xa, xb)? {
                            Out::Yes => return Ok(self.yes(a, b)),
                            Out::No => {}
                            Out::Exceeded => return Ok(Out::Exceeded),
                        }
                    }
                }
                _ => {}
            }
            // 8
            let a8 = self.whnf_core_fast(a, false)?;
            let b8 = self.whnf_core_fast(b, false)?;
            if a8 != a || b8 != b {
                a = a8;
                b = b8;
                continue 'restart;
            }
            // 9
            if let (Node::App(fa, xa), Node::App(fb, xb)) = (self.node(a), self.node(b)) {
                if !matches!(self.node(fa), Node::App(..)) && !matches!(self.node(fb), Node::App(..)) {
                    let hkey = pair_key(fa, fb);
                    let active = ACTIVE_ETA.with(|v| v.borrow().contains(&hkey));
                    if !active {
                        match self.def_eq_core(fa, fb)? {
                            Out::Yes => match self.def_eq_core(xa, xb)? {
                                Out::Yes => return Ok(self.yes(a, b)),
                                Out::No => {}
                                Out::Exceeded => return Ok(Out::Exceeded),
                            },
                            Out::No => {}
                            Out::Exceeded => return Ok(Out::Exceeded),
                        }
                    }
                } else {
                    let (ha, aa) = self.spine(a);
                    let (hb, ab) = self.spine(b);
                    if aa.len() == ab.len() {
                        let hkey = pair_key(ha, hb);
                        let active = ACTIVE_ETA.with(|v| v.borrow().contains(&hkey));
                        if !active {
                            match self.def_eq_core(ha, hb)? {
                                Out::Yes => {
                                    let mut ok = true;
                                    for (x, y) in aa.iter().zip(ab.iter()) {
                                        match self.def_eq_core(*x, *y)? {
                                            Out::Yes => {}
                                            Out::No => {
                                                ok = false;
                                                break;
                                            }
                                            Out::Exceeded => return Ok(Out::Exceeded),
                                        }
                                    }
                                    if ok {
                                        return Ok(self.yes(a, b));
                                    }
                                }
                                Out::No => {}
                                Out::Exceeded => return Ok(Out::Exceeded),
                            }
                        }
                    }
                }
            }
            // 10
            let a_lam = matches!(self.node(a), Node::Lam(..));
            let b_lam = matches!(self.node(b), Node::Lam(..));
            if a_lam != b_lam {
                let (lam_side, other) = if a_lam { (a, b) } else { (b, a) };
                let ty = self.infer(other, false)?;
                let ty = self.whnf(ty)?;
                if let Node::Pi(dom, _) = self.node(ty) {
                    let x = self.open(dom);
                    let ox = self.mk_app(other, x);
                    let body = self.abstract_fvars(ox, &[x]);
                    self.close(1);
                    let eta = self.mk_lam(dom, body);
                    match self.def_eq_core(lam_side, eta)? {
                        Out::Yes => return Ok(self.yes(a, b)),
                        Out::No => {}
                        Out::Exceeded => return Ok(Out::Exceeded),
                    }
                }
            }
            // 11
            if let Some((s, np, nf, args)) = self.full_ctor_app(a) {
                let ta = self.infer(a, false)?;
                let tb = self.infer(b, false)?;
                match self.def_eq_core(ta, tb)? {
                    Out::Yes => {
                        let mut ok = true;
                        for i in 0..nf {
                            let field = args[(np + i) as usize];
                            let proj = self.mk_proj(s, i, b);
                            match self.def_eq_core(field, proj)? {
                                Out::Yes => {}
                                Out::No => {
                                    ok = false;
                                    break;
                                }
                                Out::Exceeded => return Ok(Out::Exceeded),
                            }
                        }
                        if ok {
                            return Ok(self.yes(a, b));
                        }
                    }
                    Out::No => {}
                    Out::Exceeded => return Ok(Out::Exceeded),
                }
            } else if let Some((s, np, nf, args)) = self.full_ctor_app(b) {
                let ta = self.infer(a, false)?;
                let tb = self.infer(b, false)?;
                match self.def_eq_core(ta, tb)? {
                    Out::Yes => {
                        let mut ok = true;
                        for i in 0..nf {
                            let field = args[(np + i) as usize];
                            let proj = self.mk_proj(s, i, a);
                            match self.def_eq_core(field, proj)? {
                                Out::Yes => {}
                                Out::No => {
                                    ok = false;
                                    break;
                                }
                                Out::Exceeded => return Ok(Out::Exceeded),
                            }
                        }
                        if ok {
                            return Ok(self.yes(a, b));
                        }
                    }
                    Out::No => {}
                    Out::Exceeded => return Ok(Out::Exceeded),
                }
            }
            // 12
            let ps = match self.partial_side(a)? {
                Some(d) => Some((d, b)),
                None => match self.partial_side(b)? {
                    Some(d) => Some((d, a)),
                    None => None,
                },
            };
            if let Some((dom, other)) = ps {
                let oty = self.infer(other, false)?;
                let oty = self.whnf(oty)?;
                let same_dom = match self.node(oty) {
                    Node::Pi(odom, _) => {
                        if dom == odom {
                            Out::Yes
                        } else {
                            self.def_eq_core(dom, odom)?
                        }
                    }
                    _ => Out::No,
                };
                if same_dom == Out::Exceeded {
                    return Ok(Out::Exceeded);
                }
                if same_dom == Out::Yes {
                    let x = self.open(dom);
                    let ax = self.mk_app(a, x);
                    let bx = self.mk_app(b, x);
                    let key = pair_key(a, b);
                    ACTIVE_ETA.with(|v| v.borrow_mut().push(key));
                    let r = self.def_eq_core(ax, bx);
                    ACTIVE_ETA.with(|v| v.borrow_mut().pop());
                    self.close(1);
                    match r? {
                        Out::Yes => return Ok(self.yes(a, b)),
                        Out::No => {}
                        Out::Exceeded => return Ok(Out::Exceeded),
                    }
                }
            }
            // 13
            let a_lit = matches!(self.node(a), Node::NatLit(_) | Node::StrLit(_) | Node::BytesLit(_));
            let b_lit = matches!(self.node(b), Node::NatLit(_) | Node::StrLit(_) | Node::BytesLit(_));
            if a_lit != b_lit {
                let (lit, other) = if a_lit { (a, b) } else { (b, a) };
                let h = self.head(other);
                let is_ctor_app = matches!(self.node(h), Node::Const(n, _) if self.env.ctor(n).is_some());
                if is_ctor_app {
                    if let Some(c) = self.lit_to_ctor(lit)? {
                        match self.def_eq_core(c, other)? {
                            Out::Yes => return Ok(self.yes(a, b)),
                            Out::No => {}
                            Out::Exceeded => return Ok(Out::Exceeded),
                        }
                    }
                }
            }
            // 14
            let ta = self.infer(a, false)?;
            if self.unit_like(ta)? {
                let tb = self.infer(b, false)?;
                match self.def_eq_core(ta, tb)? {
                    Out::Yes => return Ok(self.yes(a, b)),
                    Out::No => return Ok(Out::No),
                    Out::Exceeded => return Ok(Out::Exceeded),
                }
            }
            return Ok(Out::No);
        }
    }
}
