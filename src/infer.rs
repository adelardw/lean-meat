//! Types.
use crate::heap::Node;
use crate::kernel::*;
use crate::level::LNode;

/// From this many open binders on, `infer` checks what is below a binder by `infer_in`.
const DEEP: u32 = 128;

/// A variable that stands for a loose bound variable in `infer_in`, and the types found while it was the last one. The
/// variables before it cannot change as long as it is there, so an id of the file has one meaning in `types`.
struct OpenVar {
    var: ExprId,
    types: IdMap<ExprId, ExprId>,
}

impl Kernel {
    /// The type of `e` (no loose bound variables). With `check` everything in `e` is verified; without it `e` is known
    /// to be well typed and only the type is made, as cheaply as possible.
    pub fn infer(&mut self, e: ExprId, check: bool) -> R<ExprId> {
        self.guard()?;
        if let Some(&t) = self.c.infer_check.get(&e) {
            return Ok(t);
        }
        if !check {
            if let Some(&t) = self.c.infer_only.get(&e) {
                return Ok(t);
            }
        }
        let t = self.infer_go(e, check)?;
        if check {
            self.c.infer_check.insert(e, t);
        } else {
            self.c.infer_only.insert(e, t);
        }
        Ok(t)
    }

    fn infer_go(&mut self, e: ExprId, check: bool) -> R<ExprId> {
        let n = self.node(e);
        if check && self.depth >= DEEP && matches!(n, Node::Lam(..) | Node::Pi(..) | Node::Let(..)) {
            return self.infer_in_go(e, &mut Vec::new());
        }
        match n {
            Node::Sort(l) => {
                let l = self.lv.mk(LNode::Succ(l));
                Ok(self.mk_sort(l))
            }
            Node::Const(n, ls) => {
                let (ty, uparams) = match self.env.get(n) {
                    Some(d) => (d.ty, d.uparams.clone()),
                    None => return reject("unknown constant"),
                };
                if self.lv.list(ls).len() != uparams.len() {
                    return reject("constant given the wrong number of universe levels");
                }
                Ok(self.inst_levels(ty, &uparams, ls))
            }
            Node::App(f, a) => {
                if check {
                    let tf = self.infer(f, true)?;
                    let tf = self.whnf(tf)?;
                    let Node::Pi(dom, body) = self.node(tf) else {
                        return reject("applied term is not a function");
                    };
                    let ta = self.infer(a, true)?;
                    if !self.def_eq(ta, dom)? {
                        return reject("argument type does not match the domain");
                    }
                    Ok(self.instantiate(body, a))
                } else {
                    self.infer_app_only(e)
                }
            }
            Node::Lam(a, b) => {
                if check {
                    let ta = self.infer(a, true)?;
                    self.ensure_sort(ta)?;
                }
                let x = self.open(a);
                let body = self.instantiate(b, x);
                let tb = self.infer(body, check)?;
                let res = self.bind(&[x], tb, true);
                self.close(1);
                Ok(res)
            }
            Node::Pi(a, b) => {
                let ta = self.infer(a, check)?;
                let u = self.ensure_sort(ta)?;
                let x = self.open(a);
                let body = self.instantiate(b, x);
                let tb = self.infer(body, check)?;
                let v = self.ensure_sort(tb)?;
                self.close(1);
                let l = self.lv.mk(LNode::IMax(u, v));
                Ok(self.mk_sort(l))
            }
            Node::Let(a, v, b) => {
                if check {
                    let ta = self.infer(a, true)?;
                    self.ensure_sort(ta)?;
                    let tv = self.infer(v, true)?;
                    if !self.def_eq(tv, a)? {
                        return reject("let value does not have the stated type");
                    }
                }
                let x = self.open_let(a, v);
                let body = self.instantiate(b, x);
                let tb = self.infer(body, check)?;
                let tb = self.abstract_fvars(tb, &[x]);
                let res = self.instantiate(tb, v);
                self.close(1);
                Ok(res)
            }
            Node::Proj(s, i, x) => {
                let tx = self.infer(x, check)?;
                let tx = self.whnf(tx)?;
                let (head, args) = self.spine(tx);
                let Node::Const(n, ls) = self.node(head) else {
                    return reject("projection of a term whose type is not a structure");
                };
                if n != s {
                    return reject("projection names a different structure than the type");
                }
                let (num_params, ctor_name, ind_level, ind_impred) = match self.env.induct(s) {
                    Some(ind) => (ind.num_params, ind.ctors.first().copied(), ind.level, ind.flags.is_impredicative),
                    None => return reject("projection of a non-inductive type"),
                };
                if args.len() != num_params as usize {
                    return reject("projection of a structure with the wrong number of parameters");
                }
                if !self.proj_allowed(s, i, x, tx)? {
                    return reject("projection of a type without projections");
                }
                let Some(c) = ctor_name else {
                    return reject("projection of a type without a constructor");
                };
                let (num_fields, cty, cuparams) = match self.env.get(c) {
                    Some(d) => match &d.kind {
                        crate::env::Kind::Ctor(ct) => (ct.num_fields, d.ty, d.uparams.clone()),
                        _ => return reject("projection of a type without a constructor"),
                    },
                    None => return reject("projection of a type without a constructor"),
                };
                if i >= num_fields {
                    return reject("projection index out of range");
                }
                if self.lv.list(ls).len() != cuparams.len() {
                    return reject("constant given the wrong number of universe levels");
                }
                let mut ty = self.inst_levels(cty, &cuparams, ls);
                for &p in &args {
                    self.guard()?;
                    ty = self.whnf(ty)?;
                    let Node::Pi(_, body) = self.node(ty) else {
                        return reject("constructor type has too few parameters");
                    };
                    ty = self.instantiate(body, p);
                }
                for j in 0..i {
                    self.guard()?;
                    ty = self.whnf(ty)?;
                    let Node::Pi(_, body) = self.node(ty) else {
                        return reject("constructor type has too few fields");
                    };
                    let field = self.mk_proj(s, j, x);
                    ty = self.instantiate(body, field);
                }
                ty = self.whnf(ty)?;
                let Node::Pi(dom, _) = self.node(ty) else {
                    return reject("constructor type has too few fields");
                };
                // A structure that lives in Prop (or can live in Prop for some level) may project only
                // a proposition: the field's type must itself be a proposition.
                if (self.lv.is_zero(ind_level) || ind_impred) && !self.is_prop(dom)? {
                    return reject("projection of a structure in Prop whose field is not a proposition");
                }
                Ok(dom)
            }
            Node::NatLit(_) => {
                if !self.pre.nat_ok {
                    if self.pre.unknown {
                        return decline("cannot judge the Nat prelude shape");
                    }
                    return reject("Nat literal without a genuine Nat");
                }
                Ok(self.mk_const(self.pre.nat, 0))
            }
            Node::StrLit(_) => {
                if !self.pre.string_ok {
                    if self.pre.unknown {
                        return decline("cannot judge the String prelude shape");
                    }
                    return reject("String literal without a genuine String");
                }
                Ok(self.mk_const(self.pre.string, 0))
            }
            Node::BytesLit(_) => {
                if !self.pre.bytes_ok {
                    if self.pre.unknown {
                        return decline("cannot judge the ByteArray prelude shape");
                    }
                    return reject("ByteArray literal without a genuine ByteArray");
                }
                Ok(self.mk_const(self.pre.byte_array, 0))
            }
            Node::FVar(_, ty, _) => Ok(ty),
            Node::BVar(_) => reject("loose bound variable"),
        }
    }

    /// `infer(e', true)`, where `e'` is `e` with its loose variables replaced by those of `ctx` (the last one for 0).
    /// The rules are those of `infer_go`, but the body of a binder is not instantiated: n nested binders then cost n
    /// steps, not n copies of all that is below them (perf/app-lam).
    fn infer_in(&mut self, e: ExprId, ctx: &mut Vec<OpenVar>) -> R<ExprId> {
        self.guard()?;
        if self.ex.loose(e) == 0 {
            return self.infer(e, true);
        }
        let Some(last) = ctx.last() else { return reject("loose bound variable") };
        if let Some(&t) = last.types.get(&e) {
            return Ok(t);
        }
        let t = self.infer_in_go(e, ctx)?;
        // `infer_in_go` took out every variable it put in: the last one is the same again
        ctx.last_mut().unwrap().types.insert(e, t);
        Ok(t)
    }

    fn infer_in_go(&mut self, e: ExprId, ctx: &mut Vec<OpenVar>) -> R<ExprId> {
        match self.node(e) {
            Node::App(f, a) => {
                let tf = self.infer_in(f, ctx)?;
                let tf = self.whnf(tf)?;
                let Node::Pi(dom, body) = self.node(tf) else {
                    return reject("applied term is not a function");
                };
                let ta = self.infer_in(a, ctx)?;
                if !self.def_eq(ta, dom)? {
                    return reject("argument type does not match the domain");
                }
                if self.ex.loose(body) == 0 {
                    return Ok(body);
                }
                let a = self.put_ctx(a, ctx)?;
                Ok(self.instantiate(body, a))
            }
            Node::Lam(a, b) => {
                let ta = self.infer_in(a, ctx)?;
                self.ensure_sort(ta)?;
                let a = self.put_ctx(a, ctx)?;
                let x = self.open(a);
                let tb = self.infer_under(b, x, ctx)?;
                let res = self.bind(&[x], tb, true);
                self.close(1);
                Ok(res)
            }
            Node::Pi(a, b) => {
                let ta = self.infer_in(a, ctx)?;
                let u = self.ensure_sort(ta)?;
                let a = self.put_ctx(a, ctx)?;
                let x = self.open(a);
                let tb = self.infer_under(b, x, ctx)?;
                let v = self.ensure_sort(tb)?;
                self.close(1);
                let l = self.lv.mk(LNode::IMax(u, v));
                Ok(self.mk_sort(l))
            }
            Node::Let(a, v, b) => {
                let ta = self.infer_in(a, ctx)?;
                self.ensure_sort(ta)?;
                let tv = self.infer_in(v, ctx)?;
                let a = self.put_ctx(a, ctx)?;
                if !self.def_eq(tv, a)? {
                    return reject("let value does not have the stated type");
                }
                let v = self.put_ctx(v, ctx)?;
                let x = self.open_let(a, v);
                let tb = self.infer_under(b, x, ctx)?;
                let tb = self.abstract_fvars(tb, &[x]);
                let res = self.instantiate(tb, v);
                self.close(1);
                Ok(res)
            }
            _ => {
                let e = self.put_ctx(e, ctx)?;
                self.infer(e, true)
            }
        }
    }

    /// The type of the body `b` of a binder whose variable is `x`.
    fn infer_under(&mut self, b: ExprId, x: ExprId, ctx: &mut Vec<OpenVar>) -> R<ExprId> {
        ctx.push(OpenVar { var: x, types: IdMap::default() });
        let t = self.infer_in(b, ctx)?;
        ctx.pop();
        Ok(t)
    }

    /// `e` with its loose variables replaced by those of `ctx`.
    fn put_ctx(&mut self, e: ExprId, ctx: &[OpenVar]) -> R<ExprId> {
        let n = self.ex.loose(e) as usize;
        if n > ctx.len() {
            return reject("loose bound variable");
        }
        let vs: Vec<ExprId> = ctx[ctx.len() - n..].iter().map(|v| v.var).collect();
        Ok(self.instantiate_rev(e, &vs))
    }

    /// Infer-only application: walk the whole spine and instantiate late, so that no intermediate type is built.
    fn infer_app_only(&mut self, e: ExprId) -> R<ExprId> {
        let (head, args) = self.spine(e);
        let mut ty = self.infer(head, false)?;
        let mut i = 0usize;
        while i < args.len() {
            self.guard()?;
            ty = self.whnf(ty)?;
            let Node::Pi(_, body) = self.node(ty) else {
                return reject("applied term is not a function");
            };
            let start = i;
            let mut cur = body;
            i += 1;
            while i < args.len() {
                match self.node(cur) {
                    Node::Pi(_, b) => {
                        cur = b;
                        i += 1;
                    }
                    _ => break,
                }
            }
            ty = self.instantiate_rev(cur, &args[start..i]);
        }
        Ok(ty)
    }

    /// `ty` in weak head normal form, which must be a sort: its level. Else reject.
    pub fn ensure_sort(&mut self, ty: ExprId) -> R<LevelId> {
        let ty = self.whnf(ty)?;
        match self.node(ty) {
            Node::Sort(l) => Ok(l),
            _ => reject("the type is not a sort"),
        }
    }

    /// `ty` in weak head normal form, which must be a Pi: (domain, codomain with one loose variable). Else reject.
    pub fn ensure_pi(&mut self, ty: ExprId) -> R<(ExprId, ExprId)> {
        let ty = self.whnf(ty)?;
        match self.node(ty) {
            Node::Pi(a, b) => Ok((a, b)),
            _ => reject("the type is not a function type"),
        }
    }

    /// May the projection `i` of x stand, x of type `tx` = `s params` in weak head normal form (KERNEL.md, "Types")? By
    /// the flag of `s`; and in a file older than format 3.2.0, which has no such flag, also when a proof is taken out
    /// of a proof: x proves a proposition, field i is a proof, and so is every earlier field that something after it
    /// depends on.
    pub fn proj_allowed(&mut self, s: NameId, i: u32, x: ExprId, tx: ExprId) -> R<bool> {
        let Some(ind) = self.env.induct(s) else { return Ok(false) };
        if ind.flags.has_projections {
            return Ok(true);
        }
        if self.format_320 || ind.ctors.len() != 1 || ind.num_indices != 0 {
            return Ok(false);
        }
        let (c, np) = (ind.ctors[0], ind.num_params as usize);
        let (head, args) = self.spine(tx);
        let Node::Const(n, ls) = self.node(head) else { return Ok(false) };
        let Some(d) = self.env.get(c) else { return Ok(false) };
        let (cty, ups) = (d.ty, d.uparams.clone());
        if n != s || args.len() != np || self.lv.list(ls).len() != ups.len() {
            return Ok(false);
        }
        // a type that is a proposition for some levels only: the older rules called it data, which we cannot vouch for
        if !self.is_prop(tx)? {
            return decline("projection of a type that may be a proposition");
        }
        let mut ty = self.inst_levels(cty, &ups, ls);
        for &p in &args {
            self.guard()?;
            ty = self.whnf(ty)?;
            let Node::Pi(_, body) = self.node(ty) else { return Ok(false) };
            ty = self.instantiate(body, p);
        }
        for j in 0..=i {
            self.guard()?;
            ty = self.whnf(ty)?;
            let Node::Pi(dom, body) = self.node(ty) else { return Ok(false) };
            if (j == i || self.ex.loose(body) > 0) && !self.is_prop(dom)? {
                return Ok(false);
            }
            if j < i {
                let field = self.mk_proj(s, j, x);
                ty = self.instantiate(body, field);
            }
        }
        Ok(true)
    }

    /// `ty` is a proposition: its own type is `Sort l` with `l` zero for all parameters.
    pub fn is_prop(&mut self, ty: ExprId) -> R<bool> {
        let t = self.infer(ty, false)?;
        let t = self.whnf(t)?;
        match self.node(t) {
            Node::Sort(l) => Ok(self.lv.is_zero(l)),
            _ => Ok(false),
        }
    }
}
