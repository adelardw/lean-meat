//! The declarations accepted so far.
use crate::kernel::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hint {
    Opaque, // `"opaque"`: never preferred for unfolding, but it IS a definition and can be unfolded
    Regular(u32),
    Abbrev,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QuotKind {
    Type,
    Mk,
    Lift,
    Ind,
}
/// The flags of an inductive type (KERNEL.md, "Inductive types").
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Flags {
    pub is_rec: bool,
    pub is_impredicative: bool,
    pub is_k: bool,
    pub has_projections: bool,
    pub has_eta: bool,
    pub has_large_elim: bool,
}
#[derive(Clone, Debug)]
pub struct Induct {
    pub flags: Flags,
    pub num_params: u32,
    pub num_indices: u32,
    pub ctors: Vec<NameId>,
    pub all: Vec<NameId>, // the types of the mutual block
    pub num_nested: u32,
    /// the level of the type's sort: `Sort level` after all parameters and indices
    pub level: LevelId,
}
#[derive(Clone, Debug)]
pub struct Ctor {
    pub induct: NameId,
    pub cidx: u32,
    pub num_params: u32,
    pub num_fields: u32,
}
#[derive(Clone, Debug)]
pub struct Rule {
    pub ctor: NameId,
    pub num_fields: u32,
    pub rhs: ExprId,
}
#[derive(Clone, Debug)]
pub struct Rec {
    pub num_params: u32,
    pub num_indices: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub k: bool,
    pub rules: Vec<Rule>, // empty when the type has no large elimination: the recursor then never reduces
    /// the inductive type of the major premise (for an auxiliary recursor: the container, such as `List`)
    pub major: NameId,
}
impl Rec {
    /// position of the major premise among the recursor's arguments
    pub fn major_idx(&self) -> usize {
        (self.num_params + self.num_motives + self.num_minors + self.num_indices) as usize
    }
}
#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    Def {
        value: ExprId,
        hint: Hint,
    },
    /// Theorems and opaques are never unfolded, so the value is not kept.
    Thm,
    Opaque,
    Quot(QuotKind),
    Induct(Box<Induct>),
    Ctor(Ctor),
    Rec(Box<Rec>),
}
#[derive(Clone, Debug)]
pub struct Decl {
    pub name: NameId,
    pub uparams: Vec<NameId>,
    pub ty: ExprId,
    pub kind: Kind,
}

/// Indexed by name id.
#[derive(Default)]
pub struct Env {
    decls: Vec<Option<Box<Decl>>>,
    /// the rules of all recursors: constructor, number of fields, right side (`Info::rules`)
    pub rules: Vec<[u32; 3]>,
    /// names added since the last `end_decl` (for the dangling-id guard)
    pub recent: Vec<NameId>,
    /// the blocks with nested types, for `names_of_copies`
    pub copied: Vec<crate::copies::Copied>,
    /// a definition that reaches a literal over `BIG` came behind nodes that name it: from here on every pair is looked at
    pub big_late: bool,
}
impl Env {
    pub fn new() -> Env {
        Env::default()
    }
    #[inline]
    pub fn get(&self, n: NameId) -> Option<&Decl> {
        self.decls.get(n as usize)?.as_deref()
    }
    /// A name can be declared once. `up`: `Levels::params_id` of its parameters (`Kernel::add_decl` is the way in).
    pub fn add(&mut self, d: Decl, up: u32) -> R<()> {
        let n = d.name as usize;
        if self.decls.len() <= n {
            self.decls.resize(n + 1, None);
        }
        if self.decls[n].is_some() {
            return reject("a name is declared twice");
        }
        let first = if let Kind::Induct(i) = &d.kind { i.ctors.first().copied() } else { None };
        let i = crate::info::inf_mut(d.name);
        let early = i.hint & crate::info::H_EARLY != 0;
        *i = crate::info::make(&d, up, &mut self.rules, first);
        // the nodes that name it already have no F_BIG, nor what stands over them
        self.big_late |= early && i.hint & crate::heap::F_BIG != 0;
        #[cfg(any(audit, tiny, narrow, alike_judge))]
        crate::alike::declared(d.name);
        self.recent.push(d.name);
        self.decls[n] = Some(Box::new(d));
        Ok(())
    }
    /// Only for the temporary declarations of an inductive block while it is checked, and only while no walk can have seen
    /// n: no check began after n was declared, or n is a copy, which no node of the file names. The walk keeps "well
    /// typed" for the rest of the run (`alike.rs`, condition 9).
    pub fn remove(&mut self, n: NameId) {
        #[cfg(any(audit, tiny, narrow, alike_judge))]
        crate::alike::taken_back(n);
        self.decls[n as usize] = None;
        *crate::info::inf_mut(n) = Default::default();
    }
    pub fn induct(&self, n: NameId) -> Option<&Induct> {
        match &self.get(n)?.kind {
            Kind::Induct(i) => Some(i),
            _ => None,
        }
    }
    pub fn ctor(&self, n: NameId) -> Option<&Ctor> {
        match &self.get(n)?.kind {
            Kind::Ctor(c) => Some(c),
            _ => None,
        }
    }
    pub fn rec(&self, n: NameId) -> Option<&Rec> {
        match &self.get(n)?.kind {
            Kind::Rec(r) => Some(r),
            _ => None,
        }
    }
}
impl Kernel {
    /// Make a declaration visible: after all its checks.
    pub fn add_decl(&mut self, d: Decl) -> R<()> {
        let up = self.lv.params_id(&d.uparams);
        self.env.add(d, up)
    }
}
