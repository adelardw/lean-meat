//! What a constant's type says about its arguments: which positions are proofs, and the sort the type ends in.
//!
//! A pure function of the type's nodes, their td and the levels: no engine, no context, no environments, so anybody may
//! call it at any moment. The answers are kept in `Info` and die with it (`Env::remove`).
use crate::heap::*;
use crate::info::*;
use crate::kernel::*;

/// `Info::psort` when the sort could not be read off: nothing is known.
pub const PSORT_NONE: u32 = u32::MAX;
/// Positions from here on have no bit in `Info::pmask`.
const BITS: usize = if cfg!(narrow) { 4 } else { 64 };
/// Nodes looked at for one constant; beyond: not known. A type is a graph with sharing and may be deep, so every step
/// is counted.
const FUEL: u32 = 4000;

impl Kernel {
    /// The record of a visible constant with `arity`, `pmask` and `psort` filled in.
    ///
    /// Bit i of `pmask` is set only if the type begins with more than i written Pis (x1 : A1) .. and A(i+1), read under
    /// the earlier x as unknown variables, has the type `Sort l` with l = 0 for every assignment of the constant's
    /// parameters (condition 15). Then two applications of the constant with equal levels, equally many arguments and
    /// equal other positions have equal proofs there (16). No bit: not known, or not a proof.
    #[inline(always)]
    pub fn tele(&mut self, name: NameId) -> &'static Info {
        let i = inf(name);
        if i.seen & S_TELE == 0 {
            self.tele_make(name)
        }
        i
    }
    #[inline(never)]
    fn tele_make(&mut self, name: NameId) {
        if inf(name).kind == K_NONE {
            return;
        }
        let mut doms: Vec<u32> = Vec::with_capacity(16);
        let (mut t, mut mask, mut pis, mut fuel) = (inf(name).ty, 0u64, 0u32, FUEL);
        while nd(t).tag == PI {
            let r = nd(t);
            if doms.len() < BITS {
                if self.sort_under(r.a, &mut doms, &mut fuel) == Some(0) {
                    mask |= 1 << doms.len()
                }
                doms.push(r.a);
            }
            pis += 1;
            t = r.b;
        }
        let end = if pis as usize <= BITS { self.sort_under(t, &mut doms, &mut fuel) } else { None };
        let i = inf_mut(name);
        i.arity = pis.min(ARITY_MAX) as u16;
        i.pmask = mask;
        i.psort = end.unwrap_or(PSORT_NONE);
        i.seen |= S_TELE;
        // made once, at the first use, and that is not in the same declaration in every run: shared out by the constant
        #[cfg(audit)]
        if self.en.part.1 <= 1 || self.audit_mine(name as u64) {
            self.audit_tele(name)
        }
    }
    /// The plain rules must agree with every bit and with the sort. What they find beyond that is only counted
    /// (`LKE_TELE=1`).
    #[cfg(audit)]
    fn audit_tele(&mut self, name: NameId) {
        let i = *inf(name);
        let (d0, mut t, mut k) = (self.depth, i.ty, 0usize);
        let (mut have, mut miss) = (0, 0);
        while let crate::heap::Node::Pi(a, b) = self.node(t) {
            let p = self.is_prop(a);
            let bit = k < BITS && i.pmask >> k & 1 != 0;
            match p {
                Ok(true) => {
                    if bit {
                        have += 1
                    } else {
                        miss += 1
                    }
                }
                Ok(false) if bit => limit(&format!("AUDIT: tele: argument {k} of {} is no proof", self.nm.show(name))),
                _ => {}
            }
            let x = self.open(a);
            t = self.instantiate(b, x);
            k += 1;
        }
        if i.psort != PSORT_NONE {
            let ok = self.infer(t, false).and_then(|s| self.ensure_sort(s)).map(|l| self.lv.eq(l, i.psort));
            if let Ok(false) = ok {
                limit(&format!("AUDIT: tele: the sort of {}", self.nm.show(name)))
            }
        }
        self.depth = d0;
        if std::env::var_os("LKE_TELE").is_some() {
            eprintln!("tele {} proofs {have} missed {miss} sort {}", self.nm.show(name), i.psort != PSORT_NONE)
        }
    }
    /// The level l such that the type of t is `Sort l`, when it can be read off; t is well typed below binders of the
    /// types `doms` (the last one is variable 0). A level that is zero for every assignment is given as 0. `doms` is
    /// left as it was.
    fn sort_under(&mut self, t: u32, doms: &mut Vec<u32>, fuel: &mut u32) -> Option<LevelId> {
        let r = nd(t);
        *fuel = fuel.checked_sub(1 + r.nargs as u32)?;
        if r.tag == PI {
            // the sort of a Pi is imax of the two: zero if and only if the body's is
            doms.push(r.a);
            let b = self.sort_under(r.b, doms, fuel);
            doms.pop();
            let b = b?;
            if b == 0 {
                return Some(0);
            }
            let a = self.sort_under(r.a, doms, fuel)?;
            let l = self.lv.mk(crate::level::LNode::IMax(a, b));
            return Some(self.zero_or(l));
        }
        let l = match r.tag {
            SORT => {
                let l = self.lv.mk(crate::level::LNode::Succ(r.a));
                return Some(l);
            }
            APP | CONST if r.c != 0 => {
                // the head is a constant: its type after the arguments, under the arguments and the levels
                let h = nd(r.head);
                let e = nd(r.c);
                match e.tag {
                    SORT => {
                        let s = self.lv.sub(inf(h.a).up, h.b);
                        self.lv.sub_level(e.a, s)
                    }
                    // the type of t is one of its arguments
                    BVAR => {
                        let mut x = t;
                        for _ in 0..e.a {
                            if nd(x).tag != APP {
                                return None;
                            }
                            x = nd(x).a;
                        }
                        if nd(x).tag != APP {
                            return None;
                        }
                        let a = nd(nd(x).b);
                        if a.tag != SORT {
                            return None;
                        }
                        a.a
                    }
                    _ => return None,
                }
            }
            BVAR | APP => {
                // the head is a variable of the telescope: its type is written there
                let h = nd(r.head);
                if h.tag != BVAR || h.a as usize >= doms.len() || r.nargs == crate::heap::NARGS_MAX {
                    return None;
                }
                let mut d = doms[doms.len() - 1 - h.a as usize];
                for _ in 0..r.nargs {
                    if nd(d).tag != PI {
                        return None;
                    }
                    d = nd(d).b;
                }
                if nd(d).tag != SORT {
                    return None;
                }
                nd(d).a
            }
            _ => return None,
        };
        Some(self.zero_or(l))
    }
    fn zero_or(&mut self, l: LevelId) -> LevelId {
        if l != 0 && self.lv.is_zero(l) {
            0
        } else {
            l
        }
    }
}
