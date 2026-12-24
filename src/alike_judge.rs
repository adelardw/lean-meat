//! The judge of the copies, in the audit build and in the build `alike_judge`: is what was skipped the image of what was
//! walked? Both trees and both telescopes are gone through side by side, with nothing of what `alike` goes by: no mask, no
//! flag, no number of a shape, no hash, no distance in a byte. A variable is told by how many cells lie below it.
use crate::clo::*;
use crate::heap::*;
use crate::kernel::Kernel;
use std::collections::{HashMap, HashSet};

/// Pairs of nodes of one judgement; what is larger is counted, not believed.
const FUEL: usize = if cfg!(audit) { 100_000 } else { 3_000_000 };
/// skips judged; of them too large; variables in the maps; maps that are not one to one
static mut COUNT: [u64; 4] = [0; 4];

/// The lowest loose variable of n from d on.
fn low(n: u32, d: u32, seen: &mut HashSet<(u32, u32)>) -> u32 {
    if !seen.insert((n, d)) {
        return u32::MAX;
    }
    let r = nd(n);
    match r.tag {
        BVAR if r.a >= d => r.a - d,
        APP => low(r.a, d, seen).min(low(r.b, d, seen)),
        LAM | PI => low(r.a, d, seen).min(low(r.b, d + 1, seen)),
        LET => low(r.a, d, seen).min(low(r.b, d, seen)).min(low(r.c, d + 1, seen)),
        PROJ => low(r.c, d, seen),
        _ => u32::MAX,
    }
}
#[derive(Default)]
struct Pairs {
    map: HashMap<u32, u32>,
    todo: Vec<(u32, u32)>,
    seen: HashSet<(u32, u32, u32, u32, u32)>,
    over: bool,
}
impl Pairs {
    /// x read in a context of dx cells, y in one of dy, b binders passed in both.
    fn one(&mut self, x: u32, dx: u32, y: u32, dy: u32, b: u32) -> bool {
        if self.seen.len() > FUEL {
            self.over = true;
            return true;
        }
        if !self.seen.insert((x, dx, y, dy, b)) {
            return true;
        }
        let (r, q) = (nd(x), nd(y));
        if r.tag != q.tag {
            return false;
        }
        match r.tag {
            BVAR if r.a < b || q.a < b => r.a == q.a,
            BVAR => {
                let (Some(p), Some(o)) = ((dx + b).checked_sub(r.a + 1), (dy + b).checked_sub(q.a + 1)) else {
                    limit("AUDIT: a copy: a variable outside the context")
                };
                if let Some(&z) = self.map.get(&p) {
                    return z == o;
                }
                self.map.insert(p, o);
                self.todo.push((p, o));
                true
            }
            APP => self.one(r.a, dx, q.a, dy, b) && self.one(r.b, dx, q.b, dy, b),
            LAM | PI => self.one(r.a, dx, q.a, dy, b) && self.one(r.b, dx, q.b, dy, b + 1),
            LET => self.one(r.a, dx, q.a, dy, b) && self.one(r.b, dx, q.b, dy, b) && self.one(r.c, dx, q.c, dy, b + 1),
            PROJ => r.a == q.a && r.b == q.b && self.one(r.c, dx, q.c, dy, b),
            CONST => r.a == q.a && r.b == q.b,
            SORT | STR | BYTES => r.a == q.a,
            NAT => (r.a, r.b, r.c) == (q.a, q.b, q.c),
            _ => false,
        }
    }
}
impl Kernel {
    /// n0 was walked in the context whose innermost cell among those it reads is k0; n is met in the present context, its
    /// lowest variable is the cell k; `alike` says that n is the image of n0.
    pub(super) fn judge_copy(&self, n0: u32, k0: u32, n: u32, k: u32) {
        #[cfg(audit)]
        if self.audit_skip() {
            return;
        }
        let c = unsafe { &mut *std::ptr::addr_of_mut!(COUNT) };
        c[0] += 1;
        let below = |mut c: u32| {
            let mut v = vec![];
            while c != 0 {
                v.push(c);
                c = self.cl.cells[c as usize].next
            }
            v.reverse();
            v
        };
        let (g0, g) = (below(k0), below(k));
        if self.cl.chain.len() < g.len() || g[..] != self.cl.chain[..g.len()] {
            limit("AUDIT: a copy: the cell is not one of the context")
        }
        let (l0, l) = (low(n0, 0, &mut HashSet::new()), low(n, 0, &mut HashSet::new()));
        if l == u32::MAX || l0 == u32::MAX || self.cl.chain.len() as u32 - l != g.len() as u32 {
            limit("AUDIT: a copy: the cell is not that of the lowest variable")
        }
        let mut j = Pairs::default();
        let mut ok = j.one(n0, g0.len() as u32 + l0, n, g.len() as u32 + l, 0);
        while let (true, Some((p, o))) = (ok, j.todo.pop()) {
            let (a, b) = (&self.cl.cells[g0[p as usize] as usize], &self.cl.cells[g[o as usize] as usize]);
            ok = j.one(a.dom, p, b.dom, o, 0) && (a.val == 0 || b.val != 0 && j.one(a.val, p, b.val, o, 0));
        }
        c[1] += j.over as u64;
        c[2] += j.map.len() as u64;
        c[3] += (j.map.values().collect::<HashSet<_>>().len() != j.map.len()) as u64;
        if !ok {
            limit(&format!("AUDIT: a copy: the node {n} was skipped and is no image of the node {n0}"))
        }
    }
}
pub fn report() {
    let c = unsafe { std::ptr::addr_of!(COUNT).read() };
    eprintln!(
        "copies: skips judged {}, too large to finish {}, variables in the maps {}, maps that are not one to one {}",
        c[0], c[1], c[2], c[3]
    )
}
