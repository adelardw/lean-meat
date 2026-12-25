//! The judge of the walk's own yes, in the audit build only.
//!
//! `walk_eq`, the stamps, `pair` and the engine have judges of their own. What the walk makes of their answers had
//! none: which type a place wants, the level of a sort, the rule of projections, that no check is lost on the way. Here
//! the plain rules are asked, from empty caches, about each whole term the walk accepted (`audit_root`), and about the
//! type of each single term it compared (`audit_typed`). In a correct file all that is true whatever the walk forgets.
//! So the walk itself, the functions of the normal build, also gets terms of the file with one place changed
//! (`audit_wrong`), most of them ill typed: where it accepts one, the plain rules must accept it, too.
use super::*;

#[derive(Default)]
struct Judge {
    rng: u64,
    /// a made-up term is walked
    inside: bool,
    roots: u64,
    typed: u64,
    steps: u64,
    /// steps of the last question about a whole term
    took: u64,
    era: u32,
    /// stamps to put back
    old: Vec<(u32, u32)>,
    /// whole terms, agreed, not judged; types, not judged; made-up terms, accepted, agreed, not judged, refused though
    /// right, of so many looked at, dropped
    n: [u64; 12],
}
static mut JUDGE: Option<Judge> = None;
fn j() -> &'static mut Judge {
    unsafe {
        (*std::ptr::addr_of_mut!(JUDGE)).get_or_insert_with(|| Judge {
            steps: std::env::var("LKE_JUDGE").map_or(300_000, |n| n.parse().expect("LKE_JUDGE=n")),
            ..Default::default()
        })
    }
}
fn dice(n: u32) -> u32 {
    let r = &mut j().rng;
    *r = r.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
    ((*r >> 33) % n as u64) as u32
}
pub fn inside() -> bool {
    j().inside
}
/// `fresh` writes a stamp: what a made-up term leaves is taken back, for its walk may have failed below the node.
pub fn stamped(n: u32, old: u32) {
    if j().inside {
        j().old.push((n, old))
    }
}
pub fn report() {
    let n = &j().n;
    eprintln!("audit: walk: {} whole terms, {} agree, {} not judged; {} types, {} not judged; {} terms with one place changed, {} accepted, {} agree, {} not judged, {} dropped; refused though right: {} of {}",
        n[0], n[1], n[2], n[3], n[4], n[5], n[6], n[7], n[8], n[11], n[9], n[10]);
}

impl Kernel {
    /// The walk accepted the closed term n under the parameters `up`, with the type `want`.
    pub(super) fn audit_root(&mut self, n: u32, up: u32, want: u32) {
        use crate::engine::audit_count::{now, NAMED};
        let named = now().1 == NAMED;
        if !named && self.audit_skip() {
            return;
        }
        let c = j();
        if c.n[0] == 0 {
            extern "C" {
                fn atexit(f: extern "C" fn()) -> i32;
            }
            extern "C" fn last() {
                report()
            }
            unsafe {
                atexit(last);
            }
        }
        c.n[0] += 1;
        match self.plain_root(n, up, want, c.steps) {
            Ok(()) => c.n[1] += 1,
            Err(Stop::Reject(m)) => limit(&format!(
                "AUDIT: the walk accepted the term {n}, the plain rules do not: {m}\n  {}\n  {}",
                self.show(n, 6),
                self.show(want, 6)
            )),
            // out of steps or room; the walk has its own limits
            Err(Stop::Decline(m)) if m.starts_with("too ") => {
                c.n[2] += 1;
                let what = if nd(want).tag == SORT { "a whole type" } else { "a whole value" };
                self.unjudged(&format!("{what}: no answer for {n}"), &Stop::Decline(m), c.took, &[n, want])
            }
            Err(Stop::Decline(m)) => {
                limit(&format!("AUDIT: the walk accepted the term {n}, the plain rules cannot judge it: {m}"))
            }
        }
        if named {
            return;
        }
        self.audit_wrong(n, up, want);
        c.roots += 1;
        if c.roots.is_power_of_two() && c.roots >= 512 || c.roots % 32768 == 0 {
            report()
        }
    }
    /// The plain rules, which know nothing yet, about n : want.
    fn plain_root(&mut self, n: u32, up: u32, want: u32, most: u64) -> R<()> {
        let ps = self.lv.params(up).to_vec();
        let (mut seen, mut todo) = (IdSet::default(), vec![n]);
        while let Some(m) = todo.pop() {
            if !seen.insert(m) {
                continue;
            }
            let r = *nd(m);
            let ok = match r.tag {
                SORT => self.lv.params_within(r.a, &ps),
                CONST => self.lv.list(r.b).to_vec().iter().all(|&l| self.lv.params_within(l, &ps)),
                APP | LAM | PI => {
                    todo.extend([r.a, r.b]);
                    true
                }
                LET => {
                    todo.extend([r.a, r.b, r.c]);
                    true
                }
                PROJ => {
                    todo.push(r.c);
                    true
                }
                _ => true,
            };
            if !ok {
                return reject("unknown universe level parameter");
            }
        }
        self.c.clear();
        Self::clear_defeq_memos();
        let (steps, max, d) = (self.steps, self.max_steps, std::mem::replace(&mut self.depth, 0));
        self.max_steps = steps + most;
        let judge = std::mem::replace(&mut self.en.judge, true);
        let r = self.aside(|k| k.infer(n, true).and_then(|t| k.def_eq(t, want)));
        self.en.judge = judge;
        j().took = self.steps - steps;
        (self.steps, self.max_steps, self.depth) = (steps, max, d);
        self.c.clear();
        match r {
            Ok(true) => Ok(()),
            Ok(false) => reject("the term has another type"),
            Err(e) => Err(e),
        }
    }
    /// The walk says that n, walked in the present context, has the type t.
    pub(super) fn audit_typed(&mut self, who: &str, n: u32, t: Cl) {
        let c = j();
        c.typed += 1;
        if c.inside || self.en.judge || self.audit_skip() || self.ex.filed() > 400_000 && c.typed % 32 != 0 {
            return;
        }
        c.n[3] += 1;
        // the engine forgets its names for the context's variables when it is asked for the first time in a new era:
        // `audit_eq` does that
        if c.era != self.ex.era {
            c.era = self.ex.era;
            self.audit_eq("a type", t, t)
        }
        let mut memo = IdMap::default();
        let here = self.cl.here();
        let two = self.plain_force(cl(n, here), &mut memo).and_then(|a| Ok((a, self.plain_force(t, &mut memo)?)));
        let (a, b) = match two {
            Ok(x) => x,
            Err(e) => {
                c.n[4] += 1;
                return self.unjudged(&format!("{who}: no term for {n}"), &e, 0, &[]);
            }
        };
        let d = std::mem::replace(&mut self.depth, (self.cl.chain.len() as u32).max(nd(a).cell.max(nd(b).cell) as u32));
        let (steps, max) = (self.steps, self.max_steps);
        self.max_steps = steps + c.steps;
        let judge = std::mem::replace(&mut self.en.judge, true);
        let r = self.aside(|k| k.infer(a, false));
        self.en.judge = judge;
        let took = self.steps - steps;
        (self.steps, self.max_steps, self.depth) = (steps, max, d);
        match r {
            Ok(ty) => self.audit_nodes(who, ty, b),
            Err(Stop::Reject(m)) => {
                limit(&format!("AUDIT: {who}: the plain rules find no type: {m}\n  {}", self.show(a, 6)))
            }
            Err(e) => {
                c.n[4] += 1;
                self.unjudged(&format!("{who}: no answer for the type of {a}"), &e, took, &[a])
            }
        }
    }
    /// n with one place changed, put to the walk. n is closed and was accepted a moment ago; the context is empty.
    fn audit_wrong(&mut self, n: u32, up: u32, want: u32) {
        let c = j();
        if self.ex.filed() < 60 || c.roots > 1000 && c.roots % 8 != 0 {
            return;
        }
        for _ in 0..if c.roots > 1000 { 1 } else { 4 } {
            let v = self.twist(n, 0, 0);
            if v == n || self.ex.loose(v) != 0 {
                continue;
            }
            c.n[5] += 1;
            let cells = self.cl.cells.len();
            self.clean(v);
            let on = std::mem::replace(&mut self.en.ask.on, true);
            c.inside = true;
            // like the stamps: what a refused term left in `Kept` was never finished. In the product a refusal ends the
            // run
            super::kept_anew();
            let copies = crate::alike::state();
            super::walk_both::begin();
            let mut yes = None;
            self.ask_made_up(|k| {
                yes = Some(match k.audit_walked(v, want) {
                    Ok(()) => 1,
                    Err(e) => match *e {
                        Stop::Reject(_) => 0,
                        _ => 2,
                    },
                })
            });
            if let Some(a @ (0 | 1)) = yes {
                let first = if a == 1 { Ok(0) } else { reject("") };
                let _ = self.aside(|k| k.both(v, want, |k, v, t| k.audit_walked(v, t).map(|()| 0), first));
            }
            c.inside = false;
            super::kept_anew();
            crate::alike::put_back(&copies);
            self.en.ask.on = on;
            self.cl.chain.truncate(0);
            self.cl.begin();
            for (n, old) in c.old.drain(..).rev() {
                unsafe { *stamp(n) = old }
            }
            // a cell is found again by its type's number, which the engine gives to another term one day: these are
            // never found (no type has itself)
            for c in &mut self.cl.cells[cells..] {
                (c.dom, c.val) = (n, n)
            }
            self.audit_cells(cells as u32, n);
            match yes {
                Some(1) => {
                    c.n[6] += 1;
                    match self.plain_root(v, up, want, c.steps) {
                        Ok(()) => c.n[7] += 1,
                        // the parameters are `root`'s to refuse, and it reads them from tables that the reader fills
                        Err(Stop::Reject(m)) if m.starts_with("unknown universe") => c.n[6] -= 1,
                        Err(Stop::Reject(m)) => limit(&format!("AUDIT: the walk accepts a term with one place changed, the plain rules do not: {m}\n  {}\n  {}\n  before: {}", self.show(v, 7), self.show(want, 6), self.show(n, 7))),
                        Err(_) => c.n[8] += 1,
                    }
                }
                Some(0) if dice(8) == 0 => {
                    c.n[10] += 1;
                    if self.plain_root(v, up, want, 20_000).is_ok() {
                        c.n[9] += 1
                    }
                }
                Some(_) => {}
                None => c.n[11] += 1,
            }
        }
    }
    /// `check_value` for a term that the reader did not make.
    fn audit_walked(&mut self, v: u32, want: u32) -> W<()> {
        self.cl.begin();
        if nd(want).tag == SORT {
            self.see(v)?;
            let l = self.level_of(v)?;
            return if self.lv.eq(l, nd(want).a) { Ok(()) } else { no("another sort") };
        }
        self.has_type(v, cl(want, ctx_env(0)))
    }
    /// The engine's nodes below v are new to the walk: what is kept at their numbers is of nodes that are gone (the
    /// judge of `pair` leaves stamps).
    fn clean(&mut self, v: u32) {
        let (mut seen, mut todo) = (IdSet::default(), vec![v]);
        while let Some(m) = todo.pop() {
            if is_file(m) || !seen.insert(m) {
                continue;
            }
            j().old.push((m, unsafe { std::mem::replace(&mut *stamp(m), 0) }));
            let r = *nd(m);
            match r.tag {
                APP | LAM | PI => todo.extend([r.a, r.b]),
                LET => todo.extend([r.a, r.b, r.c]),
                PROJ => todo.push(r.c),
                _ => {}
            }
        }
    }
    /// `app` is about to ask `pair` about the argument x of r. A variable whose type is the engine's node: `pair` and
    /// its judge would remember it, so the question goes the long way (r is no variable).
    pub(super) fn audit_var(&self, r: &'static Rec, x: &'static Rec) -> &'static Rec {
        if !j().inside || x.tag != BVAR {
            return x;
        }
        if is_file(self.cl.cells[self.cl.chain[self.cl.chain.len() - 1 - x.a as usize] as usize].dom) {
            x
        } else {
            r
        }
    }
}
