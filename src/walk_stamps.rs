//! The judge of the stamps, in the audit build only.
//!
//! A stamp that is hit says: n was walked, and all it depends on is as it was. In a correct file n is well typed
//! wherever it stands, so walking it again would show nothing; the judge compares the contexts themselves, with the
//! exact loose variables of each term, found by a traversal that uses no mask. `moved` is also asked about contexts
//! that never met: a node of the file and two cells drawn at random.
use super::walk_eq::w;
use crate::clo::*;
use crate::heap::*;
use crate::kernel::*;

struct Judge {
    rng: u64,
    asked: u64,
    yes: u64,
    hits: u64,
    /// cells by type and value, and how many cells are in it
    alike: std::collections::BTreeMap<(u32, u32), Vec<u32>>,
    known: usize,
    /// by key, the two terms of a question written out in this era
    questions: std::collections::BTreeMap<[u64; super::WORDS], (u32, u32)>,
    era: u32,
    keys: u64,
    /// `audit_level` is at work
    inside: bool,
    /// answers of `Kept`: nodes met again, levels
    kept: [u64; 2],
}
static mut JUDGE: Judge = Judge {
    rng: 7,
    asked: 0,
    yes: 0,
    hits: 0,
    alike: std::collections::BTreeMap::new(),
    known: 1,
    questions: std::collections::BTreeMap::new(),
    era: 0,
    keys: 0,
    inside: false,
    kept: [0; 2],
};
fn j() -> &'static mut Judge {
    unsafe { &mut *std::ptr::addr_of_mut!(JUDGE) }
}
fn dice(n: usize) -> usize {
    let r = &mut j().rng;
    *r = r.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
    ((*r >> 33) % n as u64) as usize
}
/// The loose variables of n, in order.
fn loose(n: u32) -> std::collections::BTreeSet<u32> {
    let mut out = std::collections::BTreeSet::new();
    let mut seen: IdSet<(u32, u32)> = Default::default();
    let mut todo = vec![(n, 0u32)];
    while let Some((x, d)) = todo.pop() {
        if !seen.insert((x, d)) {
            continue;
        }
        let r = nd(x);
        match r.tag {
            BVAR if r.a >= d => {
                out.insert(r.a - d);
            }
            APP => todo.extend([(r.a, d), (r.b, d)]),
            LAM | PI => todo.extend([(r.a, d), (r.b, d + 1)]),
            LET => todo.extend([(r.a, d), (r.b, d), (r.c, d + 1)]),
            PROJ => todo.push((r.c, d)),
            _ => {}
        }
    }
    out
}

/// The same term, letter by letter; the context's variables are nodes of their own.
fn letter(a: u32, b: u32) -> bool {
    let mut seen: IdSet<(u32, u32)> = Default::default();
    let mut todo = vec![(a, b)];
    while let Some((a, b)) = todo.pop() {
        if a == b || !seen.insert((a, b)) {
            continue;
        }
        let (r, q) = (nd(a), nd(b));
        if r.tag != q.tag {
            return false;
        }
        match r.tag {
            APP | LAM | PI => todo.extend([(r.a, q.a), (r.b, q.b)]),
            LET => todo.extend([(r.a, q.a), (r.b, q.b), (r.c, q.c)]),
            PROJ => {
                if (r.a, r.b) != (q.a, q.b) {
                    return false;
                }
                todo.push((r.c, q.c))
            }
            CELL => return false,
            _ => {
                if (r.a, r.b) != (q.a, q.b) || r.tag > SORT && r.tag != CONST && r.c != q.c {
                    return false;
                }
            }
        }
    }
    true
}

impl Kernel {
    /// The audit's view of "walked before under this key": the exact loose variables of n, by a traversal that uses no
    /// mask, all lie at or above the key's cell; that cell and all below it are the present context, slot by slot
    /// (conditions 9, 11, 21). Every hit on a small file, each 1009th on a large one.
    pub(super) fn audit_stamp(&self, n: u32, r: &Rec) {
        if self.audit_skip() {
            return;
        }
        let c = &mut w().count[1];
        *c += 1;
        if self.ex.filed() > 500_000 && *c % 1009 != 0 {
            return;
        }
        let len = self.cl.chain.len() as u32;
        let vars = loose(n);
        let (low, high) = (vars.first().copied().unwrap_or(u32::MAX), vars.last().map_or(0, |v| v + 1));
        let bad = |s: &str| -> ! { limit(&format!("AUDIT: stamp of node {n}: {s}")) };
        if high > len {
            bad("a variable outside the context")
        }
        if r.range == 0 {
            if low != u32::MAX {
                bad("an open node was taken for closed")
            }
            return;
        }
        let at = r.mask.trailing_zeros();
        if low < at {
            bad("a variable below the key's")
        }
        let mut c = self.key(r, self.top());
        for p in (0..len - at).rev() {
            if self.cl.chain[p as usize] != c {
                bad("the key's cells are not the context")
            }
            let x = self.cl.cells[c as usize];
            let want = if x.val != 0 { [x.val, ctx_env(p as usize)] } else { [0, p] };
            if *slot(p) != want {
                bad("a slot is not its cell")
            }
            c = x.next;
        }
        if c != 0 {
            bad("cells below the context")
        }
    }
    /// `exact_key` named n's lowest loose variable: against the traversal that uses no mask.
    fn audit_exact(&self, n: u32) {
        let cell = match loose(n).first() {
            None => super::CLOSED,
            Some(&i) => self.cl.chain[self.cl.chain.len() - 1 - i as usize],
        };
        if self.exact_key(n) != super::two(n, cell) {
            limit(&format!("AUDIT: the lowest variable of the node {n}"))
        }
    }
    /// n was walked before under its exact key (`far_new`).
    pub(super) fn audit_far(&self, n: u32) {
        if self.audit_skip() {
            return;
        }
        self.audit_exact(n);
        j().kept[0] += 1;
    }
    /// The level l was kept for the product n (`level_kept`): what the rule makes of the levels of its two sides here
    /// is the same one. The sides are asked for the usual way, and what they answer from what is kept is not judged
    /// again, or the graph would be a tree once more.
    pub(super) fn audit_level(&mut self, n: u32, l: LevelId) -> super::W<()> {
        if self.audit_skip() {
            return Ok(());
        }
        self.audit_exact(n);
        if std::mem::replace(&mut j().inside, true) {
            return Ok(());
        }
        j().kept[1] += 1;
        if j().kept[1].is_power_of_two() && j().kept[1] > 1000 {
            eprintln!(
                "audit: kept for a root: {} nodes met again with far variables, {} levels",
                j().kept[0],
                j().kept[1]
            )
        }
        let r = *nd(n);
        let again = self.level_of_pi(n, &r);
        j().inside = false;
        if again? != l {
            limit(&format!("AUDIT: another level was kept for the product {n}"))
        }
        Ok(())
    }
    /// The slots of a spine's environment from `off` on are its arguments, each looked up by itself.
    pub(super) fn audit_spine(&self, n: u32, off: u32) {
        if self.audit_skip() {
            return;
        }
        let k = nargs(n) as u32;
        let mut m = n;
        for i in (0..k).rev() {
            let r = nd(m);
            if r.tag != APP || *slot(off + i) != self.arg(r.b) {
                limit(&format!("AUDIT: argument {i} of the spine {n}"))
            }
            m = r.a;
        }
        if nd(m).tag != CONST {
            limit(&format!("AUDIT: the spine {n} has no constant at its head"))
        }
    }
    /// `moved` said `same` about n, walked under the cell `old` and met under `new`; and wrong questions of the same
    /// kind.
    pub(super) fn audit_moved(&self, n: u32, old: u32, new: u32, same: bool) {
        if self.audit_skip() {
            return;
        }
        let c = j();
        c.hits += 1;
        let often = self.ex.filed() <= 500_000 || c.hits % 64 == 0;
        if same && often {
            self.audit_map(n, old, new)
        }
        if !often {
            return;
        }
        while c.known < self.cl.cells.len() {
            let x = self.cl.cells[c.known];
            c.alike.entry((x.dom, x.val)).or_default().push(c.known as u32);
            c.known += 1;
        }
        for i in 0..8 {
            // the node with another context, or another node; cells are drawn near each other, where contexts are alike
            let cells = self.cl.cells.len();
            let m = if i < 3 { n } else { id_of(1 + dice(self.ex.filed() - 1) as u32) };
            let near = |c: u32| 1 + ((c as usize - 1 + cells - 1 + dice(9) - 4) % (cells - 1)) as u32;
            let x = if dice(2) == 0 { near(old) } else { 1 + dice(cells - 1) as u32 };
            // mostly a cell with the same type and value in another place: what lies below decides
            let same = |c: u32| {
                let x = self.cl.cells[c as usize];
                let v = &j().alike[&(x.dom, x.val)];
                v[dice(v.len())]
            };
            let y = match dice(6) {
                0 => near(new),
                1 => near(x),
                _ => same(x),
            };
            if nd(m).range == 0 || matches!(nd(m).tag, CONST | SORT) || x == y {
                continue;
            }
            // the walk meets a node only where its variables are
            let (mut at, mut deep) = (y, 0);
            while at != 0 {
                at = self.cl.cells[at as usize].next;
                deep += 1
            }
            let vars = loose(m);
            if vars.last().unwrap() - vars.first().unwrap() >= deep {
                continue;
            }
            c.asked += 1;
            if self.moved(nd(m), x, y) {
                c.yes += 1;
                self.audit_map(m, x, y)
            }
        }
        if c.hits.is_power_of_two() && c.hits > 1000 {
            eprintln!("audit: moved: {} nodes met again; {} wrong questions, {} yes", c.hits, c.asked, c.yes)
        }
    }
    /// The cells from `from` on belonged to a made-up term and have n for type and value now (`walk_yes`).
    pub(super) fn audit_cells(&self, from: u32, n: u32) {
        let c = j();
        for i in from as usize..c.known {
            c.alike.entry((n, n)).or_default().push(i as u32)
        }
    }
    /// The map that takes each variable of n under `x` to the one at the same place under `y` respects types and
    /// values.
    fn audit_map(&self, n: u32, x: u32, y: u32) {
        let bad = |s: &str| -> ! { limit(&format!("AUDIT: moved: node {n}, cells {x} {y}: {s}")) };
        let chain = |mut c: u32| {
            let mut v = vec![];
            while c != 0 {
                v.push(c);
                c = self.cl.cells[c as usize].next
            }
            v
        };
        let (a, b) = (chain(x), chain(y));
        let vars = loose(n);
        let Some(&low) = vars.first() else { bad("a closed node") };
        let mut todo: Vec<u32> = vars.iter().map(|v| v - low).collect();
        let mut seen: IdSet<u32> = Default::default();
        while let Some(p) = todo.pop() {
            if !seen.insert(p) {
                continue;
            }
            let (Some(&c), Some(&d)) = (a.get(p as usize), b.get(p as usize)) else {
                bad("a variable below the context")
            };
            let (c, d) = (self.cl.cells[c as usize], self.cl.cells[d as usize]);
            if c.dom != d.dom {
                bad("another type")
            }
            if c.val != d.val {
                bad("another value")
            }
            for t in [c.dom, c.val] {
                if t != 0 {
                    todo.extend(loose(t).iter().map(|v| p + 1 + v))
                }
            }
        }
    }
    /// Every question that gets a key, whatever the answer: the same key must always stand for the same two terms,
    /// written out by the plain rules with the context's variables as nodes. So a key that forgets something is found
    /// as soon as two questions differ in it alone.
    pub(super) fn audit_question(&mut self, x: Cl, y: Cl, key: [u64; super::WORDS]) {
        if self.audit_skip() {
            return;
        }
        let c = j();
        c.keys += 1;
        if self.ex.filed() > 500_000 && c.keys % 64 != 0 {
            return;
        }
        // the numbers of written terms live for one era; so do the engine's names for the context's variables, which it
        // forgets when it is asked for the first time in the new one: `audit_eq` does that
        if c.era != self.ex.era {
            self.audit_eq("a question", x, x);
            c.questions.clear();
            c.era = self.ex.era;
        }
        let mut memo = Default::default();
        let (Ok(a), Ok(b)) = (self.plain_force(x, &mut memo), self.plain_force(y, &mut memo)) else { return };
        let old = *c.questions.entry(key).or_insert((a, b));
        // a term that was written before the file had its node keeps the engine's number: then the terms are gone
        // through
        if !letter(old.0, a) || !letter(old.1, b) {
            limit(&format!(
                "AUDIT: one key for two questions: {x:?} {y:?}\n  {} = {}\n  {} = {}",
                self.show(old.0, 9),
                self.show(old.1, 9),
                self.show(a, 9),
                self.show(b, 9)
            ))
        }
    }
}
