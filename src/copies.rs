//! What Lean's kernel asks of the copies it makes for a nested block, beyond their types: their flags and their names
//! (KERNEL.md, step 7). `inductive.rs` checks the copies themselves; they get no name there and no flag that allows a
//! step, so an answer "yes" is sound without these questions. They are asked because Lean refuses what fails them.
use crate::env::Kind;
use crate::heap::{number_of, Node};
use crate::inductive::Block;
use crate::json::{self, Json};
use crate::kernel::*;
use crate::level::LNode;
use crate::name::FileNames;
use std::collections::{BTreeSet, HashMap};
use std::io::{BufRead, Read};
use std::os::unix::fs::FileExt;

/// The first part of every copy's name.
const KEPT: &str = "_nested";

/// A block with copies, for the end of the file.
pub struct Copied {
    /// the names that are declared beside the copies: the block's types, its constructors and `T.rec` of each type
    beside: Vec<NameId>,
    /// `T.rec_1, T.rec_2, ..` of the block: declared when the copies are gone
    later: Vec<NameId>,
    /// for each copy, in order, the type it was made of
    of: Vec<NameId>,
}

/// The file once more, for the names and brackets of a few binders: no node keeps them.
#[derive(Default)]
pub struct Text {
    pub file: Option<std::fs::File>,
    /// the node of each line that writes a term, while a block is judged; None: the lines are numbered as the nodes
    pub lines: Option<Vec<ExprId>>,
    /// so many names have been read
    pub names: usize,
    /// each `let` that stands in two lines, one with `nondep` true and one with false
    pub two_lets: IdSet<ExprId>,
    /// the block in question holds a `let` that its recursors have, too
    pub let_seen: std::cell::Cell<bool>,
    /// its recursors hold a `let` that may have come out of a definition: steps have brought it to light
    pub let_unfolded: std::cell::Cell<bool>,
}
/// Name, brackets, a let's flag.
type Written = (NameId, Option<Json>, Option<Json>);
impl Text {
    /// What the file writes at these binders, which are nodes of the file; None at one that two lines write in two ways.
    /// None for all: the file cannot be read a second time (a pipe).
    fn binders(&self, nodes: &IdSet<ExprId>) -> Option<HashMap<ExprId, Option<Written>>> {
        let names = FileNames::first(self.names);
        // the lines asked for, by their numbers, with the node of each
        let mut asked: Vec<(u32, ExprId)> = match &self.lines {
            None => nodes.iter().map(|&n| (number_of(n) - 1, n)).collect(),
            Some(l) => (0..).zip(l.iter().copied()).filter(|(_, n)| nodes.contains(n)).collect(),
        };
        asked.sort_unstable();
        let (mut from, mut found) = (0, HashMap::new());
        for (i, node) in asked {
            let line;
            (from, line) = self.line_of(i, from)?;
            let Json::Obj(o) = json::parse(line.trim_ascii_end()).ok()? else { return None };
            let (_, Json::Obj(term)) = o.into_iter().find(|(k, _)| k != "ie")? else { return None };
            let of = |k: &str| term.iter().find(|(l, _)| l == k).map(|(_, v)| v.clone());
            // a line without a name is an `mdata` around the binder
            let w = match of("name") {
                Some(Json::Num(n)) => Some((*names.get(n.parse().ok()?)?, of("binderInfo"), of("nondep"))),
                _ => None,
            };
            let first = found.entry(node).or_insert_with(|| w.clone());
            if *first != w {
                *first = None
            }
        }
        Some(found)
    }
    /// The line that writes the expression with this number, and its place in the file. It stands at `from` or behind; the
    /// reader has seen the numbers come one after the other, so halving finds it.
    fn line_of(&self, i: u32, from: u64) -> Option<(u64, Vec<u8>)> {
        let file = self.file.as_ref()?;
        // the first line with an expression that begins at `at` or behind it
        let next = |at: u64| -> Option<(u64, u32, Vec<u8>)> {
            let mut file = Place::new(file, at);
            let (mut at, mut line) = (at, vec![]);
            while file.read_until(b'\n', &mut line).ok()? != 0 {
                if let Some(n) = number_in(&line) {
                    return Some((at, n, line));
                }
                at += line.len() as u64;
                line.clear()
            }
            None
        };
        let (mut low, mut high) = (from, file.metadata().ok()?.len());
        while low < high {
            // the middle is in a line: the next one begins behind the end of it
            let middle = low + (high - low) / 2;
            let mut rest = vec![];
            Place::new(file, middle).read_until(b'\n', &mut rest).ok()?;
            match next(middle + rest.len() as u64) {
                Some((at, n, _)) if n <= i && at < high => low = at,
                _ => high = middle,
            }
        }
        // `low` is at the line, or at one before it that no middle has come behind
        let mut at = low;
        loop {
            let (place, n, line) = next(at)?;
            if n == i {
                return Some((place, line));
            }
            if n > i {
                return None;
            }
            at = place + line.len() as u64
        }
    }
}
/// The number of the expression that this line writes. Lean's exporter has the key first or last in the line, and there it
/// is the line's own: a quote inside a string is written with a backslash, and the bracket at the end closes the whole.
/// Elsewhere the letters `"ie":` can stand in the data of an `mdata` as well, and a key can be written with an escape:
/// such a line is read as the reader reads it.
fn number_in(line: &[u8]) -> Option<u32> {
    let line = line.trim_ascii();
    let of = |d: &[u8]| std::str::from_utf8(d).ok()?.parse().ok();
    if let Some(l) = line.strip_prefix(b"{\"ie\":") {
        let n = l.iter().take_while(|b| b.is_ascii_digit()).count();
        if n != 0 && l.get(n) == Some(&b',') {
            return of(&l[..n]);
        }
    }
    if let Some(l) = line.strip_suffix(b"}") {
        let n = l.iter().rev().take_while(|b| b.is_ascii_digit()).count();
        if n != 0 && l[..l.len() - n].ends_with(b",\"ie\":") {
            return of(&l[l.len() - n..]);
        }
    }
    if !line.contains(&b'\\') && !line.windows(4).any(|w| w == b"\"ie\"") {
        return None;
    }
    let Json::Obj(o) = json::parse(line).ok()? else { return None };
    match o.into_iter().find(|(k, _)| k == "ie")?.1 {
        Json::Num(n) => of(n.as_bytes()),
        _ => None,
    }
}
/// Reads at a place of its own: the reader's place in the file stays.
struct Place<'a> {
    file: &'a std::fs::File,
    at: u64,
    buf: Vec<u8>,
    lo: usize,
    hi: usize,
}
impl Place<'_> {
    fn new(file: &std::fs::File, at: u64) -> Place<'_> {
        // small enough for `memory.rs`, which clears it with stores of its own (`BufReader` has the C library do it)
        Place { file, at, buf: vec![0; 1 << 12], lo: 0, hi: 0 }
    }
}
impl BufRead for Place<'_> {
    fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
        if self.lo == self.hi {
            (self.lo, self.hi) = (0, self.file.read_at(&mut self.buf, self.at)?);
            self.at += self.hi as u64
        }
        Ok(&self.buf[self.lo..self.hi])
    }
    fn consume(&mut self, n: usize) {
        self.lo += n
    }
}
impl Read for Place<'_> {
    fn read(&mut self, to: &mut [u8]) -> std::io::Result<usize> {
        let n = self.fill_buf()?.read(to)?;
        self.consume(n);
        Ok(n)
    }
}

/// The names of binders as part of the terms (`with_marks`).
#[derive(Default)]
pub struct Marks {
    /// for each binder of the file in question a constant that nobody can write and that is never declared
    of: IdMap<ExprId, NameId>,
    all: IdSet<NameId>,
    /// the mark of a binder that the file writes in two ways
    unsure: Option<NameId>,
    done: IdMap<ExprId, ExprId>,
    gone: IdMap<ExprId, ExprId>,
}

impl Kernel {
    /// No type of the block and none of its constructors names, in its type as it is written, a constant whose first
    /// part is `_nested`: these names are kept for copies.
    pub fn kept_names(&self, b: &Block) -> R<()> {
        // nobody has read that word: there is no such name
        let Some(kept) = self.nm.find(0, KEPT) else { return Ok(()) };
        let below = |mut n: NameId| {
            while n != 0 && n != kept {
                n = self.nm.parent(n)
            }
            n != 0
        };
        for e in b.types.iter().map(|t| t.ty).chain(b.ctors.iter().map(|c| c.ty)) {
            if self.mentions(e, below) {
                return reject("an inductive block names a constant whose name is kept for nested types");
            }
        }
        Ok(())
    }

    /// The type of a container's constructor with the levels of an occurrence, simplified on the way as Lean does it: which
    /// occurrences in it are one copy hangs on that. Everywhere else a substitution of levels simplifies nothing.
    pub fn copied_levels(&mut self, e: ExprId, params: &[NameId], ls: LevelsId) -> R<ExprId> {
        self.put_levels(e, params, ls, &mut Default::default())
    }
    /// `done`: terms, levels.
    fn put_levels(&mut self, e: ExprId, ps: &[NameId], ls: LevelsId, done: &mut [IdMap<u32, u32>; 2]) -> R<ExprId> {
        self.guard()?;
        if !self.ex.has_param(e) {
            return Ok(e);
        }
        if let Some(&r) = done[0].get(&e) {
            return Ok(r);
        }
        let r = match self.node(e) {
            Node::Sort(l) => {
                let l = self.put_level(l, ps, ls, &mut done[1])?;
                self.mk_sort(l)
            }
            Node::Const(n, us) => {
                let mut us = self.lv.list(us).to_vec();
                for l in &mut us {
                    *l = self.put_level(*l, ps, ls, &mut done[1])?
                }
                let us = self.lv.mk_list(&us);
                self.mk_const(n, us)
            }
            _ => self.rebuilt(e, |k, c| k.put_levels(c, ps, ls, done))?,
        };
        done[0].insert(e, r);
        Ok(r)
    }
    /// A parameter becomes its value as it is. A part none of whose parts has changed stays as it is written; any other
    /// is made anew and simplified. For Lean a level has changed when it is another object: what is made here is one,
    /// however it is written, and what stands in one line of the file is one. So a level is its number here (`made`).
    fn put_level(&mut self, l: LevelId, ps: &[NameId], ls: LevelsId, done: &mut IdMap<u32, u32>) -> R<LevelId> {
        if !self.lv.has_param(l) {
            return Ok(l);
        }
        self.guard()?;
        if let Some(&r) = done.get(&l) {
            return Ok(r);
        }
        let mut go = |k: &mut Kernel, x: LevelId| k.put_level(x, ps, ls, done);
        let (new, same) = match self.lv.get(l) {
            LNode::Zero => (l, true),
            LNode::Param(p) => match ps.iter().position(|&q| q == p).and_then(|i| self.lv.list(ls).get(i)) {
                Some(&x) => (x, false),
                None => (crate::level::missing(l), false),
            },
            LNode::Succ(a) => {
                let x = go(self, a)?;
                (self.lv.made(LNode::Succ(x)), x == a)
            }
            LNode::Max(a, b) => {
                let (x, y) = (go(self, a)?, go(self, b)?);
                (self.simple_max(x, y), (x, y) == (a, b))
            }
            LNode::IMax(a, b) => {
                let (x, y) = (go(self, a)?, go(self, b)?);
                (self.simple_imax(x, y), (x, y) == (a, b))
            }
        };
        // two lines of the file with one level are two objects, and we have one number for both
        if same && self.lv.twice && self.lv.written(new) != self.lv.written(l) {
            return decline("a level of a nested type's constructor, in a file that writes a level twice");
        }
        let r = if same { l } else { new };
        done.insert(l, r);
        Ok(r)
    }
    /// The first that fits. "The same" is always: as it is written.
    fn simple_max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        let w = |k: &Kernel, l: LevelId| k.lv.written(l);
        let has = |k: &Kernel, m: LevelId, x: LevelId| match k.lv.get(m) {
            LNode::Max(p, q) => w(k, p) == w(k, x) || w(k, q) == w(k, x),
            _ => false,
        };
        let ((base_a, plus_a), (base_b, plus_b)) = (self.below_successors(a), self.below_successors(b));
        if w(self, a) == w(self, b) || b == 0 {
            a
        } else if a == 0 || has(self, b, a) {
            b
        } else if has(self, a, b) {
            a
        } else if w(self, base_a) == w(self, base_b) {
            if plus_a > plus_b { a } else { b }
        } else {
            self.lv.made(LNode::Max(a, b))
        }
    }
    fn simple_imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if self.never_zero_as_written(b) {
            self.simple_max(a, b)
        } else if a == 0 || b == 0 || self.lv.get(a) == LNode::Succ(0) {
            b
        } else if self.lv.written(a) == self.lv.written(b) {
            a
        } else {
            self.lv.made(LNode::IMax(a, b))
        }
    }
    fn below_successors(&self, mut l: LevelId) -> (LevelId, u32) {
        let mut n = 0;
        while let LNode::Succ(a) = self.lv.get(l) {
            (l, n) = (a, n + 1)
        }
        (l, n)
    }
    fn never_zero_as_written(&self, l: LevelId) -> bool {
        let (mut todo, mut seen) = (vec![l], IdSet::default());
        while let Some(l) = todo.pop() {
            if seen.insert(l) {
                match self.lv.get(l) {
                    LNode::Zero | LNode::Param(_) => {}
                    LNode::Succ(_) => return true,
                    LNode::Max(a, b) => todo.extend([a, b]),
                    LNode::IMax(_, b) => todo.push(b),
                }
            }
        }
        false
    }
    /// The term with one number for all levels that are written alike.
    pub fn levels_as_written(&mut self, e: ExprId, done: &mut IdMap<ExprId, ExprId>) -> R<ExprId> {
        self.guard()?;
        if self.lv.all_as_read() {
            return Ok(e);
        }
        if let Some(&r) = done.get(&e) {
            return Ok(r);
        }
        let r = match self.node(e) {
            Node::Sort(l) => {
                let l = self.lv.written(l);
                self.mk_sort(l)
            }
            Node::Const(n, us) => {
                let us: Vec<LevelId> = self.lv.list(us).iter().map(|&l| self.lv.written(l)).collect();
                let us = self.lv.mk_list(&us);
                self.mk_const(n, us)
            }
            _ => self.rebuilt(e, |k, c| k.levels_as_written(c, done))?,
        };
        done.insert(e, r);
        Ok(r)
    }

    /// The node with `f` of its children; the node itself when none has changed.
    pub fn rebuilt(&mut self, e: ExprId, mut f: impl FnMut(&mut Kernel, ExprId) -> R<ExprId>) -> R<ExprId> {
        let mut end = Ok(());
        let r = self.map_children(e, |k, c, _| {
            if end.is_err() {
                return c;
            }
            f(k, c).unwrap_or_else(|stop| {
                end = Err(stop);
                c
            })
        });
        end.map(|()| r)
    }

    /// Marks for the binders in these types and all that stands in them, one for each way to write a binder.
    pub fn marks(&mut self, types: Vec<ExprId>) -> R<Marks> {
        let (mut todo, mut seen, mut binders) = (types, IdSet::default(), IdSet::default());
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            let n = self.node(e);
            if matches!(n, Node::Lam(..) | Node::Pi(..) | Node::Let(..)) {
                binders.insert(e);
            }
            match n {
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => todo.extend([a, b]),
                Node::Let(a, v, b) => todo.extend([a, v, b]),
                Node::Proj(_, _, x) => todo.push(x),
                _ => {}
            }
        }
        let Some(written) = self.text.binders(&binders) else {
            return decline("the names of the binders in a nested type cannot be read");
        };
        let mut marks: Vec<(Option<Written>, NameId)> = vec![];
        let mut m = Marks::default();
        for (e, w) in written {
            let mark = match marks.iter().find(|(x, _)| *x == w) {
                Some(&(_, mark)) => mark,
                None => {
                    let mark = self.nm.unwritten();
                    if w.is_none() {
                        m.unsure = Some(mark)
                    }
                    marks.push((w, mark));
                    m.all.insert(mark);
                    mark
                }
            };
            m.of.insert(e, mark);
        }
        Ok(m)
    }
    /// A constructor's type of the file with the marks: `fun x : A => b` becomes `fun _ : (mark A) => b` everywhere but at
    /// the binders of the constructor itself, which are in no occurrence. Terms are then the same when they are for Lean.
    /// Such a term is only compared, taken apart and put together; `without_marks` comes before every other question.
    pub fn with_marks(&mut self, m: &mut Marks, ty: ExprId, num_params: usize) -> R<ExprId> {
        let (mut domains, mut end) = (vec![], ty);
        while let Node::Pi(a, b) = self.node(end) {
            let a = if domains.len() < num_params { a } else { self.mark_binders(m, a)? };
            domains.push(a);
            end = b
        }
        let end = self.mark_binders(m, end)?;
        Ok(domains.into_iter().rev().fold(end, |b, a| self.mk_pi(a, b)))
    }
    fn mark_binders(&mut self, m: &mut Marks, e: ExprId) -> R<ExprId> {
        self.guard()?;
        if let Some(&r) = m.done.get(&e) {
            return Ok(r);
        }
        let mut r = self.rebuilt(e, |k, c| k.mark_binders(m, c))?;
        if let Some(&mark) = m.of.get(&e) {
            let none = self.lv.mk_list(&[]);
            let mark = self.mk_const(mark, none);
            r = match self.node(r) {
                Node::Lam(a, b) => {
                    let a = self.mk_app(mark, a);
                    self.mk_lam(a, b)
                }
                Node::Pi(a, b) => {
                    let a = self.mk_app(mark, a);
                    self.mk_pi(a, b)
                }
                Node::Let(a, v, b) => {
                    let a = self.mk_app(mark, a);
                    self.mk_let(a, v, b)
                }
                _ => return decline("internal: a mark at no binder"),
            }
        }
        m.done.insert(e, r);
        Ok(r)
    }
    /// The term holds a binder that the file writes in two ways.
    pub fn unsure(&self, m: &Marks, e: ExprId) -> bool {
        m.unsure.is_some_and(|u| self.mentions(e, |n| n == u))
    }
    pub fn without_marks(&mut self, m: &mut Marks, e: ExprId) -> R<ExprId> {
        self.guard()?;
        if let Some(&r) = m.gone.get(&e) {
            return Ok(r);
        }
        let r = match self.node(e) {
            Node::App(f, a) if matches!(self.node(f), Node::Const(n, _) if m.all.contains(&n)) => self.without_marks(m, a)?,
            _ => self.rebuilt(e, |k, c| k.without_marks(m, c))?,
        };
        m.gone.insert(e, r);
        Ok(r)
    }

    /// Notes a `let` in these terms.
    pub fn note_lets(&self, terms: &[ExprId]) {
        for &e in terms {
            self.mentions(e, |_| false);
        }
    }
    pub fn holds_let(&self, e: ExprId) -> bool {
        let before = self.text.let_seen.replace(false);
        self.note_lets(&[e]);
        self.text.let_seen.replace(before)
    }
    /// A recursor holds the `let`s of the block's own types and of its containers', and for Lean `nondep` is a letter of
    /// it, in every format. Ours are made without it. When all of them say the same Lean's have that, too. One that
    /// steps have brought to light may have come out of any constant that these terms name, or that one names.
    pub fn flags_of_lets(&self, b: &Block, containers: Vec<NameId>) -> R<()> {
        let mut todo: Vec<ExprId> = b.types.iter().map(|t| t.ty).chain(b.ctors.iter().map(|c| c.ty)).collect();
        for r in &b.recs {
            todo.push(r.ty);
            todo.extend(r.rules.iter().map(|r| r.rhs))
        }
        let unfolded = self.text.let_unfolded.get();
        for c in containers {
            let ctors = self.env.induct(c).map_or(&[][..], |i| &i.ctors);
            todo.extend([c].iter().chain(ctors).filter_map(|&n| self.env.get(n)).map(|d| d.ty))
        }
        let (mut seen, mut said) = (IdSet::default(), None);
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.node(e) {
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => todo.extend([a, b]),
                Node::Let(a, v, b) => {
                    let flag = crate::heap::nd(e).flags & crate::heap::F_NONDEP;
                    if *said.get_or_insert(flag) != flag || self.text.two_lets.contains(&e) {
                        return decline("a `let` and a `have` in an inductive type");
                    }
                    todo.extend([a, v, b])
                }
                Node::Proj(_, _, x) => todo.push(x),
                // (the recursors there are those that we have made)
                Node::Const(n, _) if unfolded && !b.recs.iter().any(|r| r.name == n) => match self.env.get(n).map(|d| &d.kind) {
                    Some(Kind::Def { value, .. }) => todo.push(*value),
                    Some(Kind::Rec(r)) => todo.extend(r.rules.iter().map(|r| r.rhs)),
                    _ => {}
                },
                _ => {}
            }
        }
        Ok(())
    }

    /// The flags a copy brings from the type it was made of must go with the block's own. (A block with copies never has
    /// K itself.)
    pub fn copied_flags(&self, of: &[NameId], is_impredicative: bool) -> R<()> {
        for &c in of {
            let Some(i) = self.env.induct(c) else { return reject("a nested type is not declared") };
            if i.flags.has_projections && is_impredicative {
                return reject("a nested type with projections in an impredicative block");
            }
            if i.flags.is_k {
                return reject("a nested type with K");
            }
        }
        Ok(())
    }

    /// The copy of X's constructor `X.c` is called `X'.c`. Without X in front it keeps its name, and that is declared.
    /// The other questions about names wait for the end of the file.
    pub fn copied_names(&mut self, b: &Block, of: Vec<NameId>) -> R<()> {
        if of.is_empty() {
            return Ok(());
        }
        for &c in &of {
            for x in self.env.induct(c).map_or(vec![], |i| i.ctors.clone()) {
                if self.replace_front(x, c, c).is_none() {
                    return reject("a constructor of a nested type is not named after its type");
                }
            }
        }
        let recs: Vec<NameId> = b.types.iter().map(|t| self.nm.str(t.name, "rec")).collect();
        let later = b.recs.iter().map(|r| r.name).filter(|n| !recs.contains(n)).collect();
        let beside = b.types.iter().map(|t| t.name).chain(b.ctors.iter().map(|c| c.name)).chain(recs).collect();
        self.env.copied.push(Copied { beside, later, of });
        Ok(())
    }

    /// `n` with `to` in place of `from`, with which it must begin.
    fn replace_front(&mut self, n: NameId, from: NameId, to: NameId) -> Option<NameId> {
        let (mut n, mut parts) = (n, vec![]);
        while n != from {
            if n == 0 {
                return None;
            }
            parts.push(n);
            n = self.nm.parent(n)
        }
        Some(parts.into_iter().rev().fold(to, |p, x| {
            let (num, last) = (self.nm.is_num(x), self.last(x));
            if num { self.nm.num(p, &last) } else { self.nm.str(p, &last) }
        }))
    }

    /// The copy of `X.Y` with this number is `_nested.X.Y_1`, that of `X.3` is `_nested.X.3._1`.
    fn copy_name(&mut self, of: NameId, number: u64) -> NameId {
        let kept = self.nm.str(0, KEPT);
        let n = self.replace_front(of, 0, kept).unwrap_or(kept);
        if self.nm.is_num(n) {
            return self.nm.str(n, &format!("_{number}"));
        }
        let last = self.last(n);
        self.nm.str(self.nm.parent(n), &format!("{last}_{number}"))
    }
    /// The text of a name's last part.
    fn last(&self, n: NameId) -> String {
        String::from_utf8(self.nm.text(n).to_vec()).expect("names are UTF-8")
    }

    /// The names of all copies, when the whole file is read. Lean numbers them through a block and passes over a number
    /// whose type is declared already; then types, constructors and recursors must be new. What is declared at that
    /// moment beside what the block needs depends on Lean's own order, not on the file's. So: a clash inside the block
    /// is an error, unless a number may be passed over; a clash with any other declaration of the file gets no answer.
    pub fn names_of_copies(&mut self) -> R<()> {
        let mut open = false;
        for b in std::mem::take(&mut self.env.copied) {
            // the names in use, with the lowest number a copy can have that uses it; 0: the block's own. A later copy has
            // a higher number
            let mut used: IdMap<NameId, u64> = b.beside.iter().map(|&n| (n, 0)).collect();
            let block: IdSet<NameId> = b.beside.iter().chain(&b.later).copied().collect();
            let (mut clash, mut passed) = (false, false);
            // the numbers the copy before this one can have
            let mut before = BTreeSet::from([0]);
            for &of in &b.of {
                let mut numbers = BTreeSet::new();
                for n in before {
                    let mut k = n + 1;
                    while numbers.insert(k) {
                        let t = self.copy_name(of, k);
                        if block.contains(&t) || self.env.get(t).is_none() {
                            break;
                        }
                        passed = true;
                        k += 1
                    }
                }
                let ctors = self.env.induct(of).map_or(vec![], |i| i.ctors.clone());
                let mut new = vec![];
                for &k in &numbers {
                    let t = self.copy_name(of, k);
                    new.push((t, k));
                    let rec = self.nm.str(t, "rec");
                    let ctors = ctors.iter().filter_map(|&c| self.replace_front(c, of, t));
                    for n in ctors.chain([rec]).collect::<Vec<_>>() {
                        open |= !block.contains(&n) && self.env.get(n).is_some();
                        new.push((n, k))
                    }
                }
                clash |= new.iter().any(|(n, k)| used.get(n).is_some_and(|low| low < k));
                for (n, k) in new {
                    used.entry(n).and_modify(|low| *low = k.min(*low)).or_insert(k);
                }
                before = numbers
            }
            if clash && !passed {
                return reject("two of a nested block's names are the same");
            }
            open |= clash
        }
        if open {
            return decline("a name that a nested block needs for a copy is declared elsewhere");
        }
        Ok(())
    }
}
