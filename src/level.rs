//! Universe levels: interned, compared completely.
use crate::kernel::*;
use std::hash::BuildHasherDefault;

type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<LevelHasher>>;
type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<LevelHasher>>;
/// Keys are a few ids: one multiplication a word. (An export can make keys clash; that costs time and changes no
/// answer.)
#[derive(Default, Clone, Copy)]
pub struct LevelHasher(u64);
impl std::hash::Hasher for LevelHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 29
    }
    #[inline]
    fn write(&mut self, b: &[u8]) {
        for c in b.chunks(8) {
            let mut w = [0; 8];
            w[..c.len()].copy_from_slice(c);
            self.write_u64(u64::from_le_bytes(w));
        }
    }
    #[inline]
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x as u64)
    }
    #[inline]
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64)
    }
    #[inline]
    fn write_isize(&mut self, x: isize) {
        self.write_u64(x as u64)
    }
    #[inline]
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(23) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
}
/// Levels, lists and substitutions have numbers below this: others pack such a number with six bits more into 32
/// (engine_inst.rs).
const IDS_MAX: usize = 1 << 26;
const NONE: u32 = u32::MAX;
/// A direct-mapped memo from two ids to one. The whole key is kept; key 0 never occurs (s = 0 is answered before).
struct Memo2<const BITS: u32>(Box<[(u64, u32)]>);
impl<const BITS: u32> Memo2<BITS> {
    /// `--cfg tiny`: entries push each other out all the time
    const B: u32 = if cfg!(tiny) { 2 } else { BITS };
    fn new() -> Self {
        Memo2(vec![(0, 0); 1 << Self::B].into_boxed_slice())
    }
    #[inline(always)]
    fn at(a: u32, s: u32) -> (usize, u64) {
        let k = (s as u64) << 32 | a as u64;
        ((k.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - Self::B)) as usize, k)
    }
    #[inline(always)]
    fn get(&self, a: u32, s: u32) -> Option<u32> {
        let (i, k) = Self::at(a, s);
        let e = unsafe { self.0.get_unchecked(i) }; // i has B bits
        if e.0 == k {
            Some(e.1)
        } else {
            None
        }
    }
    #[inline(always)]
    fn put(&mut self, a: u32, s: u32, r: u32) {
        let (i, k) = Self::at(a, s);
        self.0[i] = (k, r);
    }
}
/// A set of ids that knows where equal content already has one: open addressing, id + 1 in each slot, at most half
/// full.
struct Index(Vec<u32>);
impl Index {
    /// The id for which `same` says yes, or the place for a new one.
    #[inline(always)]
    fn find(&self, h: u64, same: impl Fn(u32) -> bool) -> Result<u32, usize> {
        let mask = self.0.len() - 1;
        let mut i = h as usize & mask;
        loop {
            let e = self.0[i];
            if e == 0 {
                return Err(i);
            }
            if same(e - 1) {
                return Ok(e - 1);
            }
            i = (i + 1) & mask;
        }
    }
    /// Put id at `slot`; `n` ids are in then. `hash` for the case that the table grows.
    fn put(&mut self, slot: usize, id: u32, n: usize, hash: impl Fn(u32) -> u64) {
        self.0[slot] = id + 1;
        if n * 2 <= self.0.len() {
            return;
        }
        let mask = self.0.len() * 2 - 1;
        let old = std::mem::replace(&mut self.0, vec![0; mask + 1]);
        for e in old {
            if e == 0 {
                continue;
            }
            let mut i = hash(e - 1) as usize & mask;
            while self.0[i] != 0 {
                i = (i + 1) & mask
            }
            self.0[i] = e;
        }
    }
}
#[inline(always)]
fn crc(h: u64, x: u64) -> u64 {
    unsafe { std::arch::x86_64::_mm_crc32_u64(h, x) }
}
#[inline(always)]
fn hash_node(n: LNode) -> u64 {
    let (t, a, b) = match n {
        LNode::Zero => (0, 0, 0),
        LNode::Succ(a) => (1, a, 0),
        LNode::Max(a, b) => (2, a, b),
        LNode::IMax(a, b) => (3, a, b),
        LNode::Param(p) => (4, p, 0),
    };
    crc(t, a as u64 | (b as u64) << 32)
}
#[inline(always)]
fn hash_list(ls: &[LevelId]) -> u64 {
    ls.iter().fold(ls.len() as u64, |h, &x| crc(h, x as u64))
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LNode {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
}

/// Room for `collect_atoms` to work in.
#[derive(Default)]
struct Room {
    a: Vec<(NameId, u32)>,
    b: Vec<(NameId, u32)>,
    seen: Vec<(LevelId, u32)>,
    stack: Vec<(LevelId, u32)>,
}

pub struct Levels {
    nodes: Vec<LNode>,
    table: Index,
    has_param: Vec<bool>,
    has_imax: Vec<bool>,
    /// l = base + off, with the greatest off: what stands below all `Succ`
    plus: Vec<(LevelId, u32)>,
    /// the normal form (`canon`); NONE: not made yet
    canon: Vec<LevelId>,
    lists: Vec<(u32, u32)>, // begin and length in `pool`
    pool: Vec<LevelId>,
    list_table: Index,
    list_has_param: Vec<bool>,
    one: LevelId,
    resolved: HashMap<LevelId, LevelId>,
    leq_cache: HashMap<(LevelId, LevelId), bool>,
    eq_cache: HashMap<(LevelId, LevelId), bool>,
    params: Vec<Vec<NameId>>, // parameter lists; 0: the empty one
    params_table: HashMap<Vec<NameId>, u32>,
    subs: Vec<(u32, LevelsId)>, // substitutions; 0: the identity
    subs_table: HashMap<(u32, LevelsId), u32>,
    /// in front of `subs_table`, by (list + 1, params); `sub_level`, `sub_list` by (level or list, substitution)
    sub_memo: Memo2<14>,
    level_memo: Memo2<16>,
    list_memo: Memo2<16>,
    room: Room,
}

#[allow(unused_variables)]
impl Levels {
    /// The normal form of l: a level of the same value whatever the parameters are, so l and m are equal if `canon(l)
    /// == canon(m)`. Different ones say nothing: `eq` decides.
    /// The form: a constant, or `max(e1, max(e2, ..))` with e = base + off, bases in ascending order of their numbers,
    /// each base once. A base is 0 (its e is a constant, left out when another off is as large), a parameter, or an
    /// `imax a b` in normal forms where b may be 0 and may be not.
    #[inline(always)]
    pub fn canon(&mut self, l: LevelId) -> LevelId {
        let c = self.canon[l as usize];
        if c != NONE {
            c
        } else {
            self.canon_slow(l)
        }
    }
    #[inline(never)]
    fn canon_slow(&mut self, l: LevelId) -> LevelId {
        let r = match self.get(l) {
            LNode::Zero | LNode::Param(_) => l,
            LNode::Succ(a) => {
                // max(e, f) + 1 = max(e + 1, f + 1)
                let mut parts = Vec::new();
                let a = self.canon(a);
                if !matches!(self.get(a), LNode::Max(..)) {
                    self.mk(LNode::Succ(a))
                } else {
                    self.parts(a, &mut parts);
                    for e in &mut parts {
                        *e = self.mk(LNode::Succ(*e))
                    }
                    self.join(&parts)
                }
            }
            LNode::Max(a, b) => {
                let (a, b) = (self.canon(a), self.canon(b));
                self.canon_max(a, b)
            }
            LNode::IMax(a, b) => {
                let (a, b) = (self.canon(a), self.canon(b));
                // imax a 0 = 0. imax 0 b = imax 1 b = imax b b = b, whether b is 0 or not
                if b == 0 || a == 0 || a == self.one || a == b {
                    b
                }
                // a part of b is a successor: b is never 0
                else if self.at_least_one(b) {
                    self.canon_max(a, b)
                } else {
                    self.mk(LNode::IMax(a, b))
                }
            }
        };
        // `leq` does not ask for normal forms
        #[cfg(audit)]
        if !self.leq(l, r) || !self.leq(r, l) {
            crate::heap::limit("AUDIT: the normal form of a level is another level")
        }
        self.canon[l as usize] = r;
        self.canon[r as usize] = r;
        r
    }
    /// Whether some part of a normal form is e + 1. No: nothing is said.
    fn at_least_one(&self, mut l: LevelId) -> bool {
        loop {
            match self.get(l) {
                LNode::Max(a, b) => {
                    if self.plus[a as usize].1 > 0 {
                        return true;
                    }
                    l = b
                }
                _ => return self.plus[l as usize].1 > 0,
            }
        }
    }
    fn parts(&self, mut l: LevelId, to: &mut Vec<LevelId>) {
        while let LNode::Max(a, b) = self.get(l) {
            to.push(a);
            l = b
        }
        to.push(l);
    }
    /// The parts of a normal form put together again.
    fn join(&mut self, parts: &[LevelId]) -> LevelId {
        let (&last, rest) = parts.split_last().unwrap();
        rest.iter().rev().fold(last, |r, &e| self.mk(LNode::Max(e, r)))
    }
    fn canon_max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if a == b || b == 0 {
            return a;
        }
        if a == 0 {
            return b;
        }
        let (mut x, mut y, mut z) = (Vec::new(), Vec::new(), Vec::new());
        self.parts(a, &mut x);
        self.parts(b, &mut y);
        let (mut i, mut j, mut top) = (0, 0, 0);
        while i < x.len() || j < y.len() {
            let (e, f) = (x.get(i).map(|&e| self.plus[e as usize]), y.get(j).map(|&f| self.plus[f as usize]));
            let left = match (e, f) {
                (Some(e), Some(f)) if e.0 == f.0 => {
                    let l = e.1 >= f.1;
                    i += 1;
                    j += 1;
                    z.push(if l { x[i - 1] } else { y[j - 1] });
                    continue;
                }
                (Some(e), Some(f)) => e.0 < f.0,
                (e, _) => e.is_some(),
            };
            if left {
                z.push(x[i]);
                i += 1
            } else {
                z.push(y[j]);
                j += 1
            }
        }
        for &e in &z {
            let (b, k) = self.plus[e as usize];
            if b != 0 {
                top = top.max(k)
            }
        }
        // a constant is the first part, because 0 is the smallest number; the others are at least their off
        if z.len() > 1 {
            let (b, k) = self.plus[z[0] as usize];
            if b == 0 && k <= top {
                z.remove(0);
            }
        }
        self.join(&z)
    }
    /// Id 0 is `Zero`; list id 0 is the empty list.
    pub fn new() -> Levels {
        let mut lv = Levels {
            nodes: Vec::new(),
            table: Index(vec![0; 1 << 10]),
            has_param: Vec::new(),
            has_imax: Vec::new(),
            plus: Vec::new(),
            canon: Vec::new(),
            lists: Vec::new(),
            pool: Vec::new(),
            list_table: Index(vec![0; 1 << 10]),
            list_has_param: Vec::new(),
            one: 0,
            resolved: HashMap::default(),
            leq_cache: HashMap::default(),
            eq_cache: HashMap::default(),
            params: vec![vec![]],
            params_table: HashMap::from_iter([(vec![], 0)]),
            subs: vec![(0, 0)],
            subs_table: HashMap::default(),
            sub_memo: Memo2::new(),
            level_memo: Memo2::new(),
            list_memo: Memo2::new(),
            room: Room::default(),
        };
        let z = lv.mk(LNode::Zero);
        debug_assert_eq!(z, 0);
        lv.one = lv.mk(LNode::Succ(z));
        let empty = lv.mk_list(&[]);
        debug_assert_eq!(empty, 0);
        lv
    }

    /// Interns the node as it is (no simplification), so that ids are equal iff the levels are syntactically equal.
    pub fn mk(&mut self, n: LNode) -> LevelId {
        let nodes = &self.nodes;
        let slot = match self.table.find(hash_node(n), |i| nodes[i as usize] == n) {
            Ok(id) => return id,
            Err(slot) => slot,
        };
        let id = self.nodes.len() as LevelId;
        if self.nodes.len() >= IDS_MAX {
            crate::heap::limit("too many levels")
        }
        let hp = match n {
            LNode::Zero => false,
            LNode::Param(_) => true,
            LNode::Succ(a) => self.has_param[a as usize],
            LNode::Max(a, b) | LNode::IMax(a, b) => self.has_param[a as usize] || self.has_param[b as usize],
        };
        let hi = match n {
            LNode::Zero | LNode::Param(_) => false,
            LNode::Succ(a) => self.has_imax[a as usize],
            LNode::Max(a, b) => self.has_imax[a as usize] || self.has_imax[b as usize],
            LNode::IMax(_, _) => true,
        };
        self.nodes.push(n);
        self.has_param.push(hp);
        self.has_imax.push(hi);
        self.plus.push(match n {
            LNode::Succ(a) => {
                let (b, k) = self.plus[a as usize];
                (b, k + 1)
            }
            _ => (id, 0),
        });
        self.canon.push(NONE);
        let nodes = &self.nodes;
        self.table.put(slot, id, nodes.len(), |i| hash_node(nodes[i as usize]));
        id
    }

    pub fn get(&self, l: LevelId) -> LNode {
        self.nodes[l as usize]
    }

    pub fn mk_list(&mut self, ls: &[LevelId]) -> LevelsId {
        let (lists, pool) = (&self.lists, &self.pool);
        let at = |i: u32| {
            let (o, n) = lists[i as usize];
            &pool[o as usize..(o + n) as usize]
        };
        let slot = match self.list_table.find(hash_list(ls), |i| at(i) == ls) {
            Ok(id) => return id,
            Err(slot) => slot,
        };
        let id = self.lists.len() as LevelsId;
        if self.lists.len() >= IDS_MAX {
            crate::heap::limit("too many lists of levels")
        }
        let hp = ls.iter().any(|&l| self.has_param[l as usize]);
        if self.pool.len() + ls.len() > u32::MAX as usize {
            crate::heap::limit("too many levels")
        }
        self.lists.push((self.pool.len() as u32, ls.len() as u32));
        self.pool.extend_from_slice(ls);
        self.list_has_param.push(hp);
        let (lists, pool) = (&self.lists, &self.pool);
        self.list_table.put(slot, id, lists.len(), |i| {
            let (o, n) = lists[i as usize];
            hash_list(&pool[o as usize..(o + n) as usize])
        });
        id
    }

    #[inline(always)]
    pub fn list(&self, l: LevelsId) -> &[LevelId] {
        let (o, n) = self.lists[l as usize];
        &self.pool[o as usize..(o + n) as usize]
    }

    #[inline(always)]
    pub fn has_param(&self, l: LevelId) -> bool {
        self.has_param[l as usize]
    }

    #[inline(always)]
    pub fn list_has_param(&self, l: LevelsId) -> bool {
        self.list_has_param[l as usize]
    }

    /// The number of a list of parameter names.
    pub fn params_id(&mut self, ps: &[NameId]) -> u32 {
        if let Some(&i) = self.params_table.get(ps) {
            return i;
        }
        let i = self.params.len() as u32;
        self.params.push(ps.to_vec());
        self.params_table.insert(ps.to_vec(), i);
        i
    }
    pub fn params(&self, up: u32) -> &[NameId] {
        &self.params[up as usize]
    }
    /// The substitution "the parameters of list `up` become the levels `ls`": 0 when that changes nothing. The caller
    /// has checked that both have the same length (condition 13).
    pub fn sub(&mut self, up: u32, ls: LevelsId) -> u32 {
        debug_assert_eq!(self.params[up as usize].len(), self.list(ls).len());
        if ls == 0 {
            return 0;
        } // no parameters
        if let Some(i) = self.sub_memo.get(up, ls) {
            return i;
        }
        let i = self.sub_slow(up, ls);
        self.sub_memo.put(up, ls, i);
        i
    }
    fn sub_slow(&mut self, up: u32, ls: LevelsId) -> u32 {
        if let Some(&i) = self.subs_table.get(&(up, ls)) {
            return i;
        }
        let same = self.params[up as usize]
            .iter()
            .zip(self.list(ls))
            .all(|(&p, &l)| self.nodes[l as usize] == LNode::Param(p));
        let i = if same {
            0
        } else {
            // the engine's memo of instantiations packs this number into 26 bits (engine_inst.rs, e_go)
            if self.subs.len() >= 1 << 26 {
                crate::heap::limit("too many level substitutions")
            }
            self.subs.push((up, ls));
            self.subs.len() as u32 - 1
        };
        self.subs_table.insert((up, ls), i);
        i
    }
    pub fn sub_parts(&self, s: u32) -> (Vec<NameId>, LevelsId) {
        let (up, ls) = self.subs[s as usize];
        (self.params[up as usize].clone(), ls)
    }
    /// A level, a list, under a substitution.
    #[inline(always)]
    pub fn sub_level(&mut self, l: LevelId, s: u32) -> LevelId {
        if s == 0 || !self.has_param(l) {
            return l;
        }
        if let Some(r) = self.level_memo.get(l, s) {
            return r;
        }
        self.sub_level_slow(l, s)
    }
    #[inline(never)]
    fn sub_level_slow(&mut self, l: LevelId, s: u32) -> LevelId {
        let mut fuel = 256;
        if let Some(r) = self.sub_go(l, s, &mut fuel) {
            return r;
        }
        // a large level that shares its parts: with a memo that forgets nothing
        let (up, ls) = self.subs[s as usize];
        let ps = std::mem::take(&mut self.params[up as usize]);
        let r = self.subst(l, &ps, ls);
        self.params[up as usize] = ps;
        self.level_memo.put(l, s, r);
        r
    }
    /// `subst` with the direct-mapped memo and without an allocation. None: more than `fuel` parts looked at.
    fn sub_go(&mut self, l: LevelId, s: u32, fuel: &mut u32) -> Option<LevelId> {
        if !self.has_param(l) {
            return Some(l);
        }
        if let Some(r) = self.level_memo.get(l, s) {
            return Some(r);
        }
        if *fuel == 0 {
            return None;
        }
        *fuel -= 1;
        let r = match self.get(l) {
            LNode::Zero => l,
            LNode::Param(p) => {
                let (up, ls) = self.subs[s as usize];
                match self.params[up as usize].iter().position(|&q| q == p) {
                    Some(i) => self.list(ls).get(i).copied().unwrap_or(l),
                    None => l,
                }
            }
            LNode::Succ(a) => {
                let a = self.sub_go(a, s, fuel)?;
                self.mk(LNode::Succ(a))
            }
            LNode::Max(a, b) => {
                let a = self.sub_go(a, s, fuel)?;
                let b = self.sub_go(b, s, fuel)?;
                self.mk(LNode::Max(a, b))
            }
            LNode::IMax(a, b) => {
                let a = self.sub_go(a, s, fuel)?;
                let b = self.sub_go(b, s, fuel)?;
                self.mk(LNode::IMax(a, b))
            }
        };
        self.level_memo.put(l, s, r);
        Some(r)
    }
    #[inline(always)]
    pub fn sub_list(&mut self, l: LevelsId, s: u32) -> LevelsId {
        if s == 0 || !self.list_has_param(l) {
            return l;
        }
        if let Some(r) = self.list_memo.get(l, s) {
            return r;
        }
        self.sub_list_slow(l, s)
    }
    /// `sub_list` for a list with parameters and s != 0: the memo asked in place.
    #[inline(always)]
    pub fn sub_list_known(&mut self, l: LevelsId, s: u32) -> LevelsId {
        if let Some(r) = self.list_memo.get(l, s) {
            return r;
        }
        self.sub_list_slow(l, s)
    }
    #[inline(never)]
    fn sub_list_slow(&mut self, l: LevelsId, s: u32) -> LevelsId {
        let n = self.list(l).len();
        let mut few = [0u32; 8];
        let mut many = vec![0u32; if n > 8 { n } else { 0 }]; // no allocation when it is empty
        for i in 0..n {
            let x = self.list(l)[i];
            let y = self.sub_level(x, s);
            if n > 8 {
                many[i] = y
            } else {
                few[i] = y
            }
        }
        let r = self.mk_list(if n > 8 { &many } else { &few[..n] });
        self.list_memo.put(l, s, r);
        r
    }

    /// Every parameter in `l` is one of `ps`.
    pub fn params_within(&self, l: LevelId, ps: &[NameId]) -> bool {
        if !self.has_param(l) {
            return true;
        }
        let mut seen: HashSet<LevelId> = HashSet::default();
        let mut stack = vec![l];
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.get(x) {
                LNode::Zero => {}
                LNode::Param(p) => {
                    if !ps.contains(&p) {
                        return false;
                    }
                }
                LNode::Succ(a) => stack.push(a),
                LNode::Max(a, b) | LNode::IMax(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
            }
        }
        true
    }

    /// Put `ls[i]` for the parameter `ps[i]`; the lengths are equal (the caller checked). No simplification.
    pub fn subst(&mut self, l: LevelId, ps: &[NameId], ls: LevelsId) -> LevelId {
        if ps.is_empty() || !self.has_param(l) {
            return l;
        }
        let ls_vec = self.list(ls).to_vec();
        let mut memo: HashMap<LevelId, LevelId> = HashMap::default();
        self.subst_go(l, ps, &ls_vec, &mut memo)
    }

    fn subst_go(&mut self, l: LevelId, ps: &[NameId], ls: &[LevelId], memo: &mut HashMap<LevelId, LevelId>) -> LevelId {
        if !self.has_param(l) {
            return l;
        }
        if let Some(&r) = memo.get(&l) {
            return r;
        }
        let r = match self.get(l) {
            LNode::Zero => l,
            LNode::Param(p) => match ps.iter().position(|&q| q == p) {
                Some(i) => ls.get(i).copied().unwrap_or(l),
                None => l,
            },
            LNode::Succ(a) => {
                let a = self.subst_go(a, ps, ls, memo);
                self.mk(LNode::Succ(a))
            }
            LNode::Max(a, b) => {
                let a = self.subst_go(a, ps, ls, memo);
                let b = self.subst_go(b, ps, ls, memo);
                self.mk(LNode::Max(a, b))
            }
            LNode::IMax(a, b) => {
                let a = self.subst_go(a, ps, ls, memo);
                let b = self.subst_go(b, ps, ls, memo);
                self.mk(LNode::IMax(a, b))
            }
        };
        memo.insert(l, r);
        r
    }

    pub fn subst_list(&mut self, l: LevelsId, ps: &[NameId], ls: LevelsId) -> LevelsId {
        if l == 0 || ps.is_empty() || !self.list_has_param(l) {
            return l;
        }
        let ls_vec = self.list(ls).to_vec();
        let xs = self.list(l).to_vec();
        let mut memo: HashMap<LevelId, LevelId> = HashMap::default();
        let out: Vec<LevelId> = xs.iter().map(|&x| self.subst_go(x, ps, &ls_vec, &mut memo)).collect();
        self.mk_list(&out)
    }

    /// Simplify a level under the decisions we can make now: max with 0, imax with 0 or a surely nonzero
    /// right side, imax with 0 on the left, and equal arguments of max/imax. Semantically equal to `l`.
    fn resolve(&mut self, l: LevelId) -> LevelId {
        if let Some(&r) = self.resolved.get(&l) {
            return r;
        }
        let r = match self.get(l) {
            LNode::Zero | LNode::Param(_) => l,
            LNode::Succ(a) => {
                let a = self.resolve(a);
                self.mk(LNode::Succ(a))
            }
            LNode::Max(a, b) => {
                let a = self.resolve(a);
                let b = self.resolve(b);
                if a == 0 {
                    b
                } else if b == 0 || a == b {
                    a
                } else {
                    self.mk(LNode::Max(a, b))
                }
            }
            LNode::IMax(a, b) => {
                let a = self.resolve(a);
                let b = self.resolve(b);
                if b == 0 {
                    0
                } else if a == 0 {
                    b
                } else if a == b {
                    a
                } else if self.is_zero(b) {
                    0
                } else if self.is_never_zero(b) {
                    self.mk(LNode::Max(a, b))
                } else {
                    self.mk(LNode::IMax(a, b))
                }
            }
        };
        self.resolved.insert(l, r);
        r
    }

    /// Find the right side of some imax node in `l`. After `resolve`, every imax left is undecided.
    fn find_imax(&self, l: LevelId) -> Option<LevelId> {
        if !self.has_imax[l as usize] {
            return None;
        }
        let mut seen: HashSet<LevelId> = HashSet::default();
        let mut stack = vec![l];
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.get(x) {
                LNode::IMax(_, b) => return Some(b),
                LNode::Succ(a) => stack.push(a),
                LNode::Max(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                LNode::Zero | LNode::Param(_) => {}
            }
        }
        None
    }

    /// A parameter of `l` that is not under a `succ`. If `l` is undecided (neither surely zero nor surely
    /// nonzero), one exists: otherwise `l` would be closed or at least 1. Each split removes such a parameter
    /// from the unprotected set (p := 0 deletes it, p := succ p puts it under a succ), so the search ends.
    fn first_unprotected_param(&self, l: LevelId) -> Option<NameId> {
        if !self.has_param[l as usize] {
            return None;
        }
        let mut seen: HashSet<LevelId> = HashSet::default();
        let mut stack = vec![l];
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.get(x) {
                LNode::Param(p) => return Some(p),
                LNode::Zero | LNode::Succ(_) => {}
                LNode::Max(a, b) | LNode::IMax(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
            }
        }
        None
    }

    /// The atoms of a level with no imax: `p + k` (the maximum k for each p) in `at`, the largest constant as the
    /// answer. `seen` and `stack` are room to work in, `large` takes over from `seen` when a level has many parts.
    fn collect_atoms(&self, l: LevelId, w: &mut Room, right: bool) -> u32 {
        let (at, mut c) = (if right { &mut w.b } else { &mut w.a }, 0);
        at.clear();
        w.seen.clear();
        w.stack.clear();
        let mut large: Option<HashSet<(LevelId, u32)>> = None;
        w.stack.push((l, 0u32));
        while let Some((x, off)) = w.stack.pop() {
            match &mut large {
                Some(set) => {
                    if !set.insert((x, off)) {
                        continue;
                    }
                }
                None => {
                    if w.seen.contains(&(x, off)) {
                        continue;
                    }
                    w.seen.push((x, off));
                    if w.seen.len() > 32 {
                        large = Some(w.seen.iter().copied().collect())
                    }
                }
            }
            match self.get(x) {
                LNode::Zero => c = c.max(off),
                LNode::Param(p) => match at.iter_mut().find(|e| e.0 == p) {
                    Some(e) => e.1 = e.1.max(off),
                    None => at.push((p, off)),
                },
                LNode::Succ(a) => w.stack.push((a, off.saturating_add(1))),
                LNode::Max(a, b) => {
                    w.stack.push((a, off));
                    w.stack.push((b, off));
                }
                LNode::IMax(_, _) => {
                    // Callers only use this on levels with no imax.
                    debug_assert!(false, "imax in collect_atoms");
                }
            }
        }
        c
    }

    /// Compare two levels with no imax: each is a max of atoms `p + k` or constants.
    fn atom_leq(&mut self, a: LevelId, b: LevelId) -> bool {
        let mut w = std::mem::take(&mut self.room);
        let ca = self.collect_atoms(a, &mut w, false);
        let cb = self.collect_atoms(b, &mut w, true);
        let r = w.a.iter().all(|&(p, ka)| w.b.iter().any(|&(q, kb)| q == p && kb >= ka))
            && ca <= w.b.iter().fold(cb, |m, e| m.max(e.1));
        self.room = w;
        r
    }

    /// `a <= b` for every value of the parameters. Complete: see KERNEL.md, "Levels".
    pub fn leq(&mut self, a: LevelId, b: LevelId) -> bool {
        if a == b {
            return true;
        }
        if let Some(&r) = self.leq_cache.get(&(a, b)) {
            return r;
        }
        let r = self.leq_uncached(a, b);
        self.leq_cache.insert((a, b), r);
        r
    }

    fn leq_uncached(&mut self, a: LevelId, b: LevelId) -> bool {
        if a == b {
            return true;
        }
        if !self.has_imax[a as usize] && !self.has_imax[b as usize] {
            return self.atom_leq(a, b);
        }
        let a = self.resolve(a);
        let b = self.resolve(b);
        if a == b {
            return true;
        }
        if !self.has_imax[a as usize] && !self.has_imax[b as usize] {
            return self.atom_leq(a, b);
        }
        let y = match self.find_imax(a).or_else(|| self.find_imax(b)) {
            Some(y) => y,
            None => return self.atom_leq(a, b),
        };
        let p = match self.first_unprotected_param(y) {
            Some(p) => p,
            None => return self.atom_leq(a, b),
        };
        let zero_list = self.mk_list(&[0]);
        let a0 = self.subst(a, &[p], zero_list);
        let b0 = self.subst(b, &[p], zero_list);
        if !self.leq(a0, b0) {
            return false;
        }
        let param = self.mk(LNode::Param(p));
        let succ_p = self.mk(LNode::Succ(param));
        let succ_list = self.mk_list(&[succ_p]);
        let a1 = self.subst(a, &[p], succ_list);
        let b1 = self.subst(b, &[p], succ_list);
        self.leq(a1, b1)
    }

    pub fn eq(&mut self, a: LevelId, b: LevelId) -> bool {
        if a == b || self.canon(a) == self.canon(b) {
            return true;
        }
        if let Some(&r) = self.eq_cache.get(&(a, b)) {
            return r;
        }
        let r = self.leq(a, b) && self.leq(b, a);
        self.eq_cache.insert((a, b), r);
        self.eq_cache.insert((b, a), r);
        r
    }

    pub fn eq_lists(&mut self, a: LevelsId, b: LevelsId) -> bool {
        if a == b {
            return true;
        }
        let n = self.list(a).len();
        if n != self.list(b).len() {
            return false;
        }
        for i in 0..n {
            let (x, y) = (self.list(a)[i], self.list(b)[i]);
            if !self.eq(x, y) {
                return false;
            }
        }
        true
    }

    /// `l` is 0 whatever the parameters are.
    pub fn is_zero(&mut self, l: LevelId) -> bool {
        self.leq(l, 0)
    }

    /// `l` is at least 1 whatever the parameters are.
    pub fn is_never_zero(&mut self, l: LevelId) -> bool {
        self.leq(self.one, l)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const U: NameId = 1;
    const V: NameId = 2;
    const W: NameId = 3;

    fn p(lv: &mut Levels, n: NameId) -> LevelId {
        lv.mk(LNode::Param(n))
    }
    fn s(lv: &mut Levels, a: LevelId) -> LevelId {
        lv.mk(LNode::Succ(a))
    }
    fn m(lv: &mut Levels, a: LevelId, b: LevelId) -> LevelId {
        lv.mk(LNode::Max(a, b))
    }
    fn im(lv: &mut Levels, a: LevelId, b: LevelId) -> LevelId {
        lv.mk(LNode::IMax(a, b))
    }
    fn num(lv: &mut Levels, n: u32) -> LevelId {
        let mut x = 0;
        for _ in 0..n {
            x = s(lv, x);
        }
        x
    }

    #[test]
    fn interning_and_lists() {
        let mut lv = Levels::new();
        assert_eq!(lv.get(0), LNode::Zero);
        assert_eq!(lv.mk(LNode::Zero), 0);
        let u = p(&mut lv, U);
        let v = p(&mut lv, V);
        assert_eq!(u, p(&mut lv, U));
        assert_ne!(u, v);
        // mk does not simplify
        let mu0 = m(&mut lv, u, 0);
        assert_ne!(mu0, u);
        assert_eq!(mu0, m(&mut lv, u, 0));
        let muv = m(&mut lv, u, v);
        let mvu = m(&mut lv, v, u);
        assert_ne!(muv, mvu);
        let iuv = im(&mut lv, u, v);
        assert_ne!(iuv, muv);
        // lists
        assert_eq!(lv.mk_list(&[]), 0);
        assert!(lv.list(0).is_empty());
        let l1 = lv.mk_list(&[u, v]);
        assert_eq!(l1, lv.mk_list(&[u, v]));
        assert_eq!(lv.list(l1), &[u, v]);
        let l2 = lv.mk_list(&[v, u]);
        assert_ne!(l1, l2);
        assert!(lv.list_has_param(l1));
        let l0 = lv.mk_list(&[0]);
        assert!(!lv.list_has_param(l0));
    }

    #[test]
    fn has_param_and_params_within() {
        let mut lv = Levels::new();
        let u = p(&mut lv, U);
        let v = p(&mut lv, V);
        let three = num(&mut lv, 3);
        assert!(!lv.has_param(0));
        assert!(!lv.has_param(three));
        assert!(lv.has_param(u));
        let su = s(&mut lv, u);
        assert!(lv.has_param(su));
        let m0u = m(&mut lv, 0, u);
        assert!(lv.has_param(m0u));
        let i0u = im(&mut lv, 0, u);
        assert!(lv.has_param(i0u));
        let muv = m(&mut lv, u, v);
        assert!(lv.has_param(muv));
        assert!(lv.params_within(0, &[]));
        assert!(lv.params_within(u, &[U]));
        assert!(lv.params_within(muv, &[U, V]));
        assert!(!lv.params_within(muv, &[U]));
        assert!(!lv.params_within(u, &[]));
    }

    #[test]
    fn substitution_is_syntactic() {
        let mut lv = Levels::new();
        let u = p(&mut lv, U);
        let v = p(&mut lv, V);
        let one = num(&mut lv, 1);
        let two = num(&mut lv, 2);
        let ls = lv.mk_list(&[one, two]);
        let ltwo = lv.mk_list(&[two]);
        assert_eq!(lv.subst(u, &[U], ltwo), two);
        assert_eq!(lv.subst(v, &[U], ltwo), v);
        // no simplification: max u 0 with u := 0 is max 0 0, not 0
        let mu0 = m(&mut lv, u, 0);
        let lzero = lv.mk_list(&[0]);
        let sub = lv.subst(mu0, &[U], lzero);
        let m00 = m(&mut lv, 0, 0);
        assert_eq!(sub, m00);
        assert_ne!(sub, 0);
        // imax u 0 with u := 1 is imax 1 0, syntactically
        let iu0 = im(&mut lv, u, 0);
        let lone = lv.mk_list(&[one]);
        let sub = lv.subst(iu0, &[U], lone);
        let i10 = im(&mut lv, one, 0);
        assert_eq!(sub, i10);
        assert_ne!(sub, 0);
        // multiple parameters, nested
        let su = s(&mut lv, u);
        let vu = im(&mut lv, v, u);
        let l = m(&mut lv, su, vu);
        let sub = lv.subst(l, &[U, V], ls);
        let sone = s(&mut lv, one);
        let twoone = im(&mut lv, two, one);
        let want = m(&mut lv, sone, twoone);
        assert_eq!(sub, want);
        // lists
        let list = lv.mk_list(&[u, v]);
        let sub = lv.subst_list(list, &[U, V], ls);
        assert_eq!(lv.list(sub), &[one, two]);
        assert_eq!(lv.subst_list(0, &[U], ls), 0);
        let empty = lv.mk_list(&[]);
        assert_eq!(lv.subst_list(list, &[], empty), list);
    }

    #[test]
    fn eq_lists_semantic() {
        let mut lv = Levels::new();
        let u = p(&mut lv, U);
        let v = p(&mut lv, V);
        let muv = m(&mut lv, u, v);
        let mvu = m(&mut lv, v, u);
        let a = lv.mk_list(&[muv, u]);
        let b = lv.mk_list(&[mvu, u]);
        assert!(lv.eq_lists(a, b));
        let c = lv.mk_list(&[muv]);
        assert!(!lv.eq_lists(a, c));
        assert!(lv.eq_lists(a, a));
    }

    #[test]
    fn is_zero_and_is_never_zero() {
        let mut lv = Levels::new();
        let u = p(&mut lv, U);
        let v = p(&mut lv, V);
        let one = num(&mut lv, 1);
        let two = num(&mut lv, 2);
        let mu0 = m(&mut lv, u, 0);
        let iu0 = im(&mut lv, u, 0);
        let i00 = im(&mut lv, 0, 0);
        let i0v = im(&mut lv, 0, v);
        let sv = s(&mut lv, v);
        let iusv = im(&mut lv, u, sv);
        let su = s(&mut lv, u);
        let musv = m(&mut lv, u, sv);
        let iuv = im(&mut lv, u, v);
        let isuv = im(&mut lv, su, v);
        assert!(lv.is_zero(0));
        assert!(!lv.is_zero(one));
        assert!(!lv.is_zero(u));
        assert!(!lv.is_zero(mu0));
        assert!(lv.is_zero(iu0));
        assert!(lv.is_zero(i00));
        assert!(!lv.is_zero(i0v));
        assert!(!lv.is_zero(iusv));
        assert!(!lv.is_never_zero(0));
        assert!(lv.is_never_zero(one));
        assert!(lv.is_never_zero(two));
        assert!(!lv.is_never_zero(u));
        assert!(lv.is_never_zero(su));
        assert!(lv.is_never_zero(musv));
        assert!(!lv.is_never_zero(iuv));
        assert!(lv.is_never_zero(iusv));
        assert!(!lv.is_never_zero(isuv));
        // consistency with the definitions
        for &l in &[0, one, u, v, iuv, iusv] {
            let z = lv.leq(l, 0);
            assert_eq!(lv.is_zero(l), z);
            let nz = lv.leq(one, l);
            assert_eq!(lv.is_never_zero(l), nz);
        }
    }

    #[test]
    fn renovation_level_imax_good() {
        let mut lv = Levels::new();
        let u = p(&mut lv, U);
        let v = p(&mut lv, V);
        let w = p(&mut lv, W);
        let one = num(&mut lv, 1);
        let up1 = s(&mut lv, u);
        let vp1 = s(&mut lv, v);
        let wp1 = s(&mut lv, w);

        // 106: imax u 1 = max u 1
        let a = im(&mut lv, u, one);
        let b = m(&mut lv, u, one);
        assert!(lv.eq(a, b));
        // 107: imax u (v + 1) = max u (v + 1)
        let a = im(&mut lv, u, vp1);
        let b = m(&mut lv, u, vp1);
        assert!(lv.eq(a, b));
        // 108: imax u (max v (w + 1)) = max u (max v (w + 1))
        let r = m(&mut lv, v, wp1);
        let a = im(&mut lv, u, r);
        let b = m(&mut lv, u, r);
        assert!(lv.eq(a, b));
        // 109: imax u v = imax (imax u v) v
        let iuv = im(&mut lv, u, v);
        let a = im(&mut lv, iuv, v);
        assert!(lv.eq(iuv, a));
        // 110: imax u v = imax v (imax u v)
        let a = im(&mut lv, v, iuv);
        assert!(lv.eq(iuv, a));
        // 111: imax (imax u w) w = imax u w
        let iuw = im(&mut lv, u, w);
        let a = im(&mut lv, iuw, w);
        assert!(lv.eq(a, iuw));
        // 112: imax u (imax u v) = imax u v
        let a = im(&mut lv, u, iuv);
        assert!(lv.eq(a, iuv));
        // 113: imax (max u v) w = max (imax u w) (imax v w)
        let muv = m(&mut lv, u, v);
        let a = im(&mut lv, muv, w);
        let iuw = im(&mut lv, u, w);
        let ivw = im(&mut lv, v, w);
        let b = m(&mut lv, iuw, ivw);
        assert!(lv.eq(a, b));
        // 114: imax u (max v w) = max (imax u v) (imax u w)
        let mvw = m(&mut lv, v, w);
        let a = im(&mut lv, u, mvw);
        let iuv = im(&mut lv, u, v);
        let iuw = im(&mut lv, u, w);
        let b = m(&mut lv, iuv, iuw);
        assert!(lv.eq(a, b));
        // 115: imax u (imax v w) = imax (max u v) w
        let ivw = im(&mut lv, v, w);
        let a = im(&mut lv, u, ivw);
        let muv = m(&mut lv, u, v);
        let b = im(&mut lv, muv, w);
        assert!(lv.eq(a, b));
        // 116: imax u v <= max u v (and not equal)
        let iuv = im(&mut lv, u, v);
        let muv = m(&mut lv, u, v);
        assert!(lv.leq(iuv, muv));
        assert!(!lv.leq(muv, iuv));
        assert!(!lv.eq(iuv, muv));
        // 123: max (imax (u + 1) u) 1 = u + 1
        let iu1u = im(&mut lv, up1, u);
        let lhs = m(&mut lv, iu1u, one);
        assert!(lv.eq(lhs, up1));
        // 124: max (imax (u + 1) u) 1 = max (max (imax (u + 1) u) 1) (u + 1)
        let big = m(&mut lv, lhs, up1);
        assert!(lv.eq(lhs, big));
        // 125: max (max (imax (u + 1) u) 1) (u + 1) <= max (imax (u + 1) u) 1
        assert!(lv.leq(big, lhs));
        assert!(lv.leq(lhs, big));
        assert!(lv.eq(big, lhs));
    }

    #[test]
    fn renovation_level_imax_bad() {
        let mut lv = Levels::new();
        let u = p(&mut lv, U);
        let v = p(&mut lv, V);
        let w = p(&mut lv, W);
        let one = num(&mut lv, 1);
        let up1 = s(&mut lv, u);
        let iuv = im(&mut lv, u, v);

        // 117: imax u v = max u v is false
        let muv = m(&mut lv, u, v);
        assert!(!lv.eq(iuv, muv));
        // 118: imax u v = imax v u is false
        let ivu = im(&mut lv, v, u);
        assert!(!lv.eq(iuv, ivu));
        // 119: imax u (imax v w) = imax (imax u v) w is false
        let ivw = im(&mut lv, v, w);
        let a = im(&mut lv, u, ivw);
        let b = im(&mut lv, iuv, w);
        assert!(!lv.eq(a, b));
        // 120: max (imax u v) v = max u v is false
        let a = m(&mut lv, iuv, v);
        let b = m(&mut lv, u, v);
        assert!(!lv.eq(a, b));
        // 121: imax u v = v is false
        assert!(!lv.eq(iuv, v));
        // 122: u <= imax u v is false
        assert!(!lv.leq(u, iuv));
        // 126: imax (u + 1) u = u + 1 is false
        let iu1u = im(&mut lv, up1, u);
        assert!(!lv.eq(iu1u, up1));
        // 127: max (imax (u + 1) u) 1 = u is false
        let a = m(&mut lv, iu1u, one);
        assert!(!lv.eq(a, u));
    }

    #[test]
    fn bugs_level() {
        let mut lv = Levels::new();
        let u = p(&mut lv, U);
        let v = p(&mut lv, V);
        let one = num(&mut lv, 1);
        let zero = 0;

        // bugs/level-imax-as-max: max u v <= imax u v is false; imax u v <= max u v is true
        let muv = m(&mut lv, u, v);
        let iuv = im(&mut lv, u, v);
        assert!(!lv.leq(muv, iuv));
        assert!(lv.leq(iuv, muv));
        assert!(!lv.eq(muv, iuv));

        // bugs/level-imax-leq: leq(imax(u,v)+1, imax(u,v)) is false
        let siuv = s(&mut lv, iuv);
        assert!(!lv.leq(siuv, iuv));
        assert!(lv.leq(iuv, siuv));
        assert!(!lv.eq(siuv, iuv));

        // bugs/level-imax-normalization: imax 0 v and succ (imax 0 v) differ
        let i0v = im(&mut lv, zero, v);
        let si0v = s(&mut lv, i0v);
        assert!(!lv.eq(i0v, si0v));
        assert!(lv.leq(i0v, si0v));
        assert!(!lv.leq(si0v, i0v));
        // imax 0 v = v
        assert!(lv.eq(i0v, v));
        let sv = s(&mut lv, v);
        assert!(lv.eq(si0v, sv));
        // and the concrete values at v = 0
        let i00 = im(&mut lv, 0, 0);
        assert!(lv.is_zero(i00));
        let si00 = s(&mut lv, i00);
        assert!(lv.eq(si00, one));
    }

    #[test]
    fn tutorial_level() {
        let mut lv = Levels::new();
        let u = p(&mut lv, U);
        let v = p(&mut lv, V);
        let w = p(&mut lv, W);
        let zero = 0;
        let one = num(&mut lv, 1);
        let two = num(&mut lv, 2);

        // 015_levelComp1: imax 1 0 = 0
        let i10 = im(&mut lv, one, zero);
        assert!(lv.eq(i10, zero));
        assert!(lv.is_zero(i10));
        // 016_levelComp2: imax 0 1 = 1
        let i01 = im(&mut lv, zero, one);
        assert!(lv.eq(i01, one));
        // 017_levelComp3: imax 2 1 = 2
        let i21 = im(&mut lv, two, one);
        assert!(lv.eq(i21, two));
        // 018_levelParams: substitution of a level parameter
        let ls = lv.mk_list(&[one]);
        assert_eq!(lv.subst(u, &[U], ls), one);
        let su = s(&mut lv, u);
        let l = m(&mut lv, u, su);
        let sub = lv.subst(l, &[U], ls);
        let sone = s(&mut lv, one);
        let want = m(&mut lv, one, sone);
        assert!(lv.eq(sub, want));
        // 020_levelComp4: Sort 0 : Sort 1
        let s0 = s(&mut lv, zero);
        assert!(lv.eq(s0, one));
        // 021_levelComp5: succ u = succ u
        let su = s(&mut lv, u);
        let su2 = s(&mut lv, u);
        assert!(lv.eq(su, su2));
        // 022_imax1: imax 1 0 = 0
        let i10b = im(&mut lv, one, zero);
        assert!(lv.eq(i10b, zero));
        // 023_imax2: imax 2 1 = 2
        let i21b = im(&mut lv, two, one);
        assert!(lv.eq(i21b, two));
        // 024_levelMaxComm: max u v = max v u
        let muv = m(&mut lv, u, v);
        let mvu = m(&mut lv, v, u);
        assert!(lv.eq(muv, mvu));
        // 025_levelMaxAssoc: max (max u v) w = max u (max v w)
        let muv = m(&mut lv, u, v);
        let a = m(&mut lv, muv, w);
        let mvw = m(&mut lv, v, w);
        let b = m(&mut lv, u, mvw);
        assert!(lv.eq(a, b));
        // 026_levelMaxIdem: max u u = u
        let muu = m(&mut lv, u, u);
        assert!(lv.eq(muu, u));
        // 027_levelMaxAbsorb: max u (max u v) = max u v
        let muv = m(&mut lv, u, v);
        let a = m(&mut lv, u, muv);
        assert!(lv.eq(a, muv));
    }

    #[test]
    fn brute_force_leq() {
        // Depth <= 4 over u, v, w: every constant in a level is at most 4. If a <= b fails, there is a
        // counterexample with all parameters in 0..=5: a missing parameter atom p + k needs p > 4 to beat the
        // largest constant of b, and a constant failure already happens with all parameters 0; an imax is
        // decided by whether its right side is 0, and splitting a parameter into 0 and 1 + p is covered by
        // 0..=6. So checking all assignments in 0..=6 is exact here.
        const PARAMS: [NameId; 3] = [U, V, W];
        let mut lv = Levels::new();
        let mut rng = Rng(0x1234_5678_9abc_def1);
        let mut checked = 0u32;
        for _ in 0..20_000 {
            let da = rng.below(5) as u32;
            let db = rng.below(5) as u32;
            let a = gen_level(&mut lv, &mut rng, da, &PARAMS);
            let b = gen_level(&mut lv, &mut rng, db, &PARAMS);
            let got = lv.leq(a, b);
            let mut want = true;
            'assign: for u in 0..=6u32 {
                for v in 0..=6u32 {
                    for w in 0..=6u32 {
                        if eval(&lv, a, u, v, w) > eval(&lv, b, u, v, w) {
                            want = false;
                            break 'assign;
                        }
                    }
                }
            }
            assert_eq!(got, want, "leq mismatch: a={:?} b={:?} got={} want={}", a, b, got, want);
            checked += 1;
        }
        assert_eq!(checked, 20_000);
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    fn gen_level(lv: &mut Levels, rng: &mut Rng, depth: u32, params: &[NameId]) -> LevelId {
        if depth == 0 {
            return if rng.below(4) == 0 {
                0
            } else {
                lv.mk(LNode::Param(params[rng.below(params.len() as u64) as usize]))
            };
        }
        match rng.below(5) {
            0 => 0,
            1 => lv.mk(LNode::Param(params[rng.below(params.len() as u64) as usize])),
            2 => {
                let a = gen_level(lv, rng, depth - 1, params);
                lv.mk(LNode::Succ(a))
            }
            3 => {
                let a = gen_level(lv, rng, depth - 1, params);
                let b = gen_level(lv, rng, depth - 1, params);
                lv.mk(LNode::Max(a, b))
            }
            _ => {
                let a = gen_level(lv, rng, depth - 1, params);
                let b = gen_level(lv, rng, depth - 1, params);
                lv.mk(LNode::IMax(a, b))
            }
        }
    }

    fn eval(lv: &Levels, l: LevelId, u: u32, v: u32, w: u32) -> u32 {
        match lv.get(l) {
            LNode::Zero => 0,
            LNode::Param(p) => match p {
                U => u,
                V => v,
                W => w,
                _ => 0,
            },
            LNode::Succ(a) => eval(lv, a, u, v, w) + 1,
            LNode::Max(a, b) => eval(lv, a, u, v, w).max(eval(lv, b, u, v, w)),
            LNode::IMax(a, b) => {
                let bb = eval(lv, b, u, v, w);
                if bb == 0 {
                    0
                } else {
                    eval(lv, a, u, v, w).max(bb)
                }
            }
        }
    }
}
