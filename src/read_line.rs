//! Lines in the exporter's own form, read with a cursor: the keys in their order, no white space, no escapes. Anything
//! else is `None`, and the plain reader has the line: nothing is refused here, and nothing is done before the whole
//! line is read.
use crate::env::*;
use crate::heap::*;
use crate::inductive::*;
use crate::kernel::*;
use crate::level::LNode;
use crate::nat::Nat;
use crate::read::Tables;
use std::arch::x86_64::*;

/// Eight digits (0 .. 9 each, the first in the lowest byte) as a number.
#[inline(always)]
fn eight(d: u64) -> u32 {
    let d = d.wrapping_mul(10).wrapping_add(d >> 8) & 0x00FF_00FF_00FF_00FF;
    let d = d.wrapping_mul(100).wrapping_add(d >> 16) & 0x0000_FFFF_0000_FFFF;
    d.wrapping_mul(10000).wrapping_add(d >> 32) as u32
}
/// Shuffle masks that right-align the k digits of a number in its 8-byte lane, zeroing the rest.
static SHUF: [u64; 9] = [
    0x8080_8080_8080_8080,
    0x0080_8080_8080_8080,
    0x0100_8080_8080_8080,
    0x0201_0080_8080_8080,
    0x0302_0100_8080_8080,
    0x0403_0201_0080_8080,
    0x0504_0302_0100_8080,
    0x0605_0403_0201_0080,
    0x0706_0504_0302_0100,
];
/// Where the cursor stands. The bytes after the window are 0 for longer than any step here (`read_window::PAD`), and 0
/// stops every step.
#[derive(Clone, Copy)]
pub struct Cur(pub *const u8);

impl Cur {
    /// These bytes come next.
    #[inline(always)]
    pub fn lit<const N: usize>(&mut self, s: &[u8; N]) -> Option<()> {
        if unsafe { (self.0 as *const [u8; N]).read_unaligned() } != *s {
            return None;
        }
        self.0 = unsafe { self.0.add(N) };
        Some(())
    }
    /// The same, but nothing is lost when they do not.
    #[inline(always)]
    pub fn is<const N: usize>(&mut self, s: &[u8; N]) -> bool {
        self.lit(s).is_some()
    }
    /// A natural under 2^32, without leading zeros. Up to eight digits are read in one go, as the runs do: the
    /// bytes are compared as digits and the digits are turned into a number by two multiply-adds.
    #[inline(always)]
    pub fn num(&mut self) -> Option<u32> {
        unsafe {
            let x = _mm_loadl_epi64(self.0 as *const __m128i);
            let d = _mm_sub_epi8(x, _mm_set1_epi8(0x30));
            // 0xff in the byte of each digit 0..9
            let digit = _mm_cmpeq_epi8(_mm_min_epu8(d, _mm_set1_epi8(9)), d);
            let k = (!(_mm_movemask_epi8(digit) as u32)).trailing_zeros();
            if k == 0 || k > 1 && *self.0 == b'0' {
                return None;
            }
            if k == 8 {
                return self.long(_mm_cvtsi128_si64(x) as u64 ^ 0x3030_3030_3030_3030);
            }
            let m = _mm_cvtsi64_si128(SHUF[k as usize] as i64);
            let v = _mm_madd_epi16(
                _mm_packus_epi32(
                    _mm_madd_epi16(
                        _mm_maddubs_epi16(_mm_shuffle_epi8(d, m), _mm_set1_epi16(0x010a)),
                        _mm_set1_epi32(0x0001_0064),
                    ),
                    _mm_setzero_si128(),
                ),
                _mm_set1_epi32(0x0001_2710),
            );
            self.0 = self.0.add(k as usize);
            Some(_mm_cvtsi128_si32(v) as u32)
        }
    }
    /// The number has eight digits, d, or more.
    #[inline(never)]
    fn long(&mut self, d: u64) -> Option<u32> {
        if d as u8 == 0 {
            return None;
        }
        let (mut v, mut n) = (eight(d) as u64, 8);
        loop {
            let c = unsafe { *self.0.add(n) }.wrapping_sub(b'0');
            if c > 9 {
                break;
            }
            if n == 10 {
                return None;
            }
            v = v * 10 + c as u64;
            n += 1;
        }
        self.0 = unsafe { self.0.add(n) };
        u32::try_from(v).ok()
    }
    /// `true` or `false`.
    #[inline]
    fn bool(&mut self) -> Option<bool> {
        if self.is(b"true") {
            return Some(true);
        }
        self.lit(b"false").map(|()| false)
    }
    /// The text up to the closing quote, which is passed: no escapes, no control characters, valid UTF-8.
    #[inline(always)]
    pub fn text(&mut self) -> Option<&'static [u8]> {
        unsafe {
            let (at, mut n, mut high) = (self.0, 0, 0);
            loop {
                let x = _mm256_loadu_si256(at.add(n) as *const __m256i);
                let stop = _mm256_or_si256(
                    _mm256_or_si256(
                        _mm256_cmpeq_epi8(x, _mm256_set1_epi8(b'"' as i8)),
                        _mm256_cmpeq_epi8(x, _mm256_set1_epi8(b'\\' as i8)),
                    ),
                    _mm256_cmpeq_epi8(_mm256_min_epu8(x, _mm256_set1_epi8(0x1F)), x),
                );
                let (m, h) = (_mm256_movemask_epi8(stop) as u32, _mm256_movemask_epi8(x) as u32);
                if m == 0 {
                    n += 32;
                    high |= h;
                    continue;
                }
                high |= h & (m ^ (m - 1)); // up to the end
                n += m.trailing_zeros() as usize;
                break;
            }
            if *at.add(n) != b'"' {
                return None;
            }
            let s = std::slice::from_raw_parts(at, n);
            if high != 0 && std::str::from_utf8(s).is_err() {
                return None;
            }
            self.0 = at.add(n + 1);
            Some(s)
        }
    }
    /// `[1,2,3]`: each number goes through f.
    #[inline(always)]
    pub fn list(&mut self, mut f: impl FnMut(u32) -> Option<()>) -> Option<()> {
        self.lit(b"[")?;
        if self.is(b"]") {
            return Some(());
        }
        loop {
            f(self.num()?)?;
            if self.is(b",") {
                continue;
            }
            return self.lit(b"]");
        }
    }
}

type Line = Option<R<()>>;
const DONE: Line = Some(Ok(()));

impl Tables {
    #[inline(always)]
    fn name(&self, c: &mut Cur) -> Option<NameId> {
        self.names.get(c.num()? as usize).copied()
    }
    #[inline(always)]
    fn level(&self, c: &mut Cur) -> Option<LevelId> {
        self.levels.get(c.num()? as usize).copied()
    }
    fn name_list(&self, c: &mut Cur) -> Option<Vec<NameId>> {
        let mut v = vec![];
        c.list(|i| Some(v.push(*self.names.get(i as usize)?)))?;
        Some(v)
    }
    /// A list of names of which only their being there matters.
    #[inline(always)]
    fn name_refs(&self, c: &mut Cur) -> Option<()> {
        let n = self.names.len();
        c.list(|i| ((i as usize) < n).then_some(()))
    }
}

impl Kernel {
    /// The line at c, if it has the exporter's form: c is moved behind it. Expression i is node i + 1 here
    /// (`Tables::map` is None).
    #[inline(always)]
    pub fn read_canonical(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        match unsafe { *c.0.add(2) } {
            b'i' => match unsafe { *c.0.add(3) } {
                b'n' if unsafe { *c.0.add(4) } == b'"' => self.line_name(t, c),
                b'l' => self.line_level(t, c),
                b'e' => self.line_ie(t, c),
                _ => self.line_block(t, c),
            },
            b'c' => self.line_const(t, c),
            b't' => self.line_thm(t, c),
            b'd' => self.line_def(t, c),
            b'b' => self.line_bvar(t, c),
            b'a' => self.line_app(t, c),
            b'f' => self.line_pi(t, c),
            b'o' => self.line_opaque(t, c),
            _ => None, // `meta`, `axiom`, `quot`: a handful of lines
        }
    }
    #[inline(always)]
    fn node_ref(&self, c: &mut Cur) -> Option<u32> {
        let i = c.num()?;
        self.ex.of_file(i)
    }
    /// The number of the expression this line defines.
    #[inline(always)]
    fn own(&self, c: &mut Cur) -> Option<()> {
        (c.num()? as usize == self.ex.filed() - 1).then_some(())
    }
    #[inline(always)]
    fn put(&mut self, tag: u8, a: u32, b: u32, x: u32, lp: bool) -> Line {
        let n = self.ex.put_file(tag, a, b, x, lp);
        self.ex.enter(n);
        self.node_facts(n);
        DONE
    }

    #[inline(always)]
    pub fn line_name(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"in\":")?;
        if c.num()? as usize != t.names.len() {
            return None;
        }
        c.lit(b",\"")?;
        let id = if c.is(b"str\":{\"pre\":") {
            self.name_str(t, c)?
        } else {
            c.lit(b"num\":{\"i\":")?;
            self.name_num(t, c)?
        };
        t.names.push(id);
        DONE
    }
    /// `P,"str":"TEXT"}}` of a name's line.
    #[inline(always)]
    pub fn name_str(&mut self, t: &Tables, c: &mut Cur) -> Option<NameId> {
        let pre = t.name(c)?;
        c.lit(b",\"str\":\"")?;
        let s = c.text()?;
        c.lit(b"}}\n")?;
        Some(unsafe { self.nm.add_raw(pre, false, s.as_ptr(), s.len()) })
    }
    /// `N,"pre":P}}` of a name's line.
    #[inline(always)]
    pub fn name_num(&mut self, t: &Tables, c: &mut Cur) -> Option<NameId> {
        let from = c.0;
        let mut n = 0;
        while unsafe { *from.add(n) }.is_ascii_digit() {
            n += 1
        }
        if n == 0 || n > 1 && unsafe { *from } == b'0' {
            return None;
        }
        c.0 = unsafe { from.add(n) };
        c.lit(b",\"pre\":")?;
        let pre = t.name(c)?;
        c.lit(b"}}\n")?;
        Some(unsafe { self.nm.add_raw(pre, true, from, n) })
    }
    fn line_level(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"il\":")?;
        if c.num()? as usize != t.levels.len() {
            return None;
        }
        c.lit(b",\"")?;
        let n = if c.is(b"succ\":") {
            LNode::Succ(t.level(c)?)
        } else if c.is(b"param\":") {
            LNode::Param(t.name(c)?)
        } else {
            let max = c.is(b"max\":[");
            if !max {
                c.lit(b"imax\":[")?
            }
            let a = t.level(c)?;
            c.lit(b",")?;
            let b = t.level(c)?;
            c.lit(b"]")?;
            if max {
                LNode::Max(a, b)
            } else {
                LNode::IMax(a, b)
            }
        };
        c.lit(b"}\n")?;
        let id = self.lv.mk(n);
        self.lv.line(id);
        t.levels.push(id);
        DONE
    }
    /// The expressions whose own number stands first: `lam`, `letE`, `natVal`, `proj`, `sort`, `strVal`.
    fn line_ie(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"ie\":")?;
        self.own(c)?;
        c.lit(b",\"")?;
        if c.is(b"lam\":{\"binderInfo\":\"") {
            let (ty, body) = self.binder(t, c)?;
            c.lit(b"}}\n")?;
            self.put(LAM, ty, body, 0, false)
        } else if c.is(b"letE\":{\"body\":") {
            let body = self.node_ref(c)?;
            c.lit(b",\"name\":")?;
            t.name(c)?;
            c.lit(b",\"nondep\":")?;
            let nondep = c.bool()?;
            c.lit(b",\"type\":")?;
            let ty = self.node_ref(c)?;
            c.lit(b",\"value\":")?;
            let val = self.node_ref(c)?;
            c.lit(b"}}\n")?;
            let id = self.ex.nfile;
            self.put(LET, ty, val, body, false)?;
            if nondep {
                crate::heap::set_nondep(id)
            }
            DONE
        } else if c.is(b"proj\":{\"idx\":") {
            let i = c.num()?;
            c.lit(b",\"struct\":")?;
            let x = self.node_ref(c)?;
            c.lit(b",\"typeName\":")?;
            let s = t.name(c)?;
            c.lit(b"}}\n")?;
            self.put(PROJ, s, i, x, false)
        } else if c.is(b"sort\":") {
            let l = t.level(c)?;
            c.lit(b"}\n")?;
            let p = self.lv.has_param(l);
            self.put(SORT, l, 0, 0, p)
        } else {
            let str = c.is(b"strVal\":\"");
            if !str {
                c.lit(b"natVal\":\"")?
            }
            let s = std::str::from_utf8(c.text()?).ok()?;
            c.lit(b"}\n")?;
            let nat = if str { None } else { Some(Nat::from_decimal(s)?) };
            let next = self.ex.nfile;
            self.ex.reading = true;
            match nat {
                None => self.mk_str(s),
                Some(n) => self.mk_nat(n),
            };
            self.ex.reading = false;
            self.node_facts(next);
            DONE
        }
    }
    /// From the kind of the binder to the number of its type.
    fn binder(&mut self, t: &Tables, c: &mut Cur) -> Option<(u32, u32)> {
        if !(c.is(b"default") || c.is(b"implicit") || c.is(b"instImplicit")) {
            c.lit(b"strictImplicit")?
        }
        c.lit(b"\",\"body\":")?;
        let body = self.node_ref(c)?;
        c.lit(b",\"name\":")?;
        t.name(c)?;
        c.lit(b",\"type\":")?;
        Some((self.node_ref(c)?, body))
    }
    fn line_pi(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"forallE\":{\"binderInfo\":\"")?;
        let (ty, body) = self.binder(t, c)?;
        self.end_ie(c, b"},\"ie\":")?;
        self.put(PI, ty, body, 0, false)
    }
    /// `s`, the line's own number and its end.
    #[inline(always)]
    fn end_ie<const N: usize>(&self, c: &mut Cur, s: &[u8; N]) -> Option<()> {
        c.lit(s)?;
        self.own(c)?;
        c.lit(b"}\n")
    }
    fn line_app(&mut self, _t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"app\":{\"arg\":")?;
        let x = self.node_ref(c)?;
        c.lit(b",\"fn\":")?;
        let f = self.node_ref(c)?;
        self.end_ie(c, b"},\"ie\":")?;
        self.put(APP, f, x, 0, false)
    }
    fn line_bvar(&mut self, _t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"bvar\":")?;
        let i = c.num()?;
        if i == u32::MAX {
            return None;
        }
        self.end_ie(c, b",\"ie\":")?;
        self.put(BVAR, i, 0, 0, false)
    }
    #[inline]
    fn line_const(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"const\":{\"name\":")?;
        let n = t.name(c)?;
        c.lit(b",\"us\":")?;
        let (mut ls, mut k) = ([0 as LevelId; 32], 0);
        c.list(|i| {
            *ls.get_mut(k)? = *t.levels.get(i as usize)?;
            k += 1;
            Some(())
        })?;
        self.end_ie(c, b"},\"ie\":")?;
        let us = self.lv.mk_list(&ls[..k]);
        let p = self.lv.list_has_param(us);
        self.put(CONST, n, us, 0, p)
    }

    // ------------------------------------------------------------------------------------------ declarations
    /// `"name":N,"type":N` after a list of level parameters.
    #[inline(always)]
    fn name_and_type(&self, t: &Tables, c: &mut Cur) -> Option<(NameId, ExprId)> {
        c.lit(b",\"name\":")?;
        let n = t.name(c)?;
        c.lit(b",\"type\":")?;
        Some((n, self.node_ref(c)?))
    }
    fn line_thm(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"thm\":{\"all\":")?;
        t.name_refs(c)?;
        c.lit(b",\"levelParams\":")?;
        let up = t.name_list(c)?;
        let (n, ty) = self.name_and_type(t, c)?;
        c.lit(b",\"value\":")?;
        let v = self.node_ref(c)?;
        c.lit(b"}}\n")?;
        Some(self.take_thm(t, n, up, ty, v))
    }
    fn line_def(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"def\":{\"all\":")?;
        t.name_refs(c)?;
        c.lit(b",\"hints\":")?;
        let hint = if c.is(b"\"abbrev\"") {
            Hint::Abbrev
        } else if c.is(b"\"opaque\"") {
            Hint::Opaque
        } else {
            c.lit(b"{\"regular\":")?;
            let h = c.num()?;
            c.lit(b"}")?;
            Hint::Regular(h)
        };
        c.lit(b",\"levelParams\":")?;
        let up = t.name_list(c)?;
        c.lit(b",\"name\":")?;
        let n = t.name(c)?;
        c.lit(b",\"safety\":\"")?;
        let safe = c.is(b"safe");
        if !safe && !c.is(b"unsafe") {
            c.lit(b"partial")?
        }
        c.lit(b"\",\"type\":")?;
        let ty = self.node_ref(c)?;
        c.lit(b",\"value\":")?;
        let v = self.node_ref(c)?;
        c.lit(b"}}\n")?;
        Some(self.take_def(t, n, up, ty, v, hint, !safe))
    }
    fn line_opaque(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        c.lit(b"{\"opaque\":{\"all\":")?;
        t.name_refs(c)?;
        c.lit(b",\"isUnsafe\":")?;
        let unsafe_ = c.bool()?;
        c.lit(b",\"levelParams\":")?;
        let up = t.name_list(c)?;
        let (n, ty) = self.name_and_type(t, c)?;
        c.lit(b",\"value\":")?;
        let v = self.node_ref(c)?;
        c.lit(b"}}\n")?;
        Some(self.take_opaque(t, n, up, ty, v, unsafe_))
    }
    /// An inductive block of format 3.2.0.
    fn line_block(&mut self, t: &mut Tables, c: &mut Cur) -> Line {
        if !t.has_flags {
            return None;
        }
        let (mut b, mut unsafe_) = (Block::default(), false);
        c.lit(b"{\"inductive\":{\"ctors\":[")?;
        while !c.is(b"]") {
            if !b.ctors.is_empty() {
                c.lit(b",")?
            }
            c.lit(b"{\"cidx\":")?;
            let cidx = c.num()?;
            c.lit(b",\"induct\":")?;
            let induct = t.name(c)?;
            c.lit(b",\"isUnsafe\":")?;
            unsafe_ |= c.bool()?;
            c.lit(b",\"levelParams\":")?;
            let uparams = t.name_list(c)?;
            c.lit(b",\"name\":")?;
            let name = t.name(c)?;
            c.lit(b",\"numFields\":")?;
            let num_fields = c.num()?;
            c.lit(b",\"numParams\":")?;
            let num_params = c.num()?;
            c.lit(b",\"type\":")?;
            let ty = self.node_ref(c)?;
            c.lit(b"}")?;
            b.ctors.push(CtorIn { name, uparams, ty, induct, cidx, num_params, num_fields });
        }
        c.lit(b",\"recs\":[")?;
        while !c.is(b"]") {
            if !b.recs.is_empty() {
                c.lit(b",")?
            }
            c.lit(b"{\"all\":")?;
            let all = t.name_list(c)?;
            c.lit(b",\"isUnsafe\":")?;
            unsafe_ |= c.bool()?;
            c.lit(b",\"k\":")?;
            let k = c.bool()?;
            c.lit(b",\"levelParams\":")?;
            let uparams = t.name_list(c)?;
            c.lit(b",\"name\":")?;
            let name = t.name(c)?;
            c.lit(b",\"numIndices\":")?;
            let num_indices = c.num()?;
            c.lit(b",\"numMinors\":")?;
            let num_minors = c.num()?;
            c.lit(b",\"numMotives\":")?;
            let num_motives = c.num()?;
            c.lit(b",\"numParams\":")?;
            let num_params = c.num()?;
            c.lit(b",\"rules\":[")?;
            let mut rules = vec![];
            while !c.is(b"]") {
                if !rules.is_empty() {
                    c.lit(b",")?
                }
                c.lit(b"{\"ctor\":")?;
                let ctor = t.name(c)?;
                c.lit(b",\"nfields\":")?;
                let num_fields = c.num()?;
                c.lit(b",\"rhs\":")?;
                let rhs = self.node_ref(c)?;
                c.lit(b"}")?;
                rules.push(Rule { ctor, num_fields, rhs });
            }
            c.lit(b",\"type\":")?;
            let ty = self.node_ref(c)?;
            c.lit(b"}")?;
            b.recs.push(RecIn { name, uparams, ty, all, num_params, num_indices, num_motives, num_minors, k, rules });
        }
        c.lit(b",\"types\":[")?;
        while !c.is(b"]") {
            if !b.types.is_empty() {
                c.lit(b",")?
            }
            c.lit(b"{\"all\":")?;
            let all = t.name_list(c)?;
            c.lit(b",\"ctors\":")?;
            let ctors = t.name_list(c)?;
            c.lit(b",\"hasEta\":")?;
            let has_eta = c.bool()?;
            c.lit(b",\"hasLargeElim\":")?;
            let has_large_elim = c.bool()?;
            c.lit(b",\"hasProjections\":")?;
            let has_projections = c.bool()?;
            c.lit(b",\"isImpredicative\":")?;
            let is_impredicative = c.bool()?;
            c.lit(b",\"isK\":")?;
            let is_k = c.bool()?;
            c.lit(b",\"isRec\":")?;
            let is_rec = c.bool()?;
            c.lit(b",\"isUnsafe\":")?;
            unsafe_ |= c.bool()?;
            c.lit(b",\"levelParams\":")?;
            let uparams = t.name_list(c)?;
            c.lit(b",\"name\":")?;
            let name = t.name(c)?;
            c.lit(b",\"numIndices\":")?;
            let num_indices = c.num()?;
            c.lit(b",\"numNested\":")?;
            let num_nested = c.num()?;
            c.lit(b",\"numParams\":")?;
            let num_params = c.num()?;
            c.lit(b",\"type\":")?;
            let ty = self.node_ref(c)?;
            c.lit(b"}")?;
            let flags = Some(Flags { is_rec, is_impredicative, is_k, has_projections, has_eta, has_large_elim });
            b.types.push(TypeIn { name, uparams, ty, num_params, num_indices, num_nested, ctors, all, is_rec, flags });
        }
        c.lit(b"}}\n")?;
        Some(self.take_block(t, b, unsafe_))
    }
}
