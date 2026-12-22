//! JSON, strictly: one value, no trailing bytes, valid UTF-8, no lone surrogates, no key twice.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    /// the text of the number as it stands; the export has only naturals
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

/// Parse one line: exactly one JSON value, surrounded by white space only.
pub fn parse(line: &[u8]) -> Result<Json, String> {
    if std::str::from_utf8(line).is_err() {
        return Err("invalid UTF-8".to_string());
    }
    let mut p = Parser { b: line, i: 0, depth: 0 };
    p.ws();
    let v = p.value()?;
    p.ws();
    if p.i != p.b.len() {
        return Err(format!("trailing bytes at byte {}", p.i));
    }
    Ok(v)
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
    depth: u32,
}

impl<'a> Parser<'a> {
    #[inline]
    fn ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }
    #[inline]
    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }
    fn err<T>(&self, m: &str) -> Result<T, String> {
        Err(format!("{m} at byte {}", self.i))
    }

    fn value(&mut self) -> Result<Json, String> {
        self.depth += 1;
        if self.depth > 4096 {
            // a limit of ours, not a fault of the file: the answer is "decline"
            crate::heap::limit("a JSON value nested over 4,096 deep");
        }
        let r = match self.peek() {
            None => return self.err("unexpected end"),
            Some(b'{') => self.object(),
            Some(b'[') => self.array(),
            Some(b'"') => Ok(Json::Str(self.string()?)),
            Some(b't') => {
                self.lit(b"true")?;
                Ok(Json::Bool(true))
            }
            Some(b'f') => {
                self.lit(b"false")?;
                Ok(Json::Bool(false))
            }
            Some(b'n') => {
                self.lit(b"null")?;
                Ok(Json::Null)
            }
            Some(b'-') | Some(b'0'..=b'9') => self.number(),
            Some(_) => self.err("unexpected character"),
        };
        self.depth -= 1;
        r
    }

    fn lit(&mut self, s: &[u8]) -> Result<(), String> {
        if self.b[self.i..].starts_with(s) {
            self.i += s.len();
            Ok(())
        } else {
            self.err("bad literal")
        }
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.i;
        if self.peek() == Some(b'-') {
            self.i += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.i += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return self.err("leading zero");
                }
            }
            Some(b'1'..=b'9') => {
                self.i += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.i += 1;
                }
            }
            _ => return self.err("bad number"),
        }
        if self.peek() == Some(b'.') {
            self.i += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return self.err("bad fraction");
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.i += 1;
            }
        }
        if matches!(self.peek(), Some(b'e') | Some(b'E')) {
            self.i += 1;
            if matches!(self.peek(), Some(b'+') | Some(b'-')) {
                self.i += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return self.err("bad exponent");
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.i += 1;
            }
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|_| "bad number".to_string())?;
        Ok(Json::Num(s.to_string()))
    }

    fn string(&mut self) -> Result<String, String> {
        // at the opening quote
        self.i += 1;
        let mut out = String::new();
        loop {
            let c = match self.peek() {
                Some(c) => c,
                None => return self.err("unterminated string"),
            };
            match c {
                b'"' => {
                    self.i += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.i += 1;
                    let e = match self.peek() {
                        Some(e) => e,
                        None => return self.err("unterminated escape"),
                    };
                    self.i += 1;
                    match e {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hi = self.hex4()?;
                            let cp = if (0xD800..=0xDBFF).contains(&hi) {
                                if self.b.get(self.i) != Some(&b'\\') || self.b.get(self.i + 1) != Some(&b'u') {
                                    return self.err("lone high surrogate");
                                }
                                self.i += 2;
                                let lo = self.hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&lo) {
                                    return self.err("bad low surrogate");
                                }
                                0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                            } else if (0xDC00..=0xDFFF).contains(&hi) {
                                return self.err("lone low surrogate");
                            } else {
                                hi
                            };
                            let ch = char::from_u32(cp).ok_or_else(|| "bad code point".to_string())?;
                            out.push(ch);
                        }
                        _ => return self.err("bad escape"),
                    }
                }
                0x00..=0x1F => return self.err("control character in string"),
                _ => {
                    let start = self.i;
                    while self.i < self.b.len() {
                        let c = self.b[self.i];
                        if c == b'"' || c == b'\\' || c < 0x20 {
                            break;
                        }
                        self.i += 1;
                    }
                    let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|_| "invalid UTF-8".to_string())?;
                    out.push_str(s);
                }
            }
        }
    }

    fn hex4(&mut self) -> Result<u32, String> {
        if self.i + 4 > self.b.len() {
            return self.err("short \\u escape");
        }
        let mut v = 0u32;
        for k in 0..4 {
            let c = self.b[self.i + k];
            let d = match c {
                b'0'..=b'9' => (c - b'0') as u32,
                b'a'..=b'f' => (c - b'a' + 10) as u32,
                b'A'..=b'F' => (c - b'A' + 10) as u32,
                _ => return self.err("bad hex digit"),
            };
            v = (v << 4) | d;
        }
        self.i += 4;
        Ok(v)
    }

    fn array(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut v = Vec::new();
        self.ws();
        if self.peek() == Some(b']') {
            self.i += 1;
            return Ok(Json::Arr(v));
        }
        loop {
            self.ws();
            v.push(self.value()?);
            self.ws();
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    return Ok(Json::Arr(v));
                }
                _ => return self.err("expected , or ]"),
            }
        }
    }

    fn object(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut v: Vec<(String, Json)> = Vec::new();
        self.ws();
        if self.peek() == Some(b'}') {
            self.i += 1;
            return Ok(Json::Obj(v));
        }
        loop {
            self.ws();
            if self.peek() != Some(b'"') {
                return self.err("expected a key");
            }
            let k = self.string()?;
            if v.iter().any(|(x, _)| *x == k) {
                return self.err("duplicate key");
            }
            self.ws();
            if self.peek() != Some(b':') {
                return self.err("expected :");
            }
            self.i += 1;
            self.ws();
            let val = self.value()?;
            v.push((k, val));
            self.ws();
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    return Ok(Json::Obj(v));
                }
                _ => return self.err("expected , or }"),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(text: &str) -> Result<Json, String> {
        parse(text.as_bytes())
    }
    fn st(text: &str) -> Result<String, String> {
        match parse(text.as_bytes())? {
            Json::Str(x) => Ok(x),
            other => Err(format!("not a string: {other:?}")),
        }
    }
    fn raw(bytes: &[u8]) -> Result<String, String> {
        match parse(bytes)? {
            Json::Str(x) => Ok(x),
            other => Err(format!("not a string: {other:?}")),
        }
    }

    // Strings and names written in every way JSON allows, and in some it does not.

    #[test]
    fn str_escape_bmp() {
        // other/str-escape-bmp: "\u00e9\u20AC" = "é€"
        assert_eq!(st(r#""\u00e9\u20AC""#).unwrap(), "é€");
        assert_eq!(raw("\"é€\"".as_bytes()).unwrap(), "é€");
        assert_eq!(st(r#""\u00e9\u20ac""#).unwrap(), "é€");
    }

    #[test]
    fn str_escape_short() {
        // other/str-escape-short: \" \\ \/ \b \f \n \r \t
        let want = "\"\\/\u{8}\u{c}\n\r\t";
        assert_eq!(st(r#""\"\\\/\b\f\n\r\t""#).unwrap(), want);
        assert_eq!(st(r#""\u0022\u005C/\u0008\u000C\u000a\u000d\u0009""#).unwrap(), want);
    }

    #[test]
    fn str_escape_surrogate_pair() {
        // other/str-escape-surrogate-pair: "\ud83d\ude00" = "😀"
        assert_eq!(st(r#""\ud83d\ude00""#).unwrap(), "😀");
        assert_eq!(st(r#""\uD83D\uDE00""#).unwrap(), "😀");
        assert_eq!(raw(b"\"\xf0\x9f\x98\x80\"").unwrap(), "😀");
    }

    #[test]
    fn str_nul() {
        // other/str-nul: "a\u0000b" is valid JSON; the kernel rejects the theorem itself.
        assert_eq!(st(r#""a\u0000b""#).unwrap(), "a\0b");
        // a raw NUL byte is a control character and is refused
        assert!(parse(b"\"a\x00b\"").is_err());
    }

    #[test]
    fn str_cesu8_surrogate_pair() {
        // other/str-cesu8-surrogate-pair: ED A0 BD ED B8 80 is not UTF-8
        assert!(parse(b"\"\xed\xa0\xbd\xed\xb8\x80\"").is_err());
    }

    #[test]
    fn str_invalid_bytes() {
        // other/str-invalid-bytes: FF and FE
        assert!(parse(b"\"\xff\"").is_err());
        assert!(parse(b"\"\xfe\"").is_err());
    }

    #[test]
    fn str_lone_low_surrogates() {
        // other/str-lone-low-surrogates: "\ude00", "\ude01"
        assert!(parse(br#""\ude00""#).is_err());
        assert!(parse(br#""\ude01""#).is_err());
    }

    #[test]
    fn str_lone_surrogate() {
        // other/str-lone-surrogate: "\ud800"
        assert!(parse(br#""\ud800""#).is_err());
    }

    #[test]
    fn str_lone_surrogates() {
        // other/str-lone-surrogates: "\ud800", "\ud801"
        assert!(parse(br#""\ud800""#).is_err());
        assert!(parse(br#""\ud801""#).is_err());
    }

    #[test]
    fn str_overlong() {
        // other/str-overlong: C1 81
        assert!(parse(b"\"\xc1\x81\"").is_err());
    }

    #[test]
    fn str_reversed_surrogate_pair() {
        // other/str-reversed-surrogate-pair: "\ude00\ud83d", "\ude01\ud83d"
        assert!(parse(br#""\ude00\ud83d""#).is_err());
        assert!(parse(br#""\ude01\ud83d""#).is_err());
    }

    #[test]
    fn str_utf8_surrogates() {
        // other/str-utf8-surrogates: ED A0 80, ED A0 81
        assert!(parse(b"\"\xed\xa0\x80\"").is_err());
        assert!(parse(b"\"\xed\xa0\x81\"").is_err());
    }

    #[test]
    fn name_tests() {
        // other/name-invalid-byte, name-lone-surrogate, name-utf8-surrogate
        assert!(parse(b"\"\xff\"").is_err());
        assert!(parse(br#""\ud800""#).is_err());
        assert!(parse(b"\"\xed\xa0\x80\"").is_err());
    }

    #[test]
    fn bugs_str_lit_utf8() {
        // bugs/str-lit-utf8: "é€😀" as UTF-8 bytes
        assert_eq!(raw("\"é€😀\"".as_bytes()).unwrap(), "é€😀");
        // bugs/str-lit-utf8-bad: "é"
        assert_eq!(raw("\"é\"".as_bytes()).unwrap(), "é");
    }

    #[test]
    fn byte_array_hex_escaped() {
        // renovation/164_byteArrayHexEscaped: "\u0061b" is "ab"
        assert_eq!(st(r#""\u0061b""#).unwrap(), "ab");
    }

    #[test]
    fn escapes_refused() {
        assert!(parse(br#""\x""#).is_err());
        assert!(parse(br#""\u12""#).is_err());
        assert!(parse(br#""\u12g4""#).is_err());
        assert!(parse(br#""\ud83d\u0041""#).is_err()); // high surrogate then non-low
        assert!(parse(br#""\ud83d""#).is_err()); // high surrogate at end
        assert!(parse(br#""\ud83dx""#).is_err()); // high surrogate then plain char
    }

    #[test]
    fn control_characters() {
        for c in 0u8..0x20 {
            let line = [b'"', c, b'"'];
            assert!(parse(&line).is_err(), "raw control byte {c:#x} accepted");
        }
        assert_eq!(st(r#""\u001f""#).unwrap(), "\u{1f}");
        assert_eq!(st(r#""\u007f""#).unwrap(), "\u{7f}");
    }

    #[test]
    fn numbers() {
        assert_eq!(s("0").unwrap(), Json::Num("0".into()));
        assert_eq!(s("123").unwrap(), Json::Num("123".into()));
        assert_eq!(s("-1").unwrap(), Json::Num("-1".into()));
        assert_eq!(s("1.5").unwrap(), Json::Num("1.5".into()));
        assert_eq!(s("1e3").unwrap(), Json::Num("1e3".into()));
        assert_eq!(s("1E+3").unwrap(), Json::Num("1E+3".into()));
        assert!(s("01").is_err());
        assert!(s("-").is_err());
        assert!(s("+1").is_err());
        assert!(s(".5").is_err());
        assert!(s("1.").is_err());
        assert!(s("1e").is_err());
        assert!(s("1e+").is_err());
        assert!(s("--1").is_err());
    }

    #[test]
    fn objects_and_arrays() {
        assert_eq!(
            s(r#" { "a" : [ 1 , true , false , null , { "b" : "c" } ] } "#).unwrap(),
            Json::Obj(vec![(
                "a".into(),
                Json::Arr(vec![
                    Json::Num("1".into()),
                    Json::Bool(true),
                    Json::Bool(false),
                    Json::Null,
                    Json::Obj(vec![("b".into(), Json::Str("c".into()))]),
                ])
            )])
        );
        assert!(s(r#"{"a":1,"a":2}"#).is_err());
        assert!(s(r#"{"a":1,}"#).is_err());
        assert!(s(r#"[1,]"#).is_err());
        assert!(s(r#"{"a" 1}"#).is_err());
        assert!(s(r#"{1:2}"#).is_err());
        assert!(s(r#"{"a":1"#).is_err());
        assert!(s("").is_err());
        assert!(s("true false").is_err());
        assert!(s("truex").is_err());
        assert!(s("nul").is_err());
        assert!(s("{}x").is_err());
        assert!(s("[1 2]").is_err());
    }
}
