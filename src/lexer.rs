//! Tokeniser for textual LLVM IR. Lenient on purpose: unknown syntax still
//! tokenises, so one unfamiliar construct does not reject a whole file.

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Word(String),
    Num(String),
    Local(String),
    Global(String),
    Meta(String),
    AttrGroup(String),
    Str(Vec<u8>),
    CStr(Vec<u8>),
    Label(String),
    Dots,
    P(char),
}

pub struct Token {
    pub tok: Tok,
    pub line: u32,
}

fn is_name(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_' | b'$' | b'-')
}

/// Reads a quoted string starting at the opening quote, decoding `\xx` escapes.
fn quoted(s: &[u8], mut i: usize) -> Result<(Vec<u8>, usize), String> {
    let mut out = vec![];
    i += 1;
    while let Some(&c) = s.get(i) {
        if c == b'"' {
            return Ok((out, i + 1));
        }
        if c == b'\\' && s.get(i + 1) == Some(&b'\\') {
            out.push(b'\\');
            i += 2;
        } else if let (b'\\', Some(hex)) = (c, s.get(i + 1..i + 3)) {
            let hex = std::str::from_utf8(hex).ok().and_then(|h| u8::from_str_radix(h, 16).ok());
            out.push(hex.ok_or("bad escape in string")?);
            i += 3;
        } else {
            out.push(c);
            i += 1;
        }
    }
    Err("unterminated string".into())
}

pub fn lex(text: &str) -> Result<Vec<Token>, String> {
    let s = text.as_bytes();
    let (mut i, mut line) = (0, 1u32);
    let mut out: Vec<Token> = vec![];
    let word_end = |mut j: usize| {
        while j < s.len() && is_name(s[j]) {
            j += 1;
        }
        j
    };
    let text_of = |a: usize, b: usize| String::from_utf8_lossy(&s[a..b]).into_owned();

    while i < s.len() {
        let c = s[i];
        let start_line = line;
        let tok = match c {
            b'\n' => {
                line += 1;
                i += 1;
                continue;
            }
            b' ' | b'\t' | b'\r' => {
                i += 1;
                continue;
            }
            b';' => {
                while i < s.len() && s[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'%' | b'@' | b'$' if s.get(i + 1) == Some(&b'"') => {
                let (name, j) = quoted(s, i + 1).map_err(|e| format!("line {line}: {e}"))?;
                i = j;
                let name = String::from_utf8_lossy(&name).into_owned();
                if c == b'%' { Tok::Local(name) } else { Tok::Global(name) }
            }
            b'%' | b'@' => {
                let j = word_end(i + 1);
                let name = text_of(i + 1, j);
                i = j;
                if c == b'%' { Tok::Local(name) } else { Tok::Global(name) }
            }
            b'!' if s.get(i + 1).is_some_and(|&c| is_name(c)) => {
                let j = word_end(i + 1);
                let name = text_of(i + 1, j);
                i = j;
                Tok::Meta(name)
            }
            b'#' if s.get(i + 1).is_some_and(|&c| is_name(c)) => {
                let j = word_end(i + 1);
                let name = text_of(i + 1, j);
                i = j;
                if name.as_bytes()[0].is_ascii_digit() { Tok::AttrGroup(name) } else { Tok::Word(format!("#{name}")) }
            }
            b'"' => {
                let (bytes, j) = quoted(s, i).map_err(|e| format!("line {line}: {e}"))?;
                line += s[i..j].iter().filter(|&&c| c == b'\n').count() as u32;
                i = j;
                if s.get(i) == Some(&b':') {
                    i += 1;
                    Tok::Label(String::from_utf8_lossy(&bytes).into_owned())
                } else {
                    Tok::Str(bytes)
                }
            }
            b'c' if s.get(i + 1) == Some(&b'"') => {
                let (bytes, j) = quoted(s, i + 1).map_err(|e| format!("line {line}: {e}"))?;
                i = j;
                Tok::CStr(bytes)
            }
            b'.' if s[i..].starts_with(b"...") => {
                i += 3;
                Tok::Dots
            }
            _ if is_name(c) => {
                let mut j = word_end(i);
                // Exponents: `1.5e+00`.
                let number = c.is_ascii_digit() || (c == b'-' && s.get(i + 1).is_some_and(u8::is_ascii_digit));
                if number && s[j - 1] == b'e' && s.get(j) == Some(&b'+') {
                    j = word_end(j + 1);
                }
                let w = text_of(i, j);
                i = j;
                if s.get(i) == Some(&b':') {
                    i += 1;
                    Tok::Label(w)
                } else {
                    let digits = w.strip_prefix('-').unwrap_or(&w);
                    if !digits.is_empty() && digits.bytes().all(|c| c.is_ascii_digit()) {
                        Tok::Num(w)
                    } else {
                        Tok::Word(w)
                    }
                }
            }
            _ => {
                i += 1;
                Tok::P(c as char)
            }
        };
        out.push(Token { tok, line: start_line });
    }
    Ok(out)
}
