//! Names of global variables, reduced to what the programmer wrote.

/// `COUNTER`, `counter`, `_RNvCs1a_5crate7COUNTER` and `main.counter` all give
/// `counter`.
pub fn plain(name: &str) -> String {
    let mut n = name;
    // Suffixes compilers add when they split or rename a variable.
    while let Some((head, tail)) = n.rsplit_once('.') {
        if head.is_empty() || !(tail.bytes().all(|c| c.is_ascii_digit()) || tail == "llvm") {
            break;
        }
        n = head;
    }
    let mangled = n.starts_with("_R") || n.starts_with("_ZN") || n.starts_with("_ZL");
    let last = if mangled { last_identifier(n) } else { n.rsplit('.').next().filter(|s| !s.is_empty()) };
    last.unwrap_or(n).to_lowercase()
}

/// Both manglings spell identifiers as a length followed by that many bytes.
fn last_identifier(n: &str) -> Option<&str> {
    let b = n.as_bytes();
    let mut i = if n.starts_with("_R") { 2 } else { 3 };
    let mut last = None;
    while i < b.len() {
        match b[i] {
            // Rust's disambiguator: `s` and base-62 digits, ended by `_`.
            b's' if n.starts_with("_R") => i += b[i..].iter().position(|c| *c == b'_')? + 1,
            c if c.is_ascii_digit() => {
                let digits = b[i..].iter().take_while(|c| c.is_ascii_digit()).count();
                let len: usize = n[i..i + digits].parse().ok()?;
                let mut from = i + digits;
                if n.starts_with("_R") && b.get(from) == Some(&b'_') {
                    from += 1;
                }
                let id = n.get(from..from + len)?;
                // Older Rust symbols end in a hash of the form `h0123...`.
                if !(len == 17 && id.starts_with('h') && id[1..].bytes().all(|c| c.is_ascii_hexdigit())) {
                    last = Some(id);
                }
                i = from + len;
            }
            _ => i += 1,
        }
    }
    last
}

#[cfg(test)]
mod tests {
    use super::plain;

    #[test]
    fn different_spellings_of_one_variable() {
        for n in ["COUNTER", "counter", "main.counter", "counter.0", "_RNvCsivWqzKGJYaW_1a7COUNTER", "_RNvCsivWqzKGJYaW_1a7COUNTER.0", "_ZN5input7COUNTER17h0123456789abcdefE", "_ZL7counter"] {
            assert_eq!(plain(n), "counter", "{n}");
        }
        assert_eq!(plain("stdout"), "stdout");
        assert_eq!(plain(".str"), "str");
    }
}
