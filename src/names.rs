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

/// The C library's streams. They need not be declared by both sides, and are taken
/// to stay the same.
pub fn is_stream(plain: &str) -> bool {
    ["stdin", "stdout", "stderr"].contains(&plain)
}

/// A symbol as it was written: the path of a Rust function, or the name itself.
pub fn readable(symbol: &str) -> String {
    format!("{:#}", rustc_demangle::demangle(symbol))
}

/// Whether a function is one of those listed. A pattern is a whole name, in which
/// `*` stands for any text. Looking for part of a name instead would take in the
/// user's own functions.
pub fn matches(patterns: &[String], symbol: &str) -> bool {
    let name = readable(symbol);
    patterns.iter().any(|p| {
        let Some((start, rest)) = p.split_once('*') else { return name == *p };
        let Some(mut left) = name.strip_prefix(start) else { return false };
        let (middle, end) = rest.rsplit_once('*').unwrap_or(("", rest));
        for part in middle.split('*') {
            let Some(i) = left.find(part) else { return false };
            left = &left[i + part.len()..];
        }
        left.ends_with(end)
    })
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
    use super::{matches, plain};

    #[test]
    fn different_spellings_of_one_variable() {
        for n in ["COUNTER", "counter", "main.counter", "counter.0", "_RNvCsivWqzKGJYaW_1a7COUNTER", "_RNvCsivWqzKGJYaW_1a7COUNTER.0", "_ZN5input7COUNTER17h0123456789abcdefE", "_ZL7counter"] {
            assert_eq!(plain(n), "counter", "{n}");
        }
        assert_eq!(plain("stdout"), "stdout");
        assert_eq!(plain(".str"), "str");
    }
    #[test]
    fn only_listed_functions_match() {
        let list = ["core::panicking::*", "abort", "<a::V<*>>::*::failed"].map(String::from);
        assert!(matches(&list, "_ZN4core9panicking5panic17h0123456789abcdefE"));
        assert!(matches(&list, "abort"));
        assert!(matches(&list, "<a::V<i32>>::remove::failed"));
        assert!(!matches(&list, "<a::V<i32>>::failed"));
        for own in ["_ZN5input9panicking5panic17h0123456789abcdefE", "abort_mission", "my_abort"] {
            assert!(!matches(&list, own), "{own}");
        }
    }
}
