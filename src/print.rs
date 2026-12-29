//! Formatted output: C's `printf` and Rust's `println!`.
//!
//! Text goes out byte by byte. The digits of an unknown number are not worked out;
//! printing it is one event that says which number and in what layout, spelled the
//! same way for both languages.

use crate::exec::{Exec, Res};
use crate::float;
use crate::ir::Type;
use crate::memory::*;
use crate::sym::*;
use z3::ast::{BV, Bool};

/// Longest `println!` template that is read.
const MAX_TEMPLATE: u64 = 1 << 16;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Side {
    Left,
    Right,
    Center,
}

/// How to lay out a number.
#[derive(Clone, Debug, PartialEq)]
struct Layout {
    /// `d`, `x`, `X`, `o` or `b`.
    base: char,
    width: usize,
    side: Side,
    fill: char,
    zeros: bool,
    plus: bool,
    space: bool,
    /// Whether something goes before the digits, always as in Rust, or only if
    /// they are not zero as in C.
    prefix: Option<bool>,
    /// Least number of digits.
    digits: Option<usize>,
}

impl Layout {
    fn plain(base: char) -> Layout {
        Layout { base, width: 0, side: Side::Right, fill: ' ', zeros: false, plus: false, space: false, prefix: None, digits: None }
    }

    /// Layouts that always look the same are written the same.
    fn tidy(mut self) -> Layout {
        // Zero printed with no digits is the one text shorter than that.
        if self.width <= 1 && self.digits != Some(0) {
            self.width = 0;
        }
        if self.width == 0 || self.zeros {
            (self.side, self.fill) = (Side::Right, ' ');
        }
        self.zeros &= self.width != 0;
        self
    }

    fn name(&self) -> String {
        let mut s = format!("number {}", self.base);
        if self.width != 0 {
            s += &format!(" width {} {:?} {:?}", self.width, self.side, if self.zeros { '0' } else { self.fill });
        }
        for (on, what) in [(self.plus, " plus"), (self.space, " space"), (self.prefix == Some(false), " prefix"), (self.prefix == Some(true), " prefix always")] {
            if on {
                s += what;
            }
        }
        if let Some(d) = self.digits {
            s += &format!(" digits {d}");
        }
        s
    }

    fn mark(&self) -> &'static str {
        match (self.base, self.prefix) {
            ('x', Some(_)) | ('X', Some(true)) => "0x",
            ('X', Some(false)) => "0X",
            ('b', Some(_)) => "0b",
            ('o', Some(true)) => "0o",
            ('o', Some(false)) => "0",
            _ => "",
        }
    }

    fn render(&self, negative: bool, magnitude: u128) -> String {
        let mut digits = match self.base {
            'x' => format!("{magnitude:x}"),
            'X' => format!("{magnitude:X}"),
            'o' => format!("{magnitude:o}"),
            'b' => format!("{magnitude:b}"),
            _ => magnitude.to_string(),
        };
        if let Some(least) = self.digits {
            digits = if least == 0 && magnitude == 0 { String::new() } else { format!("{digits:0>least$}") };
        }
        let mut lead = String::from(if negative { "-" } else if self.plus { "+" } else if self.space { " " } else { "" });
        if self.prefix.is_some_and(|always| always || magnitude != 0) {
            lead += self.mark();
            if lead.ends_with('0') && self.base == 'o' && digits.starts_with('0') {
                lead.pop();
            }
        }
        let missing = self.width.saturating_sub(lead.len() + digits.len());
        if self.zeros && self.digits.is_none() {
            return format!("{lead}{}{digits}", "0".repeat(missing));
        }
        let left = match self.side {
            Side::Left => 0,
            Side::Right => missing,
            Side::Center => missing / 2,
        };
        let pad = |n: usize| self.fill.to_string().repeat(n);
        format!("{}{lead}{digits}{}", pad(left), pad(missing - left))
    }
}

/// The stream a Rust printing function writes to.
pub fn rust_stream(name: &str) -> Option<&'static str> {
    if !name.contains("print") {
        return None;
    }
    match format!("{:#}", rustc_demangle::demangle(name)).as_str() {
        "std::io::stdio::_print" => Some("stdout"),
        "std::io::stdio::_eprint" => Some("stderr"),
        _ => None,
    }
}

/// The type and trait of a formatting function, as in `<i32 as Display>::fmt`.
fn formatter(name: &str) -> Option<(String, String)> {
    let full = format!("{:#}", rustc_demangle::demangle(name));
    let (ty, by) = if let Some((_, rest)) = full.split_once("<impl core::fmt::") {
        let (by, ty) = rest.strip_suffix(">::fmt")?.split_once(" for ")?;
        (ty, by)
    } else {
        full.strip_prefix('<')?.strip_suffix(">::fmt")?.split_once(" as core::fmt::")?
    };
    Some((ty.into(), by.into()))
}

/// Options of one `{}`, in the encoding `format_args!` gives them.
struct Options {
    flags: u32,
    width: usize,
    precision: Option<usize>,
}

impl Options {
    fn has(&self, bit: u32) -> bool {
        self.flags >> bit & 1 == 1
    }
    fn plain(&self) -> bool {
        self.width == 0 && self.precision.is_none() && !self.has(21) && !self.has(23) && !self.has(24)
    }
    fn layout(&self, base: char) -> Res<Layout> {
        if self.has(22) || self.has(25) || self.has(26) {
            return Err("this println! format".into());
        }
        let side = match self.flags >> 29 & 3 {
            0 => Side::Left,
            2 => Side::Center,
            _ => Side::Right,
        };
        let fill = char::from_u32(self.flags & 0x1f_ffff).filter(char::is_ascii).ok_or("this println! format")?;
        let prefix = self.has(23).then_some(true).filter(|_| base != 'd');
        // Rust ignores a precision on integers.
        Ok(Layout { base, width: self.width, side, fill, zeros: self.has(24), plus: self.has(21), space: false, prefix, digits: None }.tidy())
    }
}

impl Exec<'_> {
    fn put_text(&mut self, to: &BV, text: &str, guard: &Bool, st: &mut State) {
        for b in text.bytes() {
            self.put(st, to, &BV::from_u64(b.into(), 8), guard);
        }
    }

    fn print_number(&mut self, to: &BV, layout: &Layout, v: &BV, signed: bool, st: &mut State) {
        let w = v.get_size();
        let negative = if signed { cmp(v, &constant("0", w).unwrap(), |a, b| a.bvslt(b)) } else { ff() };
        let wide = zext(&ite(&negative, &bv1(v, |v| v.bvneg()), v), w.max(64));
        if let (Some(n), Some(m)) = (negative.as_bool(), wide.as_u64()) {
            return self.put_text(to, &layout.render(n, m.into()), &tt(), st);
        }
        // Without padding or a sign, what comes first is just text.
        let bare = layout.width == 0 && layout.digits.is_none() && !layout.plus && !layout.space;
        if let Some(always) = layout.prefix.filter(|_| bare) {
            let marked = if always { tt() } else { not(&eq(v, &constant("0", w).unwrap())) };
            self.put_text(to, layout.mark(), &marked, st);
            return self.print_number(to, &Layout { prefix: None, ..layout.clone() }, v, signed, st);
        }
        // The other side printing the same digits in another way would look
        // different, so a difference found from here on is not certain.
        self.nondet_used = true;
        let sign = ite(&negative, &BV::from_u64(1, 1), &BV::from_u64(0, 1));
        self.event(st, &layout.name(), &[to, &sign, &wide], &tt());
    }

    /// A float with a fixed number of decimals. The languages agree on everything
    /// but how to spell a NaN.
    fn print_fixed(&mut self, to: &BV, layout: &Layout, decimals: usize, v: &BV, nan: &str, st: &mut State) {
        self.nondet_used = true;
        let v = self.float_resize(v, 64);
        let strange = float::is_nan(&v);
        let name = format!("{} decimals {decimals}", layout.name());
        self.event(st, &name, &[to, &v], &not(&strange));
        self.event(st, &format!("{} {nan}", layout.name()), &[to, &v], &strange);
    }

    /// Each argument comes with whether it is a floating-point number.
    pub fn format(&mut self, to: &BV, format: &Ptr, args: &[(&Val, bool)], st: &mut State) -> Res<()> {
        let mut text = vec![];
        self.text(format, None, st, |_, _, b, _| text.push(b.as_u64().map(|b| b as u8)))?;
        let text: Vec<u8> = text.into_iter().collect::<Option<_>>().ok_or("format string that is not constant")?;
        let mut args = args.iter();
        let mut i = 0;
        while i < text.len() {
            let c = text[i];
            i += 1;
            if c != b'%' || text.get(i) == Some(&b'%') {
                i += usize::from(c == b'%');
                self.put(st, to, &BV::from_u64(c.into(), 8), &tt());
                continue;
            }
            let from = i;
            while text.get(i).is_some_and(|c| !c.is_ascii_alphabetic() || b"hljztL".contains(c)) {
                i += 1;
            }
            let spec = std::str::from_utf8(&text[from..(i + 1).min(text.len())]).map_err(|_| "format string")?;
            i += 1;
            self.conversion(to, spec, &mut args, st)?;
        }
        Ok(())
    }

    /// One `%` conversion of `printf`.
    fn conversion<'v>(&mut self, to: &BV, spec: &str, args: &mut impl Iterator<Item = &'v (&'v Val, bool)>, st: &mut State) -> Res<()> {
        let refuse = || format!("format %{spec}");
        let mut layout = Layout::plain('d');
        let mut rest = spec;
        while let Some(c) = rest.chars().next().filter(|c| "-+ #0".contains(*c)) {
            match c {
                '-' => layout.side = Side::Left,
                '+' => layout.plus = true,
                ' ' => layout.space = true,
                '#' => layout.prefix = Some(false),
                _ => layout.zeros = true,
            }
            rest = &rest[1..];
        }
        layout.zeros &= layout.side != Side::Left;
        layout.space &= !layout.plus;
        let take = |rest: &mut &str| {
            let n = rest.bytes().take_while(u8::is_ascii_digit).count();
            let v = rest[..n].parse().unwrap_or(0);
            *rest = &rest[n..];
            v
        };
        layout.width = take(&mut rest);
        if rest == ".*s" && layout == Layout::plain('d') {
            let (Some((Val::Int(n, bad), false)), Some((Val::Ptr(p), _))) = (args.next(), args.next()) else { return Err(refuse()) };
            st.path.push(&not(bad));
            // A negative limit means none.
            let n = sext(&n.bv(), 64);
            return self.text(&p.clone(), Some(&n), st, |x, st, b, going| x.put(st, to, b, going));
        }
        let decimals = rest.strip_prefix('.').map(|r| {
            rest = r;
            take(&mut rest)
        });
        let plain = layout == Layout::plain('d') && decimals.is_none();
        let kind = rest.trim_start_matches(['h', 'l', 'j', 'z', 't']);
        let size = match &rest[..rest.len() - kind.len()] {
            "" => 32,
            "hh" => 8,
            "h" => 16,
            _ => 64,
        };
        let Some(&(value, is_float)) = args.next() else { return Err(refuse()) };
        // An argument of another size or kind is read from the wrong place, and `l`
        // before `c` or `s` means wide characters.
        let width = if let Val::Int(b, _) = value { b.width() } else { 64 };
        let whole = !is_float && width == size.max(32);
        let double = is_float && width == 64;
        match (kind, value) {
            ("c", Val::Int(b, p)) if plain && whole && size == 32 => {
                st.path.push(&not(p));
                self.put(st, to, &trunc(&b.bv(), 8), &tt());
            }
            ("s", Val::Ptr(p)) if plain && size == 32 => {
                self.text(&p.clone(), None, st, |x, st, b, going| x.put(st, to, b, going))?;
            }
            ("d" | "i" | "u" | "x" | "X" | "o" | "b", Val::Int(b, p)) if whole => {
                st.path.push(&not(p));
                layout.digits = decimals;
                layout.zeros &= decimals.is_none();
                layout.base = match kind {
                    "i" | "u" => 'd',
                    k => k.chars().next().unwrap(),
                };
                if layout.base == 'd' {
                    layout.prefix = None;
                }
                let signed = matches!(kind, "d" | "i");
                (layout.plus, layout.space) = (layout.plus && signed, layout.space && signed);
                self.print_number(to, &layout.tidy(), &trunc(&b.bv(), size), signed, st);
            }
            ("f" | "F", Val::Int(b, p)) if double && layout.prefix.is_none() => {
                st.path.push(&not(p));
                self.print_fixed(to, &layout.tidy(), decimals.unwrap_or(6), &b.bv(), "C's not a number", st);
            }
            ("e" | "E" | "g" | "G" | "a" | "A", Val::Int(b, p)) if double => {
                st.path.push(&not(p));
                self.nondet_used = true;
                self.event(st, &format!("print %{spec}"), &[to, &b.bv()], &tt());
            }
            _ => return Err(refuse()),
        }
        Ok(())
    }

    /// `print!` and friends: a template, and an array of value and formatting
    /// function pairs. Text without values has its length in place of the array.
    pub fn rust_print(&mut self, to: &str, args: &[Val], st: &mut State) -> Res<()> {
        let refuse = || String::from("this println! encoding");
        let [Val::Ptr(template), Val::Ptr(values)] = args else { return Err(refuse()) };
        let to = self.stream(to, st)?;
        self.notes.insert("both sides flush their output buffers at the same points".into());
        let byte = |x: &mut Self, k: u64, st: &mut State| -> Res<u8> {
            let c = x.read_cells(st, &Self::at(template, k), 1, 1, &tt())?;
            let (b, _) = x.plain_byte(&c[0])?;
            b.as_u64().map(|b| b as u8).ok_or_else(refuse)
        };
        if let [Target { base: Base::Caller(_), off, .. }] = values.targets.as_slice() {
            let n = off.as_u64().filter(|n| n & 1 == 1).ok_or_else(refuse)? >> 1;
            for (_, b) in self.bytes(template, &u64c(n), st)? {
                self.put(st, &to, &b, &tt());
            }
            return Ok(());
        }
        let mut at = 0;
        let mut next = 0;
        while at < MAX_TEMPLATE {
            let b = byte(self, at, st)?;
            at += 1;
            let mut number = |x: &mut Self, n: u64, st: &mut State| -> Res<u32> {
                let mut v = 0;
                for k in 0..n {
                    v |= u32::from(byte(x, at + k, st)?) << (8 * k);
                }
                at += n;
                Ok(v)
            };
            if b == 0 {
                return Ok(());
            }
            if b <= 0x80 {
                let n = if b == 0x80 { number(self, 2, st)?.into() } else { u64::from(b) };
                for k in 0..n {
                    let b = byte(self, at + k, st)?;
                    self.put(st, &to, &BV::from_u64(b.into(), 8), &tt());
                }
                at += n;
                continue;
            }
            // Widths that are themselves arguments are left out.
            if b & 0xf0 != 0xc0 {
                return Err(refuse());
            }
            let mut o = Options { flags: 0x6000_0020, width: 0, precision: None };
            if b & 1 != 0 {
                o.flags = number(self, 4, st)?;
            }
            if b & 2 != 0 {
                o.width = number(self, 2, st)? as usize;
            }
            if b & 4 != 0 {
                o.precision = Some(number(self, 2, st)? as usize);
            }
            if b & 8 != 0 {
                next = number(self, 2, st)?.into();
            }
            let field = |x: &mut Self, k: u64, st: &mut State| -> Res<Val> {
                let c = x.read_cells(st, &Self::at(values, next * 16 + k), 8, 8, &tt())?;
                x.decode(&Type::Ptr, &c, true)
            };
            let (Val::Ptr(value), Val::Ptr(code)) = (field(self, 0, st)?, field(self, 8, st)?) else { return Err(refuse()) };
            next += 1;
            let [Target { base: Base::Object(id), .. }] = code.targets.as_slice() else { return Err(refuse()) };
            let Kind::Function(name) = self.objects[*id as usize].kind.clone() else { return Err(refuse()) };
            let (ty, by) = formatter(&name).ok_or_else(|| format!("println! using {name}"))?;
            self.rust_value(&to, &value, &ty, &by, &o, st)?;
        }
        Err(refuse())
    }

    fn rust_value(&mut self, to: &BV, at: &Ptr, ty: &str, by: &str, o: &Options, st: &mut State) -> Res<()> {
        let refuse = || format!("println! of {ty} with {by}");
        let base = match by {
            "Display" | "Debug" => 'd',
            "LowerHex" => 'x',
            "UpperHex" => 'X',
            "Octal" => 'o',
            "Binary" => 'b',
            _ => return Err(refuse()),
        };
        let load = |x: &mut Self, t: Type, k: u64, st: &mut State| -> Res<Val> {
            let n = x.m.store_size(&t)?;
            let c = x.read_cells(st, &Self::at(at, k), n, n, &tt())?;
            let v = x.decode(&t, &c, true)?;
            st.path.push(&not(&v.poison()));
            Ok(v.sound())
        };
        let bits = |x: &mut Self, w: u32, st: &mut State| match load(x, Type::Int(w), 0, st)? {
            Val::Int(b, _) => Ok(b.bv()),
            _ => Err(refuse()),
        };
        let integer = |t: &str| -> Option<(bool, u32)> {
            let w = match &t.get(1..)? {
                &"size" => 64,
                w => w.parse().ok().filter(|w| [8, 16, 32, 64, 128].contains(w))?,
            };
            matches!(&t[..1], "i" | "u").then_some((&t[..1] == "i", w))
        };
        if ty == "&str" {
            if by != "Display" || !o.plain() {
                return Err(refuse());
            }
            let (Val::Ptr(p), Val::Int(n, _)) = (load(self, Type::Ptr, 0, st)?, load(self, Type::Int(64), 8, st)?) else { return Err(refuse()) };
            for (guard, b) in self.bytes(&p, &n.bv(), st)? {
                self.put(st, to, &b, &guard);
            }
            return Ok(());
        }
        if let Some(inner) = ty.strip_prefix('&') {
            let Val::Ptr(p) = load(self, Type::Ptr, 0, st)? else { return Err(refuse()) };
            return self.rust_value(to, &p, inner.strip_prefix("mut ").unwrap_or(inner), by, o, st);
        }
        if let Some((signed, w)) = integer(ty) {
            let v = bits(self, w, st)?;
            // Other bases show the bits of a negative number.
            self.print_number(to, &o.layout(base)?, &v, signed && base == 'd', st);
            return Ok(());
        }
        match ty {
            "f32" | "f64" if base == 'd' => {
                let v = bits(self, if ty == "f32" { 32 } else { 64 }, st)?;
                let layout = o.layout('d')?;
                match o.precision {
                    // Rust pads infinities with zeros differently.
                    Some(d) if !layout.zeros => self.print_fixed(to, &layout, d, &v, "NaN", st),
                    p => {
                        self.nondet_used = true;
                        self.event(st, &format!("{} shortest {ty} {by} {p:?}", layout.name()), &[to, &v], &tt());
                    }
                }
            }
            "bool" if base == 'd' && o.plain() => {
                let v = not(&eq(&bits(self, 8, st)?, &BV::from_u64(0, 8)));
                self.put_text(to, "true", &v, st);
                self.put_text(to, "false", &not(&v), st);
            }
            "char" if by == "Display" && o.plain() => {
                let c = bits(self, 32, st)?;
                let part = |lo: u32, n: u32, tag: u64| {
                    let low = bv1(&c, |c| bv1(c, |c| c.extract(lo + n - 1, lo)));
                    bv2(&BV::from_u64(tag >> n, 8 - n), &low, |t, l| t.concat(l))
                };
                let below = |n: u64| ult(&c, &BV::from_u64(n, 32));
                let (one, two, three) = (below(0x80), below(0x800), below(0x1_0000));
                let first = ite(&one, &part(0, 7, 0), &ite(&two, &part(6, 5, 0xc0), &ite(&three, &part(12, 4, 0xe0), &part(18, 3, 0xf0))));
                self.put(st, to, &first, &tt());
                self.put(st, to, &part(12, 6, 0x80), &not(&three));
                self.put(st, to, &part(6, 6, 0x80), &not(&two));
                self.put(st, to, &part(0, 6, 0x80), &not(&one));
            }
            _ => return Err(refuse()),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layouts_match_the_real_thing() {
        let l = |f: &dyn Fn(&mut Layout)| {
            let mut l = Layout::plain('d');
            f(&mut l);
            l
        };
        assert_eq!(l(&|l| l.width = 5).render(true, 42), format!("{:5}", -42));
        assert_eq!(l(&|l| (l.width, l.zeros) = (6, true)).render(true, 42), format!("{:06}", -42));
        assert_eq!(l(&|l| (l.width, l.side, l.fill) = (7, Side::Center, '*')).render(false, 42), format!("{:*^7}", 42));
        assert_eq!(l(&|l| (l.width, l.side) = (7, Side::Left)).render(false, 42), format!("{:<7}", 42));
        assert_eq!(l(&|l| (l.base, l.prefix) = ('x', Some(true))).render(false, 0), format!("{:#x}", 0));
        assert_eq!(l(&|l| (l.base, l.prefix) = ('x', Some(false))).render(false, 0), "0");
        assert_eq!(l(&|l| l.plus = true).render(false, 7), format!("{:+}", 7));
        assert_eq!(l(&|l| (l.base, l.plus, l.prefix) = ('x', true, Some(true))).tidy().render(false, 255), format!("{:+#x}", 255));
        assert_eq!(l(&|l| (l.width, l.digits) = (1, Some(0))).tidy().render(false, 0), " ");
    }

    #[test]
    fn rust_names() {
        assert_eq!(rust_stream("_RNvNtNtCs8ZKwes1zzDd_3std2io5stdio6__print"), Some("stdout"));
        let of = |n| formatter(n).map(|(a, b)| format!("{a} {b}"));
        assert_eq!(of("_RNvXs9_NtNtNtCskADBYZwJmSU_4core3fmt3num3implNtB9_7Display3fmt").as_deref(), Some("i32 Display"));
        assert_eq!(of("_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCsc1yz7qNrWgp_14rustc_demangle").as_deref(), Some("&str Display"));
        assert_eq!(of("_RNvXsv_NtNtCskADBYZwJmSU_4core3fmt3numlNtB7_8LowerHex3fmt").as_deref(), Some("i32 LowerHex"));
        assert_eq!(of("_ZN4core3fmt3num3imp52_$LT$impl$u20$core..fmt..Display$u20$for$u20$i32$GT$3fmt17h0123456789abcdefE").as_deref(), Some("i32 Display"));
    }
}
