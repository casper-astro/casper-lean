//! A bounded interpreter for the constant subset of MATLAB mask expressions.
//! No callbacks, general function application, file access or code execution.
use crate::slx::Params;
use num_bigint::BigInt;
use num_rational::BigRational as Rat;
use num_traits::{Signed, ToPrimitive, Zero};
use std::{fmt, sync::Arc};

const MAX_BITS: u64 = 4096;
const MAX_ITEMS: usize = 65536;
const MAX_DEPTH: usize = 48;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    UnresolvedVar(String),
    Cycle(String),
    Invalid(&'static str),
    Limit,
}
use Error::*;
type Result<T> = std::result::Result<T, Error>;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnresolvedVar(n) => write!(f, "UnresolvedVar({n})"),
            Cycle(n) => write!(f, "cyclic mask reference to {n}"),
            Invalid(s) => f.write_str(s),
            Limit => f.write_str("constant expression exceeds evaluation limits"),
        }
    }
}
impl std::error::Error for Error {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Number(Rat),
    Bool(bool),
    Text(String),
    // Row-major elements and the maximum dimension (MATLAB length).
    Array(Vec<Value>, usize),
}
use Value::*;

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Number(n) => write!(f, "{n}"),
            Bool(b) => write!(f, "{b}"),
            Text(s) => write!(f, "'{}'", s.replace('\'', "''")),
            Array(xs, _) => write!(
                f,
                "[{}]",
                xs.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
        }
    }
}

impl Value {
    pub fn number(&self) -> Result<Rat> {
        match self {
            Number(n) => Ok(n.clone()),
            Text(s) if s == "on" || s == "off" => Ok(Rat::from_integer(u8::from(s == "on").into())),
            Bool(b) => Ok(Rat::from_integer(u8::from(*b).into())),
            Array(xs, _) if xs.len() == 1 => xs[0].number(),
            _ => Err(Invalid("expected a scalar number")),
        }
    }
    pub fn integer(&self) -> Result<BigInt> {
        let n = self.number()?;
        if !n.is_integer() {
            return Err(Invalid("expected an integer"));
        }
        Ok(n.to_integer())
    }
    pub fn flag(&self) -> Result<bool> {
        match self {
            Text(s) if s == "on" || s == "off" => Ok(s == "on"),
            _ => match self.integer()?.to_u8() {
                Some(n @ 0..=1) => Ok(n == 1),
                _ => Err(Invalid("expected on/off or 0/1")),
            },
        }
    }
    fn text(&self) -> Result<&str> {
        if let Text(s) = self {
            Ok(s)
        } else {
            Err(Invalid("expected a string"))
        }
    }
}

fn checked(n: Rat) -> Result<Value> {
    if n.numer().bits().max(n.denom().bits()) > MAX_BITS {
        Err(Limit)
    } else {
        Ok(Number(n))
    }
}
fn integer(n: impl Into<BigInt>) -> Result<Value> {
    checked(Rat::from_integer(n.into()))
}

pub fn identifier(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Expressions are evaluated in the scope in which a binding was defined.
/// A mask parameter named `n` can itself refer to an outer `n`.
#[derive(Clone, Debug, Default)]
pub struct Scope(Vec<Arc<Params>>);

impl Scope {
    pub fn child(&self, vars: Params) -> Self {
        let mut s = self.clone();
        if !vars.is_empty() {
            s.0.push(Arc::new(vars))
        }
        s
    }
    pub fn flattened(&self) -> Params {
        self.0
            .iter()
            .flat_map(|m| m.iter().map(|(k, v)| (k.clone(), v.clone())))
            .collect()
    }
    fn binding(&self, name: &str, end: usize) -> Option<(usize, &str)> {
        self.0[..end]
            .iter()
            .enumerate()
            .rev()
            .find_map(|(i, m)| Some((i, m.get(name)?.as_str())))
    }
    pub fn contains(&self, name: &str) -> bool {
        self.binding(name, self.0.len()).is_some()
    }
    // Popup values such as "Signed" are strings even without MATLAB quotes.
    pub fn popup<'a>(&'a self, mut s: &'a str) -> Result<&'a str> {
        let mut end = self.0.len();
        for _ in 0..MAX_DEPTH {
            let Some((i, v)) = self.binding(s, end) else {
                return Ok(s);
            };
            end = if s == v.trim() { i } else { i + 1 };
            s = v.trim();
        }
        Err(Cycle(s.to_owned()))
    }
    pub fn eval(&self, s: &str) -> Result<Value> {
        let mut budget = Budget {
            remaining: MAX_ITEMS * 4,
            stack: vec![],
        };
        Parser::run(s, self, self.0.len(), &mut budget, 0)
    }
}

pub fn eval(input: &str, vars: &Params) -> Result<Value> {
    Scope::default().child(vars.clone()).eval(input)
}

struct Budget {
    remaining: usize,
    stack: Vec<(usize, String)>,
}
impl Budget {
    fn spend(&mut self, n: usize) -> Result<()> {
        self.remaining = self.remaining.checked_sub(n).ok_or(Limit)?;
        Ok(())
    }
}
struct Parser<'a, 'b> {
    rest: &'a str,
    scope: &'a Scope,
    end: usize,
    budget: &'b mut Budget,
}

impl Parser<'_, '_> {
    fn run(s: &str, scope: &Scope, end: usize, budget: &mut Budget, depth: usize) -> Result<Value> {
        budget.spend(s.len())?;
        let mut p = Parser {
            rest: s,
            scope,
            end,
            budget,
        };
        let v = p.expr(0, false, depth)?;
        if !p.rest.trim().is_empty() {
            return Err(Invalid("unexpected trailing input"));
        }
        Ok(v)
    }
    fn take(&mut self, s: &str) -> bool {
        if let Some(rest) = self.rest.strip_prefix(s) {
            self.rest = rest;
            true
        } else {
            false
        }
    }
    fn space(&mut self) -> bool {
        let old = self.rest.len();
        self.rest = self.rest.trim_start();
        old != self.rest.len()
    }
    // MATLAB powers bind more tightly than unary signs and associate left.
    fn expr(&mut self, min: u8, vector: bool, depth: usize) -> Result<Value> {
        if depth >= MAX_DEPTH {
            return Err(Limit);
        }
        self.space();
        let mut lhs = if self.rest.starts_with(['+', '-', '~']) {
            let op = &self.rest[..1];
            self.rest = &self.rest[1..];
            let v = self.expr(5, vector, depth + 1)?;
            unary(op, &v, self.budget)?
        } else {
            self.atom(depth + 1)?
        };
        loop {
            let before = self.rest;
            let spaced = self.space();
            let Some(op) = [".^", ".*", "./", "^", "*", "/", "+", "-"]
                .into_iter()
                .find(|op| self.rest.starts_with(op))
            else {
                self.rest = before;
                break;
            };
            let power = match op {
                "+" | "-" => 1,
                "*" | "/" | ".*" | "./" => 3,
                _ => 6,
            };
            if power < min
                || (vector
                    && spaced
                    && power == 1
                    && !self.rest[1..].starts_with(char::is_whitespace))
            {
                self.rest = before;
                break;
            }
            self.rest = &self.rest[op.len()..];
            let rhs = self.expr(power + 1, vector, depth + 1)?;
            lhs = binary(op, &lhs, &rhs, self.budget)?;
        }
        // A colon range binds below addition (e.g. [0:2^10-1]).
        if min == 0 && self.rest.trim_start().starts_with(':') {
            self.space();
            self.take(":");
            let first = self.expr(1, vector, depth + 1)?.number()?;
            let (step, end) = if self.rest.trim_start().starts_with(':') {
                self.space();
                self.take(":");
                (first, self.expr(1, vector, depth + 1)?.number()?)
            } else {
                (Rat::from_integer(1.into()), first)
            };
            if step.is_zero() {
                return Err(Invalid("zero range step"));
            }
            let start = lhs.number()?;
            let len = ((end - &start) / &step).floor().to_integer() + BigInt::from(1);
            let len = len
                .max(BigInt::zero())
                .to_usize()
                .filter(|n| *n <= MAX_ITEMS)
                .ok_or(Limit)?;
            self.budget.spend(len)?;
            let xs = (0..len)
                .map(|i| checked(&start + &step * BigInt::from(i)))
                .collect::<Result<_>>()?;
            return Ok(Array(xs, len));
        }
        Ok(lhs)
    }
    fn atom(&mut self, depth: usize) -> Result<Value> {
        if self.take("(") {
            let v = self.expr(0, false, depth)?;
            self.space();
            if !self.take(")") {
                return Err(Invalid("missing closing parenthesis"));
            }
            return Ok(v);
        }
        if self.take("[") {
            let mut xs = vec![];
            self.space();
            if self.take("]") {
                return Ok(Array(xs, 0));
            }
            loop {
                let v = self.expr(0, true, depth)?;
                match v {
                    Array(v, _) => xs.extend(v),
                    _ => xs.push(v),
                }
                if xs.len() > MAX_ITEMS {
                    return Err(Limit);
                }
                let spaced = self.space();
                if self.take("]") {
                    break;
                }
                if !self.take(",") && !spaced {
                    return Err(Invalid("expected vector separator or ]"));
                }
            }
            let len = xs.len();
            return Ok(Array(xs, len));
        }
        if self.take("'") {
            let mut s = String::new();
            loop {
                let Some((v, rest)) = self.rest.split_once('\'') else {
                    return Err(Invalid("unterminated string"));
                };
                s.push_str(v);
                self.rest = rest;
                if !self.take("'") {
                    break;
                }
                s.push('\'');
            }
            return Ok(Text(s));
        }
        if self
            .rest
            .starts_with(|c: char| c.is_ascii_digit() || c == '.')
        {
            return self.literal();
        }
        let len = self
            .rest
            .bytes()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
            .count();
        if len == 0 {
            return Err(Invalid("expected a literal or identifier"));
        }
        let name = &self.rest[..len];
        self.rest = &self.rest[len..];
        let before = self.rest;
        self.space();
        if self.take("(") {
            let mut args = vec![];
            self.space();
            if !self.take(")") {
                loop {
                    args.push(self.expr(0, false, depth)?);
                    self.space();
                    if self.take(")") {
                        break;
                    }
                    if !self.take(",") {
                        return Err(Invalid("expected , or )"));
                    }
                }
            }
            return call(name, &args, self.budget);
        }
        self.rest = before;
        match name {
            "on" | "true" => return Ok(Bool(true)),
            "off" | "false" => return Ok(Bool(false)),
            _ => {}
        }
        let Some((mut i, mut s)) = self.scope.binding(name, self.end) else {
            return Err(UnresolvedVar(name.into()));
        };
        let stack = &mut self.budget.stack;
        if stack.last().is_some_and(|(j, n)| *j == i && n == name)
            && let Some(outer) = self.scope.binding(name, i)
        {
            (i, s) = outer
        }
        if stack.iter().any(|(j, n)| *j == i && n == name) {
            return Err(Cycle(name.into()));
        }
        stack.push((i, name.into()));
        let result = Self::run(s, self.scope, i + 1, self.budget, depth);
        self.budget.stack.pop();
        result
    }
    fn digits(&mut self) -> &str {
        let n = self.rest.bytes().take_while(u8::is_ascii_digit).count();
        let (digits, rest) = self.rest.split_at(n);
        self.rest = rest;
        digits
    }
    fn literal(&mut self) -> Result<Value> {
        let mut digits = self.digits().to_string();
        let mut exp = 0i32;
        if ![".^", ".*", "./"].iter().any(|s| self.rest.starts_with(s)) && self.take(".") {
            let frac = self.digits();
            exp = -(frac.len() as i32);
            digits.push_str(frac)
        }
        if self.take("e") || self.take("E") {
            let sign = if self.take("-") {
                -1
            } else {
                self.take("+");
                1
            };
            let e = self
                .digits()
                .parse::<i32>()
                .map_err(|_| Invalid("invalid exponent"))?;
            exp = exp.checked_add(sign * e).ok_or(Limit)?;
        }
        if digits.len() > 1250 || exp.unsigned_abs() > 1250 {
            return Err(Limit);
        }
        let mantissa = digits
            .parse::<BigInt>()
            .map_err(|_| Invalid("invalid decimal"))?;
        checked(Rat::from_integer(mantissa) * Rat::from_integer(10.into()).pow(exp))
    }
}

fn unary(op: &str, v: &Value, budget: &mut Budget) -> Result<Value> {
    if let Array(xs, l) = v {
        budget.spend(xs.len())?;
        return Ok(Array(
            xs.iter()
                .map(|v| unary(op, v, budget))
                .collect::<Result<_>>()?,
            *l,
        ));
    }
    let n = v.number()?;
    match op {
        "+" => checked(n),
        "-" => checked(-n),
        "~" => Ok(Bool(n.is_zero())),
        "floor" => integer(n.floor().to_integer()),
        "ceil" => integer(n.ceil().to_integer()),
        "round" => integer(n.round().to_integer()),
        "abs" => checked(n.abs()),
        "nextpow2" | "log2" => {
            if op == "nextpow2" && n.is_zero() {
                return integer(0);
            }
            if op == "log2" && !n.is_positive() {
                return Err(Invalid("log2 requires a positive number"));
            }
            let n = n.abs();
            let e = n.numer().bits() as i32 - n.denom().bits() as i32;
            let base = Rat::from_integer(2.into()).pow(e);
            if op == "nextpow2" || n == base {
                return integer(e + i32::from(n > base));
            }
            let x = (n / base).to_f64().ok_or(Limit)?.log2() + f64::from(e);
            checked(Rat::from_float(x).ok_or(Limit)?)
        }
        _ => Err(Invalid("unsupported function")),
    }
}

fn binary(op: &str, a: &Value, b: &Value, budget: &mut Budget) -> Result<Value> {
    if let Array(xs, l) = a {
        budget.spend(xs.len())?;
        if let Array(ys, m) = b {
            if xs.len() != ys.len() || l != m || matches!(op, "*" | "/" | "^") {
                return Err(Invalid("incompatible array operation"));
            }
            return Ok(Array(
                xs.iter()
                    .zip(ys)
                    .map(|(x, y)| binary(op, x, y, budget))
                    .collect::<Result<_>>()?,
                *l,
            ));
        }
        if op == "^" {
            return Err(Invalid("use .^ for vectors"));
        }
        return Ok(Array(
            xs.iter()
                .map(|x| binary(op, x, b, budget))
                .collect::<Result<_>>()?,
            *l,
        ));
    }
    if let Array(ys, l) = b {
        budget.spend(ys.len())?;
        if matches!(op, "/" | "^") {
            return Err(Invalid("use element-wise vector operators"));
        }
        return Ok(Array(
            ys.iter()
                .map(|y| binary(op, a, y, budget))
                .collect::<Result<_>>()?,
            *l,
        ));
    }
    let (x, y) = (a.number()?, b.number()?);
    checked(match op {
        "+" => x + y,
        "-" => x - y,
        "*" | ".*" => x * y,
        "/" | "./" | "mod" | "rem" if y.is_zero() => return Err(Invalid("division by zero")),
        "/" | "./" => x / y,
        "^" | ".^" => {
            if x.is_zero() && y.is_negative() {
                return Err(Invalid("division by zero"));
            }
            if !y.is_integer() {
                let f = x.to_f64().ok_or(Limit)?.powf(y.to_f64().ok_or(Limit)?);
                return checked(Rat::from_float(f).ok_or(Invalid("non-real or non-finite power"))?);
            }
            let e = y.to_integer().to_i32().ok_or(Limit)?;
            let bits = x.numer().bits().max(x.denom().bits());
            if u64::from(e.unsigned_abs()) * bits > 2 * MAX_BITS {
                return Err(Limit);
            }
            x.pow(e)
        }
        "min" => x.min(y),
        "max" => x.max(y),
        "mod" => &x - (&x / &y).floor() * y,
        "rem" => &x - (&x / &y).trunc() * y,
        "bitand" | "bitor" | "bitxor" | "bitshift" => {
            let (x, y) = (a.integer()?, b.integer()?);
            if x.is_negative() || (op != "bitshift" && y.is_negative()) {
                return Err(Invalid("negative bit operand"));
            }
            return integer(match op {
                "bitand" => x & y,
                "bitor" => x | y,
                "bitxor" => x ^ y,
                _ => {
                    let k = y.to_i32().ok_or(Limit)?;
                    if k.unsigned_abs() > MAX_BITS as u32 {
                        return Err(Limit);
                    }
                    if k < 0 { x >> -k } else { x << k }
                }
            });
        }
        _ => return Err(Invalid("unsupported binary operator")),
    })
}

fn call(name: &str, args: &[Value], budget: &mut Budget) -> Result<Value> {
    match (name, args) {
        ("dec2hex", [n] | [n, _]) => {
            let n = n.integer()?;
            let width = args
                .get(1)
                .map(Value::integer)
                .transpose()?
                .unwrap_or_default();
            if n.is_negative() || width.is_negative() {
                return Err(Invalid("dec2hex requires non-negative integers"));
            }
            // Match the radix string limit in hex2dec, including any padding.
            let width = width
                .to_usize()
                .filter(|&w| w <= MAX_BITS as usize)
                .ok_or(Limit)?;
            let digits = n.bits().max(1).div_ceil(4) as usize;
            budget.spend(width.max(digits))?;
            Ok(Text(format!("{n:0width$X}")))
        }
        ("hex2dec" | "bin2dec", [s]) => {
            let s = s.text()?.trim();
            if s.len() > MAX_BITS as usize {
                return Err(Limit);
            }
            let radix = if name == "hex2dec" { 16 } else { 2 };
            if !s.chars().all(|c| c.is_digit(radix)) {
                return Err(Invalid("invalid radix digits"));
            }
            integer(BigInt::parse_bytes(s.as_bytes(), radix).ok_or(Invalid("empty radix string"))?)
        }
        ("strcmp" | "strcmpi", [a, b]) => {
            let (a, b) = (a.text()?, b.text()?);
            Ok(Bool(if name == "strcmpi" {
                a.to_lowercase() == b.to_lowercase()
            } else {
                a == b
            }))
        }
        ("length" | "numel", [v]) => integer(match v {
            Array(xs, len) if name == "length" && !xs.is_empty() => *len,
            Array(xs, _) => xs.len(),
            Text(s) => s.chars().count(),
            _ => 1,
        }),
        ("zeros" | "ones", dims) => {
            let vector = matches!(dims, [Array(..)]);
            let dims = match dims {
                [Array(xs, _)] => xs.as_slice(),
                _ => dims,
            };
            let mut count = 1usize;
            let mut max = 0;
            for d in dims {
                let n = d.integer()?.to_usize().ok_or(Limit)?;
                count = count.checked_mul(n).ok_or(Limit)?;
                max = max.max(n)
            }
            if dims.len() == 1 && !vector {
                count = count.checked_mul(count).ok_or(Limit)?
            }
            if count > MAX_ITEMS {
                return Err(Limit);
            }
            budget.spend(count)?;
            Ok(Array(
                vec![integer(u8::from(name == "ones"))?; count],
                max.max(1),
            ))
        }
        ("min" | "max", [Array(xs, _)]) => {
            let mut vals = xs.iter();
            let first = vals.next().ok_or(Invalid("empty reduction"))?;
            vals.try_fold(first.clone(), |a, b| binary(name, &a, b, budget))
        }
        ("min" | "max", [v]) => checked(v.number()?),
        ("min" | "max" | "mod" | "rem" | "bitshift" | "bitand" | "bitor" | "bitxor", [a, b]) => {
            binary(name, a, b, budget)
        }
        ("floor" | "ceil" | "round" | "abs" | "nextpow2" | "log2", [v]) => unary(name, v, budget),
        _ => Err(Invalid("unsupported function or argument count")),
    }
}

impl serde::Serialize for Scope {
    fn serialize<S: serde::Serializer>(
        &self,
        serializer: S,
    ) -> std::result::Result<S::Ok, S::Error> {
        self.flattened().serialize(serializer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matlab_arithmetic_is_exact_and_bounded() {
        let env = Params::from([("n".into(), "4".into()), ("k".into(), "2^(n-1)".into())]);
        for (source, expected) in [
            ("-2^2 + +k", "4"),
            ("2^3^2", "64"),
            ("2^-3", "1/8"),
            ("(0.1+2e-1)*10", "3"),
            ("1./4 + .5", "3/4"),
            ("hex2dec('123456789abc')", "20015998343868"),
            ("bin2dec('1011')", "11"),
            ("hex2dec('FFFFFFFFFFFFFFFF')+1", "18446744073709551616"),
            ("192*(2^24)+168*(2^16)+5*2^8+20", "3232236820"),
            ("floor(-1/2)", "-1"),
            ("ceil(log2(9))", "4"),
            ("round(-2.5)", "-3"),
            ("abs(-2)", "2"),
            ("nextpow2(-9)", "4"),
            ("nextpow2(0.25)", "-2"),
            ("min([3, 4, -2])", "-2"),
            ("max(1,2)", "2"),
            ("mod(-5,3)", "1"),
            ("rem(-5,3)", "-2"),
            ("mod(5,-3)", "-1"),
            ("bitshift(3,4)", "48"),
            ("bitshift(19,-2)", "4"),
            ("bitand(7,2)", "2"),
            ("bitor(5,3)", "7"),
            ("bitxor(5,3)", "6"),
            ("[1 2 -3].^2 .* [2,3,4] ./ 2", "[1 6 18]"),
            ("length(zeros(2,4))", "4"),
            ("numel(ones(3))", "9"),
            ("ones(1,3)+[0 1 2]", "[1 2 3]"),
            ("numel([0:2^10-1])", "1024"),
            ("[6:-2:0]", "[6 4 2 0]"),
            ("strcmp('a''b','a''b')", "true"),
            ("strcmpi('On','on')", "true"),
            ("~false", "true"),
            ("~'off'", "true"),
        ] {
            assert_eq!(
                eval(source, &env).unwrap().to_string(),
                expected,
                "{source}"
            );
        }
        for bad in [
            "system('bad')",
            "1; exit",
            "2^999999999",
            "zeros(999999)",
            "[1 2",
            "1/0",
            "1e99999",
            "~",
            "log2(-1)",
            "x(2)",
            "[1:9999999]",
            "2^(2^50)",
        ] {
            assert!(eval(bad, &env).is_err(), "{bad}");
        }
        assert_eq!(eval(&"-".repeat(10_000), &env), Err(Error::Limit));
    }

    #[test]
    fn dec2hex_returns_bounded_uppercase_text() {
        let env = Params::new();
        for (source, expected) in [
            ("dec2hex(0)", "0"),
            ("dec2hex(255, 0)", "FF"),
            ("dec2hex(2^12-1, 2)", "FFF"),
            ("dec2hex(171, 2+2)", "00AB"),
            ("dec2hex(2^64+15)", "1000000000000000F"),
        ] {
            assert_eq!(eval(source, &env), Ok(Text(expected.into())), "{source}");
        }
        assert_eq!(eval("hex2dec(dec2hex(171, 4))", &env), integer(171));
        for bad in [
            "dec2hex()",
            "dec2hex(1,2,3)",
            "dec2hex(-1)",
            "dec2hex(1.5)",
            "dec2hex(1,-1)",
            "dec2hex(1,1/2)",
            "dec2hex([1 2])",
        ] {
            assert!(matches!(eval(bad, &env), Err(Invalid(_))), "{bad}");
        }
        assert_eq!(eval("dec2hex(1,999999)", &env), Err(Limit));
        assert_eq!(eval("dec2hex(1,2^100)", &env), Err(Limit));
    }

    #[test]
    fn lexical_bindings_and_cycles() {
        let scope = Scope::default()
            .child(Params::from([("width".into(), "5".into())]))
            .child(Params::from([
                ("width".into(), "width+1".into()),
                ("size".into(), "2^width".into()),
            ]))
            .child(Params::from([("width".into(), "2".into())]));
        assert_eq!(scope.eval("size+width").unwrap().to_string(), "66");
        assert_eq!(
            scope.eval("local_ip+1"),
            Err(UnresolvedVar("local_ip".into()))
        );
        let cycle = Params::from([("a".into(), "b+1".into()), ("b".into(), "a".into())]);
        assert!(matches!(eval("a", &cycle), Err(Cycle(_))));
    }
}
