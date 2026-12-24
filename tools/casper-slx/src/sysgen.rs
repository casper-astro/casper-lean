//! Lower literal, supported SysGen modes to Casper.HW.Prim.
use crate::stages::Output;
use crate::{
    expr::Value,
    lean::{list, pairs, quote},
    params::Fields,
    slx::{Block, Kind},
};
use anyhow::{Result, bail, ensure};
use num_bigint::BigInt;
use num_traits::{One, Signed};

pub(crate) fn arith(p: &Fields) -> Result<&'static str> {
    match p.get("arith_type")? {
        "Unsigned" => Ok(".unsigned"),
        "Signed" | "Signed  (2's comp)" | "Signed (2's comp)" => Ok(".signed"),
        a => bail!("unsupported arith_type={a:?}"),
    }
}

pub(crate) fn ty(p: &Fields) -> Result<String> {
    if p.get("arith_type")? == "Boolean" {
        return Ok("{ w := 1, bool := true }".into());
    }
    Ok(format!(
        "{{ w := {}, arith := {}, bp := {} }}",
        p.nat("n_bits")?,
        arith(p)?,
        p.int("bin_pt")?
    ))
}

fn ovf(p: &Fields) -> Result<&'static str> {
    match p.get("overflow")? {
        "Wrap" => Ok(".wrap"),
        "Saturate" => Ok(".saturate"),
        o => bail!("unsupported overflow={o:?}"),
    }
}

fn precision(p: &Fields) -> Result<String> {
    let q = match p.get("quantization")? {
        "Truncate" => "truncate",
        "Round  (unbiased: +/- Inf)" => "roundInf",
        "Round  (unbiased: Even Values)" => "roundEven",
        "Round  (unbiased: Zero)" => "roundZero",
        "Round  (unbiased: Odd Values)" => "roundOdd",
        "Round  (biased: Up)" => "roundUp",
        "Round  (biased: Down)" => "roundDown",
        v => bail!("unsupported quantization={v:?}"),
    };
    Ok(format!(
        "{} {} ({}) .{q} {} {}",
        arith(p)?,
        p.nat("n_bits")?,
        p.int("bin_pt")?,
        ovf(p)?,
        p.nat("latency")?
    ))
}

fn raw(value: &Value, bp: i32) -> Result<BigInt> {
    ensure!(bp.unsigned_abs() <= 4096, "binary point too large");
    let scaled = value.number()? * num_rational::BigRational::from_integer(2.into()).pow(bp);
    ensure!(
        scaled.is_integer(),
        "non-integral raw value {value} at binary point {bp}"
    );
    Ok(scaled.to_integer())
}

fn constant(p: &Fields) -> Result<String> {
    let a = p.get("arith_type")?;
    let bp = if a == "Boolean" { 0 } else { p.int("bin_pt")? };
    let raw = raw(&p.value("const")?, bp)?;
    Ok(format!(
        ".constant {} ({raw}) {} (some {})",
        ty(p)?,
        quote(p.raw("const")?),
        quote(a)
    ))
}

/// Exact hardware representation for a literal Simulink Constant. Inherited
/// numeric literals use the smallest lossless fixed-point word.
pub(crate) fn literal(p: &Fields) -> Result<(String, String, Output)> {
    let v = p.value("Value")?;
    let n = v.number()?;
    let bp = n.denom().bits() - 1;
    ensure!(
        *n.denom() == BigInt::one() << bp,
        "constant is not representable in binary fixed point"
    );
    let r = n.numer();
    let dtype = p.0.get("OutDataTypeStr").map_or("", |s| s.trim());
    let (ty, out) = if dtype == "boolean" || (matches!(v, Value::Bool(_)) && dtype.is_empty()) {
        v.flag()?;
        ("{ w := 1, bool := true }".into(), Output::Flag)
    } else {
        let (w, signed) = if let Some(bits) = dtype.trim_start_matches('u').strip_prefix("int") {
            let w = bits.parse::<u32>()?;
            let signed = dtype.starts_with('i');
            ensure!(
                matches!(w, 8 | 16 | 32 | 64) && bp == 0,
                "unsupported integer type or fractional value"
            );
            let limit = BigInt::one() << (w - u32::from(signed));
            ensure!(
                r < &limit
                    && if signed {
                        r >= &-limit
                    } else {
                        !r.is_negative()
                    },
                "constant outside {dtype}"
            );
            (u64::from(w), signed)
        } else {
            ensure!(
                dtype.is_empty() || dtype.starts_with("Inherit:") || dtype == "double",
                "unsupported Constant type {dtype:?}"
            );
            let w = if r.is_negative() {
                (!r).bits() + 1
            } else {
                r.bits().max(1)
            };
            (w, r.is_negative())
        };
        let a = if signed { "signed" } else { "unsigned" };
        (
            format!("{{ w := {w}, arith := .{a}, bp := {bp} }}"),
            if !signed && bp == 0 {
                Output::Packed(w)
            } else {
                Output::Fixed(w as u32, bp as i32, signed)
            },
        )
    };
    Ok((
        format!(".constant {ty} ({r}) {}", quote(p.raw("Value")?)),
        ty,
        out,
    ))
}

fn memory(b: &Block, p: &Fields, dual: bool) -> Result<String> {
    let depth = p.nat("depth")?;
    let latency = p.nat("latency")?;
    let distributed = match p.get("distributed_mem")? {
        "Distributed memory" => true,
        "Block RAM" => false,
        v => bail!("unsupported ROM storage {v:?}"),
    };
    let init = p.value("initVector")?;
    let xs = match &init {
        Value::Array(xs, _) => xs.as_slice(),
        v => std::slice::from_ref(v),
    };
    ensure!(
        depth > 0 && xs.len() <= depth as usize,
        "invalid memory depth or initialization length"
    );
    let bp = p.int("bin_pt")?;
    let w = p.nat("n_bits")?;
    ensure!((1..=4096).contains(&w), "invalid memory width");
    let limit = BigInt::one() << w;
    let signed = arith(p)? == ".signed";
    let words = xs
        .iter()
        .map(|x| {
            let r = raw(x, bp)?;
            let bound = &limit >> u32::from(signed);
            ensure!(
                r < bound
                    && if signed {
                        r >= -bound
                    } else {
                        !r.is_negative()
                    },
                "memory word outside declared type"
            );
            Ok(if r.is_negative() { r + &limit } else { r }.to_string())
        })
        .collect::<Result<Vec<_>>>()?;
    let ty = ty(p)?;
    let table = list(words);
    // The current_map feedback ROM in reorder powers up before its address.
    if !dual && b.name == "current_map" {
        ensure!(xs.len() == depth as usize, "incomplete current_map");
        return Ok(format!(
            ".romLoop {table} {ty} {latency} {}",
            pairs(&b.params)
        ));
    }
    let ctor = if dual { "dualPortRam" } else { "rom" };
    Ok(format!(
        ".{ctor} {depth} {latency} {ty} #{table} {} {} {distributed}",
        quote(p.raw("depth")?),
        quote(p.raw("initVector")?)
    ))
}

pub(crate) fn slice_width(p: &Fields) -> Result<(u32, bool)> {
    let n = p.nat("nbits")?;
    ensure!(n > 0, "Slice width must be positive");
    // SysGen can retain a checked Boolean option after the slice is widened.
    Ok((n, n == 1 && p.flag("boolean_output")?))
}

fn slice(p: &Fields) -> Result<String> {
    match p.get("mode")? {
        "Upper Bit Location + Width" => {
            let (n, bo) = slice_width(p)?;
            p.require("base1", "MSB of Input")?;
            Ok(format!(".sliceU {n} ({}) {bo}", p.int("bit1")?))
        }
        "Lower Bit Location + Width" => {
            let (n, bo) = slice_width(p)?;
            let msb = match p.get("base0")? {
                "MSB of Input" => true,
                "LSB of Input" => false,
                v => bail!("unsupported base0={v:?}"),
            };
            Ok(format!(".sliceL {n} ({}) {bo} {msb}", p.int("bit0")?))
        }
        "Two Bit Locations" => {
            ensure!(
                !p.flag("boolean_output")?,
                "unsupported Slice mode=\"Two Bit Locations\", boolean_output=true"
            );
            p.require("base1", "MSB of Input")?;
            p.require("base0", "LSB of Input")?;
            Ok(format!(".sliceT ({}) ({})", p.int("bit1")?, p.int("bit0")?))
        }
        v => bail!("unsupported Slice mode={v:?}"),
    }
}

pub fn primitive(b: &Block, scope: &crate::expr::Scope) -> Result<String> {
    lower(b, scope, false)
}

pub(crate) fn inline_primitive(b: &Block, scope: &crate::expr::Scope) -> Result<String> {
    lower(b, scope, true)
}

fn lower(b: &Block, scope: &crate::expr::Scope, inline: bool) -> Result<String> {
    match b.kind {
        Kind::Inport => return Ok(format!(".inport {}", b.port()?)),
        Kind::Outport => return Ok(format!(".outport {}", b.port()?)),
        Kind::Sysgen => {}
        Kind::Constant => return Ok(literal(&Fields(&b.params, scope))?.0),
        Kind::Sink => {
            return Ok(format!(
                ".sink {} {}",
                quote(b.reference()),
                pairs(&b.params)
            ));
        }
        Kind::Annotation => return Ok(format!(".inert {}", quote(b.reference()))),
        _ => bail!("no saved implementation for {}", b.reference()),
    }
    let op = b.sysgen_op();
    let p = Fields(&b.params, scope);
    let enabled =
        !matches!(op, "Register" | "Counter") && b.params.contains_key("en") && p.flag("en")?;
    if matches!(op, "AddSub" | "Mult") && b.params.contains_key("quantization") {
        ensure!(
            p.get("quantization")? != "Round  (unbiased: Even Values)",
            "{op} does not support direct even rounding, use Convert"
        );
    }
    if enabled {
        // Positive-latency enabled Delay still needs a stateful implementation.
        // Prim.enabled only wraps combinational primitives.
        ensure!(
            op != "Delay" || p.nat("latency")? > 0,
            "enabled Delay requires positive latency"
        );
        ensure!(
            matches!(
                op,
                "Logical"
                    | "Inverter"
                    | "Convert"
                    | "Relational"
                    | "Mux"
                    | "AddSub"
                    | "Mult"
                    | "Negate"
                    | "Shift"
            ),
            "unsupported {op} with en enabled"
        );
    }
    for key in ["rst", "use_carryin", "use_carryout", "optimum_pipeline"] {
        if !matches!(op, "Register" | "Counter") && b.params.contains_key(key) && p.flag(key)? {
            bail!("unsupported {op} with {key} enabled");
        }
    }
    for key in ["gui_display_data_type", "data_type"] {
        if b.params.contains_key(key)
            && !(p.get(key)? == "Boolean" && p.get("arith_type")? == "Boolean")
        {
            p.require(key, "Fixed-point")?;
        }
    }
    let latency = || p.nat("latency");
    let inputs = || p.nat("inputs");
    let term = match op {
        "ROM" | "Dual Port RAM" => memory(b, &p, op == "Dual Port RAM")?,
        "Slice" => slice(&p)?,
        "Reinterpret" => {
            ensure!(
                p.flag("force_bin_pt")?,
                "Reinterpret without forced binary point"
            );
            let bp = p.int("bin_pt")?;
            if p.flag("force_arith_type")? {
                format!(".reinterpret {} ({bp})", arith(&p)?)
            } else {
                format!(".reinterpretBp ({bp})")
            }
        }
        "Concat" => format!(".concat {}", p.nat("num_inputs")?),
        "Delay" => format!(".delay {} {}", latency()?, p.flag("reg_retiming")?),
        "Constant" => constant(&p)?,
        "Logical" => {
            p.require("precision", "Full")?;
            let f = p.get("logical_function")?;
            ensure!(
                matches!(f, "AND" | "OR" | "XOR" | "NAND" | "NOR" | "XNOR"),
                "unsupported logical_function={f:?}"
            );
            format!(
                ".logical .{} {} {}",
                f.to_ascii_lowercase(),
                inputs()?,
                latency()?
            )
        }
        "Inverter" => format!(".inverter {}", latency()?),
        // Only the typed inline bridge restores the Boolean flag after
        // converting to the raw one-bit representation.
        "Convert" if inline && p.get("arith_type")? == "Boolean" => {
            p.require("quantization", "Truncate")?;
            p.require("overflow", "Wrap")?;
            format!(".xconvert .unsigned 1 0 .truncate .wrap {}", latency()?)
        }
        "Convert" => format!(".xconvert {}", precision(&p)?),
        "Scale" => format!(".scale ({})", p.int("scale_factor")?),
        "Relational" => {
            let m = p.get("mode")?;
            ensure!(
                matches!(m, "a=b" | "a!=b" | "a<b" | "a>b" | "a<=b" | "a>=b"),
                "unsupported comparison {m:?}"
            );
            if b.params.contains_key("op_type") {
                p.require("op_type", "Bool")?;
            }
            format!(".relational {} {}", quote(m), latency()?)
        }
        "Mux" => match p.get("precision")? {
            "Full" => format!(".mux {} {}", inputs()?, latency()?),
            "User Defined" => {
                p.require("quantization", "Truncate")?;
                p.require("overflow", "Wrap")?;
                format!(
                    ".muxUser {} {} {} {} ({})",
                    inputs()?,
                    latency()?,
                    arith(&p)?,
                    p.nat("n_bits")?,
                    p.int("bin_pt")?
                )
            }
            v => bail!("unsupported Mux precision={v:?}"),
        },
        "AddSub" => {
            let sub = match p.get("mode")? {
                "Addition" => false,
                "Subtraction" => true,
                v => bail!("unsupported AddSub mode={v:?}"),
            };
            match p.get("precision")? {
                "Full"
                    if !sub
                        && b.params.contains_key("hw_selection")
                        && b.params.contains_key("use_behavioral_HDL") =>
                {
                    format!(
                        ".addTree {} {} {}",
                        latency()?,
                        p.flag("use_behavioral_HDL")?,
                        quote(p.get("hw_selection")?)
                    )
                }
                "Full" => format!(".addFull {sub} {}", latency()?),
                "User Defined" if !sub => format!(".addUser {}", precision(&p)?),
                "User Defined" => format!(".addSub {sub} {}", precision(&p)?),
                v => bail!("unsupported AddSub precision={v:?}"),
            }
        }
        "Mult" => {
            let flags = format!(
                "{} {}",
                p.flag("use_behavioral_HDL")?,
                p.flag("use_embedded")?
            );
            match p.get("precision")? {
                "Full" => format!(".mult {} {flags}", latency()?),
                "User Defined" => format!(".multUser {} {flags}", precision(&p)?),
                v => bail!("unsupported Mult precision={v:?}"),
            }
        }
        "Negate" => {
            p.require("precision", "User Defined")?;
            p.require("quantization", "Truncate")?;
            ensure!(arith(&p)? == ".signed", "unsupported unsigned Negate");
            format!(
                ".negate {} ({}) {} {}",
                p.nat("n_bits")?,
                p.int("bin_pt")?,
                ovf(&p)?,
                latency()?
            )
        }
        "Register" => {
            let (r, e, i) = (p.flag("rst")?, p.flag("en")?, p.int("init")?);
            if !r && !e && i == 0 {
                ".register".into()
            } else {
                format!(".regRE {r} {e} ({i})")
            }
        }
        "Counter" => {
            let kind = p.get("cnt_type")?;
            ensure!(
                matches!(kind, "Free Running" | "Free running"),
                "unsupported cnt_type={kind:?}"
            );
            p.require("arith_type", "Unsigned")?;
            ensure!(
                p.int("bin_pt")? == 0,
                "counter with fractional binary point"
            );
            let up = match p.get("operation")? {
                "Up" => true,
                "Down" => false,
                v => bail!("unsupported operation={v:?}"),
            };
            format!(
                ".counter {{ w := {}, up := {up}, step := {}, start := {}, load := {}, rst := {}, en := {} }}",
                p.nat("n_bits")?,
                p.nat("cnt_by_val")?,
                p.nat("start_count")?,
                p.flag("load_pin")?,
                p.flag("rst")?,
                p.flag("en")?
            )
        }
        "Shift" => {
            p.require("precision", "Full")?;
            let left = match p.get("shift_dir")? {
                "Left" => true,
                "Right" => false,
                v => bail!("unsupported shift_dir={v:?}"),
            };
            format!(".shift {left} {} {}", p.nat("shift_bits")?, latency()?)
        }
        "Assert" => {
            p.require("assert_type", "on")?;
            p.require("type_source", "Explicitly")?;
            format!(".assertTy {}", ty(&p)?)
        }
        _ => bail!("unsupported primitive {}", b.source),
    };
    Ok(if enabled {
        format!("Casper.HW.Prim.enabled ({term})")
    } else {
        term
    })
}

/// External pin numbers are allocated *after* the selected subsystem's
/// explicit ports. Never turn a simulated register path into a bare gateway.
pub(crate) fn external(
    b: &Block,
    scope: &crate::expr::Scope,
    observed: (u32, u32),
    inputs: &mut u64,
    outputs: &mut u64,
) -> Result<String> {
    let p = Fields(&b.params, scope);
    let descriptor = || format!("{} {}", quote(b.reference()), pairs(&b.params));
    if b.block_type == "ToWorkspace" {
        let count = observed.0.max(1);
        let base = *outputs + 1;
        *outputs += u64::from(count);
        return Ok(format!(".tap {base} {} {count} 0", descriptor()));
    }
    if b.block_type == "FromWorkspace" {
        let ty = match b.params.get("OutDataTypeStr").map(String::as_str) {
            Some("boolean") => "{ w := 1, bool := true }".into(),
            Some(
                s @ ("int8" | "int16" | "int32" | "int64" | "uint8" | "uint16" | "uint32"
                | "uint64"),
            ) => {
                let bits = s.trim_start_matches('u').trim_start_matches("int");
                let arith = if s.starts_with('u') {
                    "unsigned"
                } else {
                    "signed"
                };
                format!("{{ w := {bits}, arith := .{arith} }}")
            }
            _ => return primitive(b, scope),
        };
        *inputs += 1;
        return Ok(format!(".ext {} {ty} {}", *inputs, descriptor()));
    }
    if b.family == Some("software_register") && !p.flag("sim_port")? {
        let w = p.nat("bitwidths")?;
        let bp = p.int("bin_pts")?;
        ensure!((1..=32).contains(&w), "invalid external register width");
        let ty = match p.nat("arith_types")? {
            0 => format!("{{ w := {w}, bp := {bp} }}"),
            1 => format!("{{ w := {w}, arith := .signed, bp := {bp} }}"),
            2 if w == 1 && bp == 0 => "{ w := 1, bool := true }".into(),
            _ => bail!("unsupported external register type"),
        };
        match p.get("io_dir")? {
            "From Processor" if observed.0 == 0 && observed.1 <= 1 => {
                *inputs += 1;
                return Ok(format!(".ext {} {ty} {}", *inputs, descriptor()));
            }
            "To Processor" if observed.0 <= 1 && observed.1 == 0 => {
                *outputs += 1;
                return Ok(format!(".tap {} {} 1 0", *outputs, descriptor()));
            }
            _ => bail!("unexpected external register pins"),
        }
    }
    primitive(b, scope)
}
