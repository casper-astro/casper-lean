//! Physical ports of a specialized native stage. Simulink numbers start at
//! one. Lane expressions select the native Ports.Lane, not a bit position.
use super::{
    Flow, Output, StreamStage,
    flow_comms_scopes_sources::{Mask, broadcast},
    xps,
};
use crate::{params::Fields, slx::Block, sysgen, sysgen_ext};
use anyhow::{Result, ensure};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Ty {
    pub term: String,
    pub known: Option<Output>,
}

impl From<Output> for Ty {
    fn from(out: Output) -> Self {
        Self {
            term: out.ty("").expect("scalar output"),
            known: Some(out),
        }
    }
}

impl Ty {
    pub fn symbolic(term: String) -> Self {
        Self { term, known: None }
    }
    pub fn width(&self) -> Option<u64> {
        match self.known? {
            Output::Flag => Some(1),
            Output::Packed(w) => Some(w),
            Output::Fixed(w, ..) => Some(w.into()),
            Output::Power(w) => Some(u64::from(w) * 2 + 1),
            _ => None,
        }
    }
    fn format(&self) -> Option<(u32, i32, bool)> {
        let w = u32::try_from(self.width()?).ok()?;
        match self.known? {
            Output::Fixed(_, bp, s) => Some((w, bp, s)),
            Output::Power(n) => Some((w, i32::try_from(n.checked_mul(2)?).ok()?, false)),
            _ => Some((w, 0, false)),
        }
    }
    fn packed(&self) -> Ty {
        self.width().map_or_else(
            || Ty::symbolic(format!("(packed {}.w)", self.term)),
            |w| Output::Packed(w).into(),
        )
    }
}

fn fixed(w: u32, bp: i32, signed: bool) -> Ty {
    if !signed && bp == 0 {
        Output::Packed(w.into()).into()
    } else {
        Output::Fixed(w, bp, signed).into()
    }
}

#[derive(Clone)]
pub(crate) struct PinPort {
    pub number: u32,
    pub lane: String,
    pub ty: Ty,
}

pub(crate) fn fin(j: usize) -> String {
    format!("⟨{j}, of_decide_eq_true rfl⟩")
}

pub(crate) fn numbered(ts: Vec<Ty>) -> Vec<PinPort> {
    ts.into_iter()
        .enumerate()
        .map(|(j, ty)| PinPort {
            number: j as u32 + 1,
            lane: fin(j),
            ty,
        })
        .collect()
}

fn single(ty: Ty) -> Vec<PinPort> {
    vec![PinPort {
        number: 1,
        lane: "()".into(),
        ty,
    }]
}

fn named(ports: &[(&str, u32)]) -> Vec<PinPort> {
    ports
        .iter()
        .enumerate()
        .map(|(j, &(lane, w))| PinPort {
            number: j as u32 + 1,
            lane: lane.into(),
            ty: if w == 1 {
                Output::Flag.into()
            } else {
                Output::Packed(w.into()).into()
            },
        })
        .collect()
}

#[derive(Default)]
pub(crate) enum Builder {
    #[default]
    Fin,
    Bundle {
        inputs: Vec<String>,
        outputs: Vec<String>,
    },
    Single,
    Empty,
    Cases,
    Pair,
    Bram,
    Snapshot {
        primary: usize,
        extra: usize,
    },
    Marker,
}

#[derive(Default)]
pub(crate) struct Signature {
    pub inputs: Vec<PinPort>,
    pub outputs: Vec<PinPort>,
    pub builder: Builder,
    pub args: String,
    pub latency: Option<u64>,
    pub observations: usize,
}

pub(crate) struct Instance<'a> {
    pub node: usize,
    pub namespace: &'a str,
    pub incoming: BTreeMap<u32, Ty>,
    pub env: &'a mut BTreeMap<String, String>,
}

impl Instance<'_> {
    fn param(&mut self, name: &str, ty: &str) -> String {
        let key = format!(
            "{}n{}_{}",
            self.namespace.replace('.', "_"),
            self.node,
            name
        );
        self.env.insert(key.clone(), ty.into());
        format!("env.{key}")
    }
    fn input(&mut self, n: u32) -> Ty {
        self.incoming
            .get(&n)
            .cloned()
            .unwrap_or_else(|| Ty::symbolic(self.param(&format!("in{n}"), "Casper.HW.Ty")))
    }
    fn derived(&self, args: &str) -> Ty {
        Ty::symbolic(format!(
            "(resultTy (SlxGenerated.{}stage{}{args}))",
            self.namespace, self.node
        ))
    }
}

// None for a mux, Some(sub) for full AddSub. Only mixed operands need
// extra sign padding. Subtraction uses the carry bit as a sign bit.
fn common(ts: &[Ty], sub: Option<bool>) -> Option<Ty> {
    if sub.is_none() && ts[0].known.is_some() && ts.iter().all(|t| t == &ts[0]) {
        return ts.first().cloned();
    }
    let fs = ts.iter().map(Ty::format).collect::<Option<Vec<_>>>()?;
    let signed = fs.iter().any(|t| t.2);
    let bp = fs.iter().map(|t| t.1).max()?;
    let int = fs
        .iter()
        .map(|&(w, b, s)| i64::from(w) - i64::from(b) + i64::from(signed && !s))
        .max()?;
    Some(fixed(
        (int + i64::from(bp) + i64::from(sub.is_some()))
            .try_into()
            .ok()?,
        bp,
        signed || sub == Some(true),
    ))
}

fn derived(op: &str, p: &Fields, ts: &[Ty]) -> Option<Ty> {
    let t = ts.first()?;
    match op {
        "Register" | "Logical" | "Delay" | "Shift" | "Inverter" => Some(t.clone()),
        "Concat" | "bus_create" | "ri_to_c" => {
            let w = ts.iter().try_fold(0u64, |a, t| a.checked_add(t.width()?))?;
            Some(Output::Packed(w).into())
        }
        "Reinterpret" => {
            let (w, b, s) = t.format()?;
            let bp = if p.flag("force_bin_pt").ok()? {
                p.int("bin_pt").ok()?
            } else {
                b
            };
            if p.flag("force_arith_type").ok()? {
                Some(fixed(w, bp, sysgen::arith(p).ok()? == ".signed"))
            } else if t.known == Some(Output::Flag) {
                (bp == 0).then(|| t.clone())
            } else {
                Some(fixed(w, bp, s))
            }
        }
        "Scale" => {
            let (w, b, s) = t.format()?;
            Some(fixed(w, b.checked_sub(p.int("scale_factor").ok()?)?, s))
        }
        "Slice" => {
            let w = i64::try_from(t.width()?).ok()? + i64::from(p.int("bit1").ok()?)
                - i64::from(p.int("bit0").ok()?);
            Some(Output::Packed(w.max(0) as u64).into())
        }
        "AddSub" => common(&ts[..2], Some(p.get("mode").ok()? == "Subtraction")),
        "Mult" => {
            let (w, b, s) = t.format()?;
            let (v, c, r) = ts[1].format()?;
            Some(fixed(w.checked_add(v)?, b.checked_add(c)?, s || r))
        }
        "Mux" => common(&ts[1..=p.nat("inputs").ok()? as usize], None),
        "BitBasher" => {
            let ws = ts
                .iter()
                .map(|t| t.width()?.try_into().ok())
                .collect::<Option<Vec<_>>>()?;
            Some(sysgen_ext::inherited_word(p, &ws).ok()?.into())
        }
        _ => None,
    }
}

fn terms(ts: &[Ty]) -> String {
    ts.iter()
        .map(|t| t.term.as_str())
        .collect::<Vec<_>>()
        .join(", ")
}

impl StreamStage {
    pub(crate) fn pins(
        &self,
        b: &Block,
        p: &Fields,
        x: &mut Instance,
    ) -> Result<Option<Signature>> {
        let op = b.family.unwrap_or_else(|| b.sysgen_op());
        let m = Mask(p);
        let flag = Ty::from(Output::Flag);
        let mut sig = Signature {
            latency: self.sync.as_ref().map(|s| s.0),
            ..Default::default()
        };
        match self.flow {
            Flow::Pass | Flow::NoSync | Flow::Primitive(..) | Flow::Pack => {
                let (n, out) = match self.flow {
                    Flow::Primitive(n, out) => (n, out),
                    Flow::Pack => (2, Output::Derived),
                    _ => (1, Output::Derived),
                };
                let mut ts = (1..=n).map(|j| x.input(j)).collect::<Vec<_>>();
                if op == "Scale" {
                    ensure!(
                        ts[0].known != Some(Output::Flag),
                        "Scale requires numeric input"
                    );
                    if let Some((w, b, _)) = ts[0].format() {
                        let point = i64::from(b) - i64::from(p.int("scale_factor")?);
                        ensure!(
                            (0..=i64::from(w)).contains(&point),
                            "Scale output binary point {point} outside 0..={w}"
                        );
                    }
                } else if op == "Relational" {
                    ensure!(
                        ts[..2].iter().all(|t| t.known != Some(Output::Flag)),
                        "Relational requires numeric inputs"
                    );
                }
                if op == "Counter" || op == "LFSR" {
                    ts.fill(flag.clone());
                    if op == "Counter" && m.flag("load_pin", false)? {
                        // Physical order is load, din, rst, en.
                        ts[1] = out.into();
                    }
                    if op == "LFSR" && m.flag("reloadable_seed", false)? {
                        ts[0] = Output::Packed(if m.flag("input_type", true)? {
                            p.nat("n_bits")?.into()
                        } else {
                            1
                        })
                        .into();
                    }
                } else if op == "Register" {
                    ts[1..].fill(flag.clone());
                } else if op == "Logical" {
                    let count = p.nat("inputs")? as usize;
                    let data = ts[..count]
                        .iter()
                        .find(|t| t.known.is_some())
                        .unwrap_or(&ts[0])
                        .clone();
                    ts[..count].fill(data);
                    ts[count..].fill(flag.clone());
                } else if op == "Concat" {
                    for t in &mut ts {
                        if t.known != Some(Output::Flag) {
                            *t = t.packed();
                        }
                    }
                } else if op == "Assert" {
                    ts[0] = out.into();
                } else if n > 1 && m.flag("en", false)? {
                    ts[n as usize - 1] = flag.clone();
                }
                sig.args = match n {
                    0 => String::new(),
                    1 => format!(" {}", ts[0].term),
                    _ if self.flow == Flow::Pack => format!(" {} {}", ts[0].term, ts[1].term),
                    _ => format!(" ([{}] : List Casper.HW.Ty).get", terms(&ts)),
                };
                let ty = match self.flow {
                    Flow::Pass | Flow::NoSync => ts[0].clone(),
                    _ if out == Output::Derived => {
                        derived(op, p, &ts).unwrap_or_else(|| x.derived(&sig.args))
                    }
                    _ => out.into(),
                };
                sig.outputs = single(ty);
                sig.builder = match n {
                    0 => Builder::Empty,
                    1 => Builder::Single,
                    _ if self.flow == Flow::Pack => Builder::Pair,
                    _ => Builder::Fin,
                };
                sig.inputs = if n == 1 {
                    single(ts.remove(0))
                } else {
                    numbered(ts)
                };
                if self.flow == Flow::Pack {
                    sig.inputs[0].lane = ".inl ()".into();
                    sig.inputs[1].lane = ".inr ()".into();
                }
            }
            Flow::Packed(w, out) => {
                sig.inputs = single(Output::Packed(w).into());
                sig.builder = Builder::Single;
                sig.outputs = match out {
                    Output::Split(n, bp) => numbered(vec![fixed(n as u32, bp, true); 2]),
                    _ => single(out.into()),
                };
            }
            Flow::Sync => {
                sig.builder = Builder::Marker;
                sig.inputs = single(flag.clone());
                sig.outputs = single(flag);
            }
            Flow::Register { .. } | Flow::Separate(..) => match op {
                "FIFO" => {
                    let din = x.input(1);
                    sig.args = format!(" {}", din.term);
                    let mut ins = vec![din.clone(), flag.clone(), flag.clone()];
                    for k in ["rst", "en"] {
                        if m.flag(k, false)? {
                            ins.push(flag.clone());
                        }
                    }
                    let mut outs = vec![din, flag.clone()];
                    if m.flag("use_almost_empty", false)? {
                        outs.push(flag.clone());
                    }
                    if m.flag("use_dcount", false)? {
                        outs.push(
                            Output::Packed(u64::from(sysgen_ext::depth(p)?.ilog2() + 1)).into(),
                        );
                    }
                    if m.flag("use_percent_full_port", false)? {
                        outs.push(Output::Packed(p.nat("percent_nbits")?.into()).into());
                    }
                    outs.push(flag.clone());
                    if m.flag("use_almost_full", false)? {
                        outs.push(flag);
                    }
                    sig.inputs = numbered(ins);
                    sig.outputs = numbered(outs);
                }
                "pulse_ext" | "negedge_delay" => {
                    sig.builder = Builder::Single;
                    sig.inputs = single(flag.clone());
                    sig.outputs = single(flag);
                }
                "bus_create" => {
                    let n = m.nat("inputNum", 2)?;
                    ensure!(n <= 65536, "excessive pin count");
                    let ts = (1..=n).map(|j| x.input(j)).collect::<Vec<_>>();
                    sig.args = format!(
                        " (fun j => ([{}] : List Casper.HW.Ty).getD j (packed 0))",
                        terms(&ts)
                    );
                    sig.outputs =
                        single(derived(op, p, &ts).unwrap_or_else(|| x.derived(&sig.args)));
                    sig.inputs = numbered(ts);
                }
                "munge" => {
                    let t = x.input(1).packed();
                    sig.args = format!(" {}.w", t.term);
                    sig.builder = Builder::Single;
                    sig.inputs = single(t.clone());
                    let d = m.int("divisions", 0)?;
                    let sizes = m.vector("div_size", &[1])?;
                    let order = m.vector("order", &[0])?;
                    let w = if d <= 0 {
                        Some(0)
                    } else if d == 1 && order.len() == 1 {
                        t.width()
                    } else {
                        Some(
                            order
                                .iter()
                                .map(|&j| {
                                    sizes[if sizes.len() == 1 { 0 } else { j as usize }] as u64
                                })
                                .sum(),
                        )
                    };
                    let bp = m.int("bin_pt_out", 0)?;
                    let signed = m.text("arith_type_out", "Unsigned")?.starts_with("Signed");
                    sig.outputs = single(
                        w.and_then(|v| u32::try_from(v).ok())
                            .map_or_else(|| x.derived(&sig.args), |w| fixed(w, bp, signed)),
                    );
                }
                "bus_expand" => bus_expand(&mut sig, m, x.node)?,
                "snapshot" | "bitfield_snapshot" => {
                    snapshot(&mut sig, m, x, op == "bitfield_snapshot")?
                }
                "software_register" | "raw_axi_register" => {
                    register(&mut sig, m, op == "raw_axi_register")?
                }
                "ten_gbe" | "forty_gbe" | "onehundred_gbe" | "one_gbe" => gbe(&mut sig, x, op),
                "gpio" | "snap_adc" | "red_pitaya_adc" | "red_pitaya_dac" | "shared_bram" => {
                    io(&mut sig, m, x, op)?
                }
                _ => return Ok(None),
            },
        }
        Ok(Some(sig))
    }
}

fn register(sig: &mut Signature, m: Mask, raw: bool) -> Result<()> {
    let (_, fields) = xps::register_fields(m.0, raw)?;
    let fields = numbered(fields.into_iter().map(Ty::from).collect());
    let legacy = !raw
        && m.0
            .0
            .get("AttributesFormatString")
            .is_some_and(|s| s.starts_with("1input:"));
    let to = m.text(
        "io_dir",
        if legacy {
            "From Processor"
        } else {
            "To Processor"
        },
    )? == "To Processor";
    let sim = m.flag("sim_port", true)?;
    if raw {
        let gateway = single(Output::Packed(32).into());
        if to {
            sig.inputs = fields;
            sig.outputs = gateway;
        } else {
            sig.inputs = gateway;
            sig.outputs = fields;
            sig.builder = Builder::Single;
        }
    } else {
        if to || sim {
            sig.inputs = fields.clone();
        }
        if !to || sim {
            sig.outputs = fields;
            for pin in &mut sig.outputs {
                pin.lane = format!("(.inr {})", pin.lane);
            }
        }
        // The processor gateway is observable but never a Simulink source pin.
        if to {
            sig.outputs.push(PinPort {
                number: 0,
                lane: "(.inl ⟨0, by decide⟩)".into(),
                ty: Output::Packed(32).into(),
            });
        }
    }
    Ok(())
}

fn gbe(sig: &mut Signature, x: &mut Instance, op: &str) {
    sig.builder = Builder::Cases;
    if op == "one_gbe" {
        sig.inputs = named(&[
            (".txRst", 1),
            (".rxRst", 1),
            (".txData", 8),
            (".txVal", 1),
            (".txDestIp", 32),
            (".txDestPort", 16),
            (".txEof", 1),
            (".rxAck", 1),
        ]);
        sig.outputs = named(&[
            (".txAfull", 1),
            (".txOverrun", 1),
            (".rxData", 8),
            (".rxVal", 1),
            (".rxSrcIp", 32),
            (".rxSrcPort", 16),
            (".rxEof", 1),
            (".rxBadFrame", 1),
            (".rxOverrun", 1),
            (".dbgData", 32),
            (".dbgDataVal", 1),
        ]);
    } else if op == "ten_gbe" {
        sig.inputs = named(&[
            ("some .rst", 1),
            ("some .data", 64),
            ("some .valid", 1),
            ("some .destIp", 32),
            ("some .destPort", 16),
            ("some .eof", 1),
            ("some .ack", 1),
            ("some .overrunAck", 1),
            ("none", 1),
        ]);
        sig.outputs = named(&[
            (".ledUp", 1),
            (".ledRx", 1),
            (".ledTx", 1),
            (".almostFull", 1),
            (".overflow", 1),
            (".data", 64),
            (".valid", 1),
            (".sourceIp", 32),
            (".sourcePort", 16),
            (".eof", 1),
            (".badFrame", 1),
            (".overrun", 1),
        ]);
        sig.args = format!(
            " {} {} {}",
            x.param("castDelay", "Nat"),
            x.param("andDelay", "Nat"),
            x.param("rx", "Nat → Casper.Blocks.TenGbe.RxInput")
        );
    } else {
        let wide = op == "onehundred_gbe";
        let data = if wide { 512 } else { 256 };
        sig.inputs = named(&[
            (".rst", 1),
            (".txData", data),
            (".txValid", 1),
            (".txDestIp", 32),
            (".txDestPort", 16),
            (if wide { ".txEndOfFrame" } else { ".txEof" }, 1),
            (".rxAck", 1),
            (".rxOverrunAck", 1),
            (".debugRst", 1),
        ]);
        sig.outputs = named(&[
            (".ledUp", 1),
            (".ledRx", 1),
            (".ledTx", 1),
            (".txAfull", 1),
            (".txOverflow", 1),
            (".rxData", data),
            (".rxValid", if wide { 4 } else { 1 }),
            (".rxSourceIp", 32),
            (".rxSourcePort", 16),
            (if wide { ".rxEndOfFrame" } else { ".rxEof" }, 1),
            (".rxBadFrame", 1),
            (".rxOverrun", 1),
            (".rxDestIp", 32),
            (".rxDestPort", 16),
        ]);
        sig.args = if wide {
            sig.inputs.push(PinPort {
                number: 10,
                lane: ".txByteEnable".into(),
                ty: Output::Packed(64).into(),
            });
            format!(
                " {} {}",
                x.param(
                    "initial",
                    "Casper.OneHundredGbe.RegisterState Casper.OneHundredGbe.GatewayInput"
                ),
                x.param("rx", "Nat → Casper.OneHundredGbe.GatewayInput")
            )
        } else {
            format!(
                " {}",
                x.param("rx", "Nat → Casper.Blocks.FortyGbe.GatewayInput")
            )
        };
    }
}

fn io(sig: &mut Signature, m: Mask, x: &mut Instance, op: &str) -> Result<()> {
    match op {
        "gpio" => {
            let kind = m.text("arith_type", "Boolean")?;
            let out = if kind == "Boolean" {
                Output::Flag.into()
            } else {
                fixed(
                    m.nat("bitwidth", 1)?,
                    m.int("bin_pt", 0)?,
                    kind.starts_with("Signed"),
                )
            };
            let src = x.incoming.get(&1).unwrap_or(&out);
            let (input, args) = if let Some((w, bp, _)) = src.format() {
                (fixed(w, bp, true), format!("{w} ({bp})"))
            } else {
                let word = &src.term;
                (
                    Ty::symbolic(format!("(signedTy {word}.w {word}.bp)")),
                    format!("{word}.w {word}.bp"),
                )
            };
            sig.inputs = single(input);
            sig.outputs = single(out);
            sig.builder = Builder::Single;
            sig.args = format!(
                " {} {} {args}",
                x.param("rounding", "Casper.Blocks.Gpio.Trace.Rounding"),
                x.param("overflow", "Casper.Blocks.Gpio.Trace.Overflow")
            );
        }
        "snap_adc" => {
            let width = if m.nat("adc_resolution", 8)? <= 8 {
                8
            } else {
                16
            };
            let (w, bp, _) =
                x.incoming
                    .values()
                    .find_map(Ty::format)
                    .unwrap_or((width, width as i32 - 1, true));
            sig.inputs = numbered(vec![fixed(w, bp.max(0), true); 12]);
            sig.outputs = numbered(vec![fixed(width, width as i32 - 1, true); 12]);
            sig.args = format!(
                " {} {w} {}",
                x.param("policies", "Casper.Blocks.SnapAdc.Policies"),
                bp.max(0)
            );
        }
        "red_pitaya_adc" => {
            let w = m.nat("bits", 14)?;
            // Port one is adc_reset_in. The two clock edges, DSP reset and
            // physical samples are separate open hardware inputs.
            sig.builder = Builder::Cases;
            sig.inputs = named(&[
                (".adcReset", 1),
                (".adcEdge", 1),
                (".dspEdge", 1),
                (".dspReset", 1),
                (".i", w),
                (".q", w),
            ]);
            sig.outputs = named(&[(".valid", 1), (".i", w), (".q", w)]);
            for pin in &mut sig.outputs[1..] {
                pin.ty = fixed(w, 0, true);
            }
        }
        "red_pitaya_dac" => {
            let bits = m.nat("bits", 10)?;
            let (w, bp, _) = x
                .incoming
                .get(&3)
                .and_then(Ty::format)
                .unwrap_or((bits, 0, true));
            sig.builder = Builder::Cases;
            sig.inputs = named(&[(".reset", 1), (".valid", 1), (".dataI", w), (".dataQ", w)]);
            for pin in &mut sig.inputs[2..] {
                pin.ty = fixed(w, bp.max(0), true);
            }
            sig.outputs = sig.inputs.clone();
            for pin in &mut sig.outputs[2..] {
                pin.ty = fixed(bits, 0, true);
            }
            sig.args = format!(" {w} {}", bp.max(0));
        }
        "shared_bram" => {
            let w = m.nat("data_width", 32)?;
            let n = w.div_ceil(32) as usize;
            let addr = m.nat("addr_width", 10)?;
            sig.builder = Builder::Bram;
            sig.args = format!(
                " {}",
                x.param("initial", &format!("List (Casper.SharedBram.Word .w{w})"))
            );
            sig.outputs = numbered(vec![Output::Packed(w.min(32).into()).into(); n]);
            sig.inputs = named(&[(".inl ()", addr)]);
            sig.inputs[0].ty = Output::Packed(addr.into()).into();
            for j in 0..n {
                sig.inputs.push(PinPort {
                    number: j as u32 + 2,
                    lane: format!(".inr (.inl {})", fin(j)),
                    ty: sig.outputs[j].ty.clone(),
                });
            }
            sig.inputs.push(PinPort {
                number: n as u32 + 2,
                lane: ".inr (.inr ())".into(),
                ty: Output::Flag.into(),
            });
        }
        _ => unreachable!(),
    }
    Ok(())
}

fn bus_expand(sig: &mut Signature, m: Mask, i: usize) -> Result<()> {
    let mut widths = m.vector("outputWidth", &[16])?;
    let mut bps = m.vector("outputBinaryPt", &[0])?;
    let mut kinds = m.vector("outputArithmeticType", &[0])?;
    if m.text("mode", "divisions of equal size")? == "divisions of equal size" {
        let n = m.nat("outputNum", 2)? as usize;
        ensure!(n <= 65536, "excessive pin count");
        widths = vec![widths[0]; n];
        bps = vec![bps[0]; n];
        kinds = vec![kinds[0]; n];
    }
    let n = widths.len();
    let total = widths.iter().map(|&w| w as u64).sum();
    sig.inputs = single(Output::Packed(total).into());
    sig.builder = Builder::Single;
    if !m.flag("outputToWorkspace", false)? || m.flag("outputToModelAsWell", true)? {
        for ((w, bp), k) in widths
            .into_iter()
            .zip(broadcast(&bps, n, "outputBinaryPt")?)
            .zip(broadcast(&kinds, n, "outputArithmeticType")?)
        {
            if k == 9 {
                continue;
            }
            let j = sig.outputs.len();
            let slots = format!("(Casper.Fixed.BusExpand.layout cfg{i}.lanes)");
            sig.outputs.push(PinPort {
                number: j as u32 + 1,
                lane: format!("⟨{slots}.get {}, List.get_mem _ _ , rfl⟩", fin(j)),
                ty: if k == 2 {
                    Output::Flag.into()
                } else {
                    fixed(w as u32, bp, k == 1)
                },
            });
        }
    }
    Ok(())
}

fn snapshot(sig: &mut Signature, m: Mask, x: &mut Instance, wrapped: bool) -> Result<()> {
    let key = |k: &str| {
        if wrapped {
            format!("snap_{k}")
        } else {
            k.into()
        }
    };
    let value = m.flag(&key("value"), true)?;
    let circ = m.flag(&key("ext_circ"), false)?;
    let mut ports = vec![];
    let fields = |ports: &mut Vec<(String, Ty)>, group: &str| -> Result<usize> {
        let primary = group == "io";
        let n = m
            .text(&format!("{group}_names"), "[a b]")?
            .split(|c: char| c.is_whitespace() || matches!(c, '[' | ']' | ','))
            .filter(|s| !s.is_empty())
            .count();
        let values = |key: &str, a: &[i32], b: &[i32]| {
            broadcast(
                &m.vector(&format!("{group}_{key}"), if primary { a } else { b })?,
                n,
                key,
            )
        };
        let ws = values("widths", &[16, 1], &[30, 2])?;
        let bs = values("bps", &[14, 0], &[0, 0])?;
        let ks = values("types", &[0, 2], &[0, 0])?;
        let variant = if primary { "primary" } else { "extra" };
        for j in 0..n {
            let ty = if ks[j] == 2 {
                Output::Flag.into()
            } else {
                fixed(ws[j] as u32, bs[j], ks[j] == 1)
            };
            ports.push((format!(".{variant} {}", fin(j)), ty));
        }
        Ok(n)
    };
    let primary = if wrapped {
        sig.args = format!(
            " {}",
            x.param(
                "gateways",
                "Nat → Casper.Blocks.BitfieldSnapshot.Simulink.Gateways"
            )
        );
        fields(&mut ports, "io")?
    } else {
        let t = x.input(1);
        sig.args = format!(
            " {} {}",
            t.term,
            x.param(
                "gateways",
                "Nat → Casper.Blocks.SnapshotFamily.Simulink.Gateways"
            )
        );
        ports.push((".din".into(), t));
        0
    };
    ports.push((".we".into(), Output::Flag.into()));
    ports.push((".trig".into(), Output::Flag.into()));
    if m.flag(&key("circap"), true)? || circ {
        ports.push((".stop _".into(), Output::Flag.into()));
    }
    let extra = if wrapped && value {
        fields(&mut ports, "extra")?
    } else {
        if value {
            ports.push((".vin _".into(), Output::Packed(32).into()));
        }
        0
    };
    if m.flag(&key("ext_arm"), false)? {
        ports.push((".arm _".into(), Output::Flag.into()));
    }
    if circ {
        ports.push((".circ _".into(), Output::Flag.into()));
    }
    sig.inputs = ports
        .into_iter()
        .enumerate()
        .map(|(j, (lane, ty))| PinPort {
            number: j as u32 + 1,
            lane,
            ty,
        })
        .collect();
    sig.builder = Builder::Snapshot { primary, extra };
    sig.outputs = if wrapped {
        single(Output::Flag.into())
    } else {
        named(&[(".armOut", 1)])
    };
    Ok(())
}
