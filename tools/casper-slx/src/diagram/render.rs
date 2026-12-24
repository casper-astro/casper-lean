use super::{Compiled, Local, Pin};
use crate::{
    lean::quote,
    slx::Kind,
    stages::{
        Flow, Output,
        pins::{Builder, PinPort, Signature, Ty, fin, numbered},
    },
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn binder(env: bool) -> &'static str {
    if env { " (env : DiagramEnv)" } else { "" }
}
fn arg(env: bool) -> &'static str {
    if env { " env" } else { "" }
}

fn cases(xs: &[String]) -> String {
    xs.iter()
        .rev()
        .fold("(fun i => Fin.elim0 i)".into(), |tail, x| {
            format!("(Fin.cases {x} {tail})")
        })
}

fn bundle(xs: &[String]) -> String {
    xs.iter().rev().fold("Diagram.pinNil".into(), |tail, x| {
        format!("(Diagram.pinCons {x} {tail})")
    })
}

fn inputs(i: usize, sig: &Signature, xs: &[String]) -> String {
    match sig.builder {
        Builder::Fin => cases(xs),
        Builder::Bundle { .. } => bundle(xs),
        Builder::Single => format!("(fun _ => {})", xs[0]),
        Builder::Empty | Builder::Marker => "(fun i => Empty.elim i)".into(),
        Builder::Pair => format!("(sumCase (fun _ => {}) (fun _ => {}))", xs[0], xs[1]),
        Builder::Bram => format!(
            "(sumCase (fun _ => {}) (sumCase {} (fun _ => {})))",
            xs[0],
            cases(&xs[1..xs.len() - 1]),
            xs.last().unwrap()
        ),
        Builder::Cases | Builder::Snapshot { .. } => {
            let mut arms = vec![];
            let mut disabled = BTreeSet::new();
            if let Builder::Snapshot { primary, extra } = sig.builder {
                disabled.extend([".stop _", ".arm _", ".circ _"]);
                if primary == 0 {
                    disabled.insert(".vin _");
                } else {
                    for (field, count) in [("primary", primary), ("extra", extra)] {
                        if count == 0 {
                            arms.push(format!("| .{field} j => Fin.elim0 j"));
                            continue;
                        }
                        let start = sig
                            .inputs
                            .iter()
                            .position(|p| p.lane.starts_with(&format!(".{field}")))
                            .unwrap();
                        let motive = format!(
                            "(motive := fun j => Stream (single (Casper.Blocks.BitfieldSnapshot.Simulink.fieldTy (Casper.Blocks.BitfieldSnapshot.normalized cfg{i}.raw.{field}) j.val)))"
                        );
                        let f = cases(&xs[start..start + count]).replacen(
                            "Fin.cases",
                            &format!("Fin.cases (n := {}) {motive}", count - 1),
                            1,
                        );
                        arms.push(format!("| .{field} j => {f} j"));
                    }
                }
            }
            for (pin, x) in sig.inputs.iter().zip(xs) {
                if pin.lane.starts_with(".primary") || pin.lane.starts_with(".extra") {
                    continue;
                }
                disabled.remove(pin.lane.as_str());
                arms.push(format!("| {} => {x}", pin.lane));
            }
            for lane in disabled {
                arms.push(format!("| {} => by contradiction", lane.replace('_', "h")));
            }
            format!("(fun\n        {})", arms.join("\n        "))
        }
    }
}

fn ports(code: &mut String, name: &str, ts: &[Ty]) -> String {
    let terms = ts
        .iter()
        .map(|t| t.term.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    let env = terms.contains("env.");
    *code += &format!(
        "def {name}{} : Ports := Diagram.pins [{terms}]\n",
        binder(env)
    );
    if env {
        format!("({name} env)")
    } else {
        name.into()
    }
}

fn adapt(expr: &str, a: &Ty, b: &Ty, exact_width: bool) -> Option<String> {
    if a == b {
        return Some(expr.into());
    }
    let (u, v) = (&a.term, &b.term);
    if b.known.is_none() && v == &format!("(packed {u}.w)")
        || (a.width().is_some() && a.width() == b.width())
    {
        let f = match (a.known, b.known) {
            (Some(Output::Flag), Some(Output::Packed(1))) => "Diagram.boolToPacked1".into(),
            (Some(Output::Packed(1)), Some(Output::Flag)) => "Diagram.packed1ToBool".into(),
            _ => format!("(Diagram.reinterpretTy {u} {v} rfl)"),
        };
        return Some(format!("({f}.run {expr})"));
    }
    if a.known.is_none()
        && (v == &format!("(signedTy {u}.w {u}.bp)") || u == &format!("(packed {v}.w)"))
    {
        return Some(format!("((Diagram.reinterpretTy {u} {v} rfl).run {expr})"));
    }
    let (w, m) = (a.width()?, b.width()?);
    if w >= m || exact_width {
        return None;
    }
    let mut expr = expr.to_owned();
    if a.known != Some(Output::Packed(w)) {
        expr = adapt(&expr, a, &Output::Packed(w).into(), true)?;
    }
    expr = format!("((Diagram.zeroExt {w} {m} (by decide)).run {expr})");
    adapt(&expr, &Output::Packed(m).into(), b, true)
}

#[derive(Clone)]
struct Signal {
    ty: Ty,
    expr: String,
    delay: Option<u64>,
}

#[derive(Default)]
struct Router {
    open: Vec<(u32, String, Ty)>,
    sources: BTreeMap<Pin, Signal>,
    outputs: Vec<(u32, String, Signal)>,
    used: BTreeSet<Pin>,
    registers: BTreeMap<Pin, usize>,
    body: String,
}

impl Router {
    fn input(&mut self, n: u32, label: String, ty: Ty) -> Signal {
        let expr = format!("(Diagram.lane x {})", fin(self.open.len()));
        self.open.push((n, label, ty.clone()));
        Signal {
            ty,
            expr,
            delay: Some(0),
        }
    }
    fn export(&mut self, n: u32, label: String, source: Pin) {
        self.used.insert(source);
        self.outputs.push((n, label, self.sources[&source].clone()));
    }
    fn feedback(&mut self, pin: Pin) -> String {
        let next = self.registers.len();
        let j = *self.registers.entry(pin).or_insert(next);
        format!("(Diagram.lane reg {})", fin(j))
    }
}

fn aligned(delays: impl Iterator<Item = Option<u64>>) -> Option<u64> {
    let mut d = None;
    for delay in delays {
        let n = delay?;
        if d.is_some_and(|v| v != n) {
            return None;
        }
        d = Some(n);
    }
    Some(d.unwrap_or(0))
}

impl Local<'_> {
    pub(super) fn render(&mut self, env: &mut BTreeMap<String, String>) -> Compiled {
        let root = self.namespace.is_empty();
        let blocks = &self.selection.system.blocks;
        let mut r = Router::default();
        for input in &self.graph.inputs {
            let src = input.source.unwrap();
            let wire = r.input(input.number, input.name.clone(), self.types[&src].clone());
            r.sources.insert(src, wire);
        }
        let mut invalid = BTreeSet::new();
        let mut external = BTreeSet::new();
        for (&dst, &src) in &self.graph.links {
            if let Some(sig) = self.signatures.get(&dst.0)
                && !sig.inputs.iter().any(|p| p.number == dst.1)
            {
                self.graph.diagnostics.push(format!(
                    "{src} → {dst} needs explicit wiring: unknown destination pin"
                ));
                invalid.insert(dst);
            }
            if let Some(sig) = self.signatures.get(&src.0)
                && !sig.outputs.iter().any(|p| p.number == src.1)
            {
                self.graph.diagnostics.push(format!(
                    "{src} → {dst} needs explicit wiring: unknown source pin"
                ));
                invalid.insert(dst);
            }
        }
        // A Goto can be the sole use of an opaque output in this system.
        for &src in self.graph.links.values().chain(
            self.graph
                .outputs
                .iter()
                .filter_map(|out| out.source.as_ref()),
        ) {
            if !self.signatures.contains_key(&src.0) && !r.sources.contains_key(&src) {
                let ty = self
                    .types
                    .get(&src)
                    .cloned()
                    .unwrap_or_else(|| self.symbol(env, src));
                // A pin check may have rejected the producer after inference.
                self.types.insert(src, ty.clone());
                let mut signal = r.input(0, format!("external {src}"), ty);
                signal.delay = None;
                r.sources.insert(src, signal);
                external.insert(src);
            }
        }
        let mut all_timed = self.signatures.len()
            == self.stages.len()
                + blocks
                    .iter()
                    .filter(|b| super::tags::child(b).is_some())
                    .count();
        for &i in &self.order {
            let Some(sig) = self.signatures.get(&i) else {
                continue;
            };
            let mut pins = vec![];
            let mut delays = vec![];
            let mut marker = None;
            for (j, pin) in sig.inputs.iter().enumerate() {
                let dst = Pin(i, pin.number);
                let driver = self
                    .graph
                    .links
                    .get(&dst)
                    .filter(|_| pin.number != 0 && !invalid.contains(&dst))
                    .copied();
                let mut routed = None;
                if let Some(src) = driver {
                    let a = &self.types[&src];
                    let exact = blocks[i].family == Some("c_to_ri");
                    if let Some(signal) = r.sources.get(&src) {
                        if let Some(expr) = adapt(&signal.expr, a, &pin.ty, exact) {
                            routed = Some((expr, signal.delay));
                            marker.get_or_insert_with(|| format!("(pulses {})", signal.expr));
                        }
                    } else if adapt("reg", a, &pin.ty, exact).is_some() {
                        let reg = r.feedback(src);
                        routed = Some((adapt(&reg, a, &pin.ty, exact).unwrap(), None));
                        r.body +=
                            &format!("    -- Registered feedback {src} → {dst} (one cycle)\n");
                    }
                    if routed.is_some() {
                        r.used.insert(src);
                    } else {
                        self.graph.diagnostics.push(format!(
                            "{src} → {dst}: incompatible input {} → {}",
                            a.term, pin.ty.term
                        ));
                    }
                } else if self.stages.get(&i).is_some_and(|s| s.flow == Flow::Pack)
                    && self.graph.links.keys().any(|p| p.0 == i)
                {
                    self.graph
                        .diagnostics
                        .push(format!("{dst} is unconnected and needs explicit wiring"));
                }
                let (expr, d) = routed.unwrap_or_else(|| {
                    let label = if let Builder::Bundle { inputs, .. } = &sig.builder {
                        format!("open {dst} (sub{i}.{})", inputs[j])
                    } else {
                        format!("open {}", label(dst, pin))
                    };
                    let v = r.input(0, label, pin.ty.clone());
                    (v.expr, v.delay)
                });
                pins.push(expr);
                delays.push(d);
            }
            let delay = aligned(delays.into_iter()).and_then(|d| d.checked_add(sig.latency?));
            let marker = if matches!(sig.builder, Builder::Marker) {
                format!("(fun k => (({} k).data ()).getLsbD 0)", pins[0])
            } else {
                marker.unwrap_or_else(|| "(pulses x)".into())
            };
            all_timed &= delay.is_some();
            let ins = inputs(i, sig, &pins);
            r.body += &format!(
                "    let _s{i} := Diagram.drive (stage{i}{}) {ins} {marker}\n",
                sig.args
            );
            for pin in &sig.outputs {
                let expr = if matches!(sig.builder, Builder::Marker) {
                    // The physical sync payload is data here. Keep its
                    // delivery marker separate from the value of that bit.
                    let pulse = delay.map_or_else(
                        || "false".into(),
                        |d| format!("shift {d} false (pulses x) k"),
                    );
                    format!(
                        "(fun k => (⟨fun _ => BitVec.ofBool ((_s{i} k).sync), {pulse}⟩ : PortFrame (single flagTy)))"
                    )
                } else {
                    format!("(Diagram.lane _s{i} {})", pin.lane)
                };
                r.sources.insert(
                    Pin(i, pin.number),
                    Signal {
                        ty: pin.ty.clone(),
                        expr,
                        delay,
                    },
                );
            }
        }
        for out in &self.graph.outputs {
            if let Some(src) = out.source.filter(|p| r.sources.contains_key(p)) {
                r.export(out.number, out.name.clone(), src);
            } else {
                let ty = self.symbol(env, Pin(blocks.len() + self.graph.inputs.len(), out.number));
                let wire = r.input(0, format!("undriven {}", out.name), ty);
                self.graph
                    .diagnostics
                    .push(format!("unconnected output {}", out.name));
                r.outputs.push((out.number, out.name.clone(), wire));
            }
        }
        // An opaque leaf's *inputs* are observations of the real drivers.
        // Its outputs are independent boundary inputs, shared on fan-out.
        for (&dst, &src) in &self.graph.links {
            if self.signatures.contains_key(&dst.0) || !r.sources.contains_key(&src) {
                continue;
            }
            let b = &blocks[dst.0];
            if b.kind == Kind::Outport || (!root && b.kind == Kind::Sink) {
                continue;
            }
            r.export(0, format!("{src} → {dst}"), src);
        }
        for (&i, sig) in &self.signatures {
            for (j, pin) in sig.outputs.iter().enumerate() {
                let p = Pin(i, pin.number);
                // A processor gateway has no physical output pin. Preserve
                // the write as an observation even in a portless child.
                if pin.number == 0
                    || (root && !r.used.contains(&p))
                    || j >= sig.outputs.len() - sig.observations
                {
                    let name = if let Builder::Bundle { outputs, .. } = &sig.builder {
                        format!("sub{i}.{}", outputs[j])
                    } else {
                        label(p, pin)
                    };
                    r.export(0, name, p);
                }
            }
        }
        let delay = if all_timed && r.registers.is_empty() && external.is_empty() {
            aligned(r.outputs.iter().map(|(_, _, v)| v.delay))
        } else {
            None
        };
        // For a wrapper that only exposes one child's ports in order,
        // reuse the whole stream. Projecting and repacking a large bundle
        // would make Lean reduce every list prefix twice.
        let passthrough = if root
            && self.graph.links.is_empty()
            && self.graph.inputs.is_empty()
            && self.graph.outputs.is_empty()
            && self.signatures.len() == 1
            && let Some((&i, sig)) = self.signatures.first_key_value()
            && matches!(sig.builder, Builder::Bundle { .. })
        {
            Some(format!("(stage{i}{}).run", sig.args))
        } else {
            None
        };
        r.finish(root, &self.selection.path, delay, passthrough)
    }
}

fn label(pin: Pin, port: &PinPort) -> String {
    if port.number == 0 {
        format!("node{} processor gateway", pin.0)
    } else if port.lane.starts_with('.') && !port.lane.contains('⟨') {
        format!(
            "{pin} ({})",
            port.lane.trim_start_matches('.').trim_end_matches(" _")
        )
    } else {
        pin.to_string()
    }
}

fn interface(xs: impl Iterator<Item = (u32, Ty)>) -> Vec<PinPort> {
    let (numbers, ts): (Vec<_>, Vec<_>) = xs.unzip();
    let mut ps = numbered(ts);
    let mut next = numbers.iter().copied().max().unwrap_or(0);
    for (p, n) in ps.iter_mut().zip(numbers) {
        p.number = if n == 0 {
            next += 1;
            next
        } else {
            n
        };
    }
    ps
}

impl Router {
    fn finish(
        self,
        root: bool,
        path: &str,
        latency: Option<u64>,
        passthrough: Option<String>,
    ) -> Compiled {
        let mut code = String::new();
        let ins = interface(self.open.iter().map(|(n, _, t)| (*n, t.clone())));
        let outs = interface(self.outputs.iter().map(|(n, _, s)| (*n, s.ty.clone())));
        let inputs = ports(
            &mut code,
            "extIn",
            &ins.iter().map(|p| p.ty.clone()).collect::<Vec<_>>(),
        );
        let outputs = ports(
            &mut code,
            "extOut",
            &outs.iter().map(|p| p.ty.clone()).collect::<Vec<_>>(),
        );
        for (name, labels) in [
            (
                "inputPins",
                self.open.iter().map(|x| quote(&x.1)).collect::<Vec<_>>(),
            ),
            (
                "outputPins",
                self.outputs.iter().map(|x| quote(&x.1)).collect(),
            ),
        ] {
            code += &format!("def {name} : List String := [{}]\n", labels.join(", "));
        }
        let has_env = inputs.contains(" env")
            || outputs.contains(" env")
            || self.body.contains("env.")
            || self.body.contains(" env)");
        let bind = binder(has_env);
        let args = arg(has_env);
        let block = if has_env { "(diagram env)" } else { "diagram" };
        let marker = latency.map_or_else(
            || "(fun _ => false)".to_owned(),
            |d| format!("(shift {d} false (pulses x))"),
        );
        let streams = self
            .outputs
            .iter()
            .map(|(_, _, s)| s.expr.clone())
            .collect::<Vec<_>>();
        let result = format!("Diagram.assemble {outputs} {} {marker}", bundle(&streams));
        // Long, concrete bus permutations reduce their list lookups during
        // definitional equality checking. Keep this option local to the block.
        let head = format!(
            "set_option maxRecDepth 4096 in\ndef diagram{bind} : SimulinkBlock {inputs} {outputs} :=\n"
        );
        if let Some(run) = passthrough {
            code += &format!("{head}  Diagram.finish {run}\n");
        } else if self.registers.is_empty() {
            let input = if self.body.is_empty() && self.open.is_empty() && latency.is_none() {
                "_"
            } else {
                "x"
            };
            code += &format!(
                "{head}  Diagram.finish fun {input} =>\n{}    {result}\n",
                self.body
            );
        } else {
            let mut regs = self.registers.into_iter().collect::<Vec<_>>();
            regs.sort_by_key(|&(_, j)| j);
            let fb = ports(
                &mut code,
                "feedbackPins",
                &regs
                    .iter()
                    .map(|(p, _)| self.sources[p].ty.clone())
                    .collect::<Vec<_>>(),
            );
            let next = bundle(
                &regs
                    .iter()
                    .map(|(p, _)| self.sources[p].expr.clone())
                    .collect::<Vec<_>>(),
            );
            code += &format!(
                "{head}  Diagram.causalLoop (fb := {fb}) fun t x reg =>\n{}    (({result}) t, (Diagram.assemble {fb} {next} (fun _ => false)) t)\n",
                self.body
            );
            code += &format!(
                "theorem diagram_causal{bind} : Diagram.Causal {block} := Diagram.causalLoop_causal _\n"
            );
        }
        code += &format!("theorem diagram_shape{bind} : ShapeContract {block} := typed {block}\n");
        if let Some(d) = latency {
            code += &format!(
                "theorem diagram_sync{bind} : SyncContract {block} {d} := ⟨rfl, rfl, fun _ => rfl⟩\n"
            );
        }
        if !root {
            let name = quote(path.rsplit('/').next().unwrap_or(path));
            code += &format!(
                "def subsystem{bind} : Diagram.Subsystem {inputs} {outputs} :=\n  ⟨{name}, {block}, diagram_shape{args}⟩\n"
            );
        }
        code += "\n";
        Compiled {
            code,
            signature: Signature {
                observations: self.outputs.iter().filter(|x| x.0 == 0).count(),
                builder: Builder::Bundle {
                    inputs: self.open.into_iter().map(|x| x.1).collect(),
                    outputs: self.outputs.into_iter().map(|x| x.1).collect(),
                },
                inputs: ins,
                outputs: outs,
                args: args.into(),
                latency,
            },
        }
    }
}
