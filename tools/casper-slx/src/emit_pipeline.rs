//! Emit native declarations and local chain lemmas alongside the hierarchical diagram.
use crate::{
    lean::{list, pairs, quote},
    slx::{Kind, Selection, System, Wire},
    stages::{self, Flow, Output, StageSpec, StreamStage as Stage},
};
use anyhow::{Result, bail, ensure};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const TOPOLOGY: &str = "
structure Node where
  sid : String
  name : String
  blockType : String
  source : String
  maskType : String
  tag : String
  family : Option String
  params : List (String × String)
  evaluated : List (String × String)

structure Link where
  src : String
  sp : Nat
  dst : String
  dp : Nat

";

pub(crate) fn topology(s: &System) -> String {
    let mut code = String::new();
    for (i, b) in s.blocks.iter().enumerate() {
        let family = b
            .family
            .map_or("none".into(), |f| format!("some {}", quote(f)));
        code.push_str(&format!(
            "def node{i} : Node :=\n  ⟨{}, {}, {}, {}, {}, {}, {family}, {}, {}⟩\n",
            quote(&b.sid),
            quote(&b.name),
            quote(&b.block_type),
            quote(&b.source),
            quote(&b.mask_type),
            quote(&b.tag),
            pairs(&b.params),
            pairs(&b.evaluated)
        ));
    }
    code.push_str(&format!(
        "\ndef blocks : List Node := {}\n",
        list((0..s.blocks.len()).map(|i| format!("node{i}")))
    ));
    code.push_str(&format!(
        "\ndef wires : List Link := {}\n\n",
        list(s.wires.iter().map(|w| format!(
            "⟨{}, {}, {}, {}⟩",
            quote(&w.src.sid),
            w.src.port,
            quote(&w.dst.sid),
            w.dst.port
        )))
    ));
    for (name, kind) in [
        ("annotations", Kind::Annotation),
        ("sinks", Kind::Sink),
        ("virtualNodes", Kind::Virtual),
    ] {
        let nodes = s
            .blocks
            .iter()
            .enumerate()
            .filter(|(_, b)| b.kind == kind)
            .map(|(i, _)| format!("node{i}"));
        code.push_str(&format!("def {name} : List Node := {}\n", list(nodes)));
    }
    code.push('\n');
    code
}

// Single-lane paths carry the full HW.Ty. Preserve symbolic types through
// unconstrained delays, and specialize them at the first known input.
fn chain(path: &[usize], stages: &BTreeMap<usize, Stage>) -> Result<String> {
    let Some(&last) = path.last() else {
        bail!("empty path")
    };
    let first = stages[&path[0]].flow;
    let constraint = path
        .iter()
        .map(|i| stages[i].flow)
        .find(|f| !matches!(f, Flow::Pass | Flow::NoSync));
    let mut ty = match constraint {
        Some(Flow::Packed(n, _)) => Some(Output::Packed(n)),
        Some(Flow::Register { ty, .. }) => Some(ty),
        _ => None,
    };
    let (bind, arg) = match first {
        Flow::Primitive(n, _) if n > 1 => first.binders(),
        Flow::Pass | Flow::NoSync | Flow::Primitive(1, _) if ty.is_none() => Flow::Pass.binders(),
        _ => (String::new(), String::new()),
    };
    let mut derived = "ty".to_owned();
    let mut body = String::new();
    let mut latency = 0u64;
    let plain = path.iter().any(|i| stages[i].sync.is_none());
    for (pos, i) in path.iter().enumerate() {
        let stage = &stages[i];
        let current = || ty.map_or_else(|| Ok(derived.clone()), |t| t.ty(&derived));
        let prev = pos.saturating_sub(1);
        let mut before = format!("s{prev}");
        if pos > 0 && (stage.flow == Flow::NoSync) != (stages[&path[prev]].flow == Flow::NoSync) {
            let route = if stage.flow == Flow::NoSync {
                "dropSync"
            } else {
                "lowSync"
            };
            before = format!("(series {before} ({route} {}))", current()?);
        }
        let args = match stage.flow {
            Flow::Pass | Flow::NoSync => format!(" {}", current()?),
            Flow::Primitive(n, out) => {
                let args = match n {
                    0 => String::new(),
                    1 => format!(" {}", current()?),
                    _ => " tys".into(),
                };
                ty = Some(out);
                if out == Output::Derived && pos + 1 < path.len() {
                    body.push_str(&format!("  let word{pos} := singleType (stage{i}{args})\n"));
                    derived = format!("word{pos}");
                }
                args
            }
            Flow::Register { ty: t, .. } => {
                if pos > 0 && ty != Some(t) {
                    let Some(Output::Packed(w)) = ty else {
                        bail!("incompatible input at node{i}: expected {t:?}")
                    };
                    ensure!(
                        matches!(t,Output::Packed(m) if m>=w) || (w == 1 && t == Output::Flag),
                        "incompatible input at node{i}: expected {t:?}"
                    );
                    let target = t.ty("")?;
                    let adapt = format!("(extendWord {w} {target} (by decide))");
                    before = if plain {
                        format!("(series {before} {adapt})")
                    } else {
                        format!(
                            "({before}.next {adapt} (extendWord_sync {w} {target} (by decide)))"
                        )
                    };
                }
                ty = Some(t);
                String::new()
            }
            Flow::Packed(n, out) => {
                ensure!(
                    ty == Some(Output::Packed(n)),
                    "incompatible input at node{i}: expected packed {n}"
                );
                ty = Some(out);
                String::new()
            }
            Flow::Pack => {
                let Some(Output::Split(n, bp)) = ty else {
                    bail!("ri_to_c input types require both lanes of c_to_ri")
                };
                let lane = format!("(signedTy {n} ({bp}))");
                body.push_str(&format!("  let route{i} : SimulinkBlock (bus (Fin 2) {lane}) (join (single {lane}) (single {lane})) :=\n    ⟨fun x t => ⟨sumCase (fun _ => (x t).data (0 : Fin 2)) (fun _ => (x t).data (1 : Fin 2)), (x t).sync⟩⟩\n"));
                if plain {
                    before = format!("(series {before} route{i})")
                } else {
                    body.push_str(&format!("  have route{i}_sync : SyncContract route{i} 0 := ⟨rfl, rfl, fun _ => rfl⟩\n"));
                    before = format!("({before}.next route{i} route{i}_sync)");
                }
                ty = Some(Output::Packed(2 * n));
                format!(" {lane} {lane}")
            }
            Flow::Sync => String::new(),
            Flow::Separate(..) => bail!("multi-pin adapter required"),
        };
        let (name, proof) = if matches!(stage.flow, Flow::Register { .. }) {
            ("routed", "routedSync")
        } else {
            ("stage", "sync")
        };
        let stage_ref = format!("({name}{i}{args})");
        let expr = if plain {
            if pos == 0 {
                stage_ref
            } else {
                format!("series {before} {stage_ref}")
            }
        } else {
            let Some((l, _)) = stage.sync else {
                bail!("no SyncContract for node{i}")
            };
            latency = latency
                .checked_add(l)
                .ok_or_else(|| anyhow::anyhow!("latency overflow"))?;
            let call = if pos == 0 {
                "certify".into()
            } else {
                format!("{before}.next")
            };
            format!("{call} {stage_ref} ({proof}{i}{args})")
        };
        body.push_str(&format!("  let s{pos} := {expr}\n"));
    }
    let mut code = format!(
        "-- Node order: {path:?}\ndef chain{last}{bind} :=\n{body}  s{}\n",
        path.len() - 1
    );
    let mut block = format!("(chain{last}{arg})");
    if !plain {
        block.push_str(".block");
        code.push_str(&format!("theorem chain{last}_sync{bind} : SyncContract {block} {latency} := (chain{last}{arg}).sync\n"));
    }
    code.push_str(&format!(
        "theorem chain{last}_shape{bind} : ∀ x, Shape ({block}.run x) := typed _\n\n"
    ));
    Ok(code)
}

// A complex word can also travel through two equal-latency, type-preserving
// paths. Identify the four physical wires by pin, independent of XML order.
fn parallel_pair(
    pack: usize,
    s: &System,
    stages: &BTreeMap<usize, Stage>,
    ids: &BTreeMap<&String, usize>,
    incoming: &BTreeMap<&String, Vec<&Wire>>,
) -> Option<([usize; 3], String)> {
    let inputs = incoming.get(&s.blocks.get(pack)?.sid)?;
    if inputs.len() != 2 {
        return None;
    }
    let branch = |lane| {
        let w = inputs
            .iter()
            .find(|w| w.dst.port == lane && w.src.port == 1)?;
        let &delay = ids.get(&w.src.sid)?;
        let stage = stages.get(&delay)?;
        let [wire] = incoming.get(&w.src.sid)?.as_slice() else {
            return None;
        };
        if stage.flow != Flow::Pass || wire.dst.port != 1 || wire.src.port != lane {
            return None;
        }
        Some((*ids.get(&wire.src.sid)?, delay, stage.sync.as_ref()?.0))
    };
    let (split, re, d) = branch(1)?;
    let (other, im, l) = branch(2)?;
    if split != other || d != l || re == im {
        return None;
    }
    let Flow::Packed(_, Output::Split(n, bp)) = stages.get(&split)?.flow else {
        return None;
    };
    let code = format!(
        "-- Node {split} → parallel lanes {re} and {im} → node {pack}
def chain{pack} :=
  let ty := signedTy {n} ({bp})
  let p := bus (Fin 2) ty
  let left := series (project p (0 : Fin 2)) (stage{re} ty)
  let right := series (project p (1 : Fin 2)) (stage{im} ty)
  have aligned : SyncContract (parallel left right) {d} :=
    (parallel_sync
      (series_sync (project_sync (p := p) rfl (0 : Fin 2)) (sync{re} ty))
      (series_sync (project_sync (p := p) rfl (1 : Fin 2)) (sync{im} ty))).1
  let start := certify stage{split} sync{split}
  let both := start.next (parallel left right) aligned
  both.next (stage{pack} ty ty) (sync{pack} ty ty)

theorem chain{pack}_sync : SyncContract chain{pack}.block {d} := chain{pack}.sync
theorem chain{pack}_shape : ∀ x, Shape (chain{pack}.block.run x) := typed _

"
    );
    Some(([split, re, im], code))
}

// Compose all immediate drivers of a multi-input primitive together. Inputs
// of those drivers are independent arguments to this local subdiagram.
// Never duplicate a shared driver or silently substitute an unconnected pin.
fn fan_in(
    system: &System,
    dst: usize,
    n: u32,
    wires: &[&Wire],
    ids: &BTreeMap<&String, usize>,
    stages: &BTreeMap<usize, Stage>,
) -> Option<(Vec<usize>, String)> {
    if wires.len() != n as usize {
        return None;
    }
    let mut ordered = wires.to_vec();
    ordered.sort_by_key(|w| w.dst.port);
    let mut sources = vec![];
    let mut bind = String::new();
    let mut args = String::new();
    let mut branches = vec![];
    let mut delay = None;
    let mut distinct = BTreeSet::new();
    for (k, w) in ordered.into_iter().enumerate() {
        let &i = ids.get(&w.src.sid)?;
        if w.src.port != 1 || w.dst.port as usize != k + 1 || i == dst || !distinct.insert(i) {
            return None;
        }
        if system.blocks[i].kind == Kind::Inport {
            bind += &format!(" (t{k} : Casper.HW.Ty)");
            args += &format!(" t{k}");
            branches.push((format!("(inputPin t{k})"), format!("(inputPin_sync t{k})")));
            if k == 0 {
                delay = Some(0)
            } else if delay != Some(0) {
                delay = None
            }
            sources.push(i);
            continue;
        }
        let s = stages.get(&i)?;
        let arg = match s.flow {
            Flow::Primitive(0, _) | Flow::Register { output: true, .. } => String::new(),
            Flow::Packed(_, Output::Split(..))
            | Flow::Separate(..)
            | Flow::Sync
            | Flow::Register { output: false, .. } => return None,
            Flow::Packed(..) => String::new(),
            Flow::Pass | Flow::NoSync | Flow::Primitive(1, _) => {
                bind += &format!(" (t{k} : Casper.HW.Ty)");
                format!(" t{k}")
            }
            Flow::Primitive(count, _) => {
                bind += &format!(" (t{k} : Fin {count} → Casper.HW.Ty)");
                format!(" t{k}")
            }
            Flow::Pack => {
                bind += &format!(" (re{k} im{k} : Casper.HW.Ty)");
                format!(" re{k} im{k}")
            }
        };
        args += &arg;
        let (block, proof) = match s.flow {
            Flow::Register { .. } => (format!("routed{i}"), format!("routedSync{i}")),
            Flow::NoSync => (
                format!("(series (stage{i}{arg}) (lowSync{arg}))"),
                String::new(),
            ),
            _ => (format!("(stage{i}{arg})"), format!("(sync{i}{arg})")),
        };
        let d = s.sync.as_ref().map(|s| s.0);
        if k == 0 {
            delay = d
        } else if delay != d {
            delay = None
        }
        sources.push(i);
        branches.push((block, proof));
    }
    if !sources.iter().any(|i| stages.contains_key(i)) {
        return None;
    }
    let aligned = delay.zip(stages[&dst].sync.as_ref());
    let level = aligned.map_or_else(|| "none".to_owned(), |(l, _)| format!("(some {l})"));
    let bs = list(branches.into_iter().map(|(f, h)| {
        if aligned.is_some() {
            format!("timed {f} {h}")
        } else {
            format!("branch {f}")
        }
    }));
    let name = format!("chain{dst}");
    let mut code = format!(
        "-- Input pins: {sources:?} → {dst}\ndef {name}{bind} :=\n  let bs : Fin {n} → Branch {level} := {bs}.get\n  let ts := fun j => (bs j).ty\n"
    );
    let mut block = format!("({name}{args})");
    if let Some((d, (l, _))) = aligned {
        code += &format!(
            "  (certify (gather bs) (gather_sync bs)).next (stage{dst} ts) (sync{dst} ts)\n"
        );
        code += &format!(
            "theorem {name}_sync{bind} : SyncContract {block}.block {} := {block}.sync\n",
            d.checked_add(*l)?
        );
        block += ".block";
    } else {
        code += &format!("  series (gather bs) (stage{dst} ts)\n");
    }
    code += &format!("theorem {name}_shape{bind} : ∀ x, Shape ({block}.run x) := typed _\n\n");
    Some((sources, code))
}

pub(crate) fn compose(s: &System, stages: &BTreeMap<usize, Stage>) -> String {
    let ids: BTreeMap<_, _> = s
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (&b.sid, i))
        .collect();
    let mut incoming = BTreeMap::new();
    for w in &s.wires {
        incoming.entry(&w.dst.sid).or_insert_with(Vec::new).push(w);
    }
    let mut code = String::new();
    let mut paired = BTreeSet::new();
    for (&pack, stage) in stages {
        if stage.flow == Flow::Pack
            && let Some(([split, re, im], proof)) = parallel_pair(pack, s, stages, &ids, &incoming)
        {
            paired.extend([(split, re), (split, im), (re, pack), (im, pack)]);
            code.push_str(&proof);
        }
    }
    let mut gathered = false;
    for (&dst, stage) in stages {
        if let Flow::Primitive(n, _) = stage.flow
            && n > 1
            && let Some(wires) = incoming.get(&s.blocks[dst].sid)
            && let Some((sources, proof)) = fan_in(s, dst, n, wires, &ids, stages)
        {
            if !gathered {
                code += crate::sysgen_stage::GATHER;
                gathered = true
            }
            paired.extend(sources.into_iter().map(|src| (src, dst)));
            code += &proof;
        }
    }
    let mut prev = BTreeMap::new();
    let mut sources = BTreeSet::new();
    for w in &s.wires {
        let (Some(&a), Some(&b)) = (ids.get(&w.src.sid), ids.get(&w.dst.sid)) else {
            continue;
        };
        if paired.contains(&(a, b)) {
            continue;
        }
        let (Some(x), Some(y)) = (stages.get(&a), stages.get(&b)) else {
            continue;
        };
        let wires = &incoming[&w.dst.sid];
        let pair = matches!(
            (x.flow, y.flow),
            (Flow::Packed(_, Output::Split(..)), Flow::Pack)
        ) && wires.len() == 2
            && [1, 2].iter().all(|&port| {
                wires
                    .iter()
                    .any(|v| v.src.sid == w.src.sid && v.src.port == port && v.dst.port == port)
            });
        let compatible = matches!(
            x.flow,
            Flow::Pass
                | Flow::Packed(..)
                | Flow::Pack
                | Flow::Primitive(..)
                | Flow::NoSync
                | Flow::Register { output: true, .. }
        ) && matches!(
            y.flow,
            Flow::Pass
                | Flow::Packed(..)
                | Flow::Primitive(1, _)
                | Flow::NoSync
                | Flow::Register { input: true, .. }
        ) || matches!((x.flow, y.flow), (Flow::Sync, Flow::Sync));
        if !pair && (!compatible || w.src.port != 1 || w.dst.port != 1 || wires.len() != 1) {
            continue;
        }
        prev.insert(b, a);
        sources.insert(a);
    }

    for &end in prev.keys().filter(|i| !sources.contains(i)) {
        let mut seen = BTreeSet::new();
        let mut path = vec![end];
        let mut cursor = end;
        while let Some(&start) = prev.get(&cursor) {
            if !seen.insert(cursor) {
                break;
            }
            path.push(start);
            cursor = start;
        }
        if prev.contains_key(&cursor) {
            continue;
        }

        path.reverse();
        // These are optional, reusable lemmas. Only the pin router can
        // decide whether a wire is open in the complete diagram.
        if let Ok(proof) = chain(&path, stages) {
            code.push_str(&proof);
        }
    }
    code
}

pub fn emit(selection: &Selection) -> String {
    translate(selection).lean
}

pub fn translate(selection: &Selection) -> crate::Translation {
    crate::diagram::translate(selection)
}

#[derive(Default)]
pub(crate) struct Modules {
    pub imports: BTreeSet<&'static str>,
    pub inline: bool,
    pub chains: bool,
}

pub(crate) fn resolve(
    selection: &Selection,
    modules: &mut Modules,
    diagnostics: &mut Vec<String>,
) -> (BTreeMap<usize, String>, BTreeMap<usize, Stage>) {
    let s = selection.system;
    let mut stages = BTreeMap::new();
    let mut native = BTreeMap::new();
    for (i, b) in s.blocks.iter().enumerate() {
        let label = format!("node{i} ({})", b.name);
        let resolved = match b.kind {
            Kind::Inport | Kind::Outport | Kind::Annotation | Kind::Sink | Kind::Virtual => {
                continue;
            }
            Kind::Subsystem if crate::diagram::tags::child(b).is_some() => continue,
            Kind::Sysgen | Kind::Constant => crate::sysgen_stage::resolve(i, b, &selection.scope),
            Kind::Catalog => stages::resolve_with_bus(
                i,
                b,
                &selection.scope,
                selection.bram_bus.as_ref().copied().map_err(String::as_str),
            ),
            _ => Err(anyhow::anyhow!(
                "{:?} {} retained as topology only",
                b.kind,
                b.reference()
            )),
        };
        let error = resolved.as_ref().err().map(ToString::to_string);
        diagnostics.extend(
            b.expressions
                .iter()
                .filter(|e| Some(*e) != error.as_ref())
                .map(|e| format!("{label}: {e}")),
        );
        match resolved {
            Ok(spec) => {
                modules.imports.extend(spec.imports().iter().copied());
                if matches!(b.kind, Kind::Sysgen | Kind::Constant) {
                    modules.inline = true;
                }
                let mut code = String::new();
                if b.family == Some("snapshot") {
                    code.push_str(
                        "-- public mask forces provide_outputs off, gateways remain inputs\n",
                    );
                }
                code.push_str(&spec.render(i));
                native.insert(i, code);
                if let StageSpec::Streaming(stage) = spec {
                    if stage.flow == Flow::Sync && stage.sync.is_none() {
                        diagnostics.push(format!(
                            "{label}: sync_delay can retrigger, no SyncContract above one cycle"
                        ));
                    }
                    stages.insert(i, stage);
                }
            }
            Err(e) => diagnostics.push(format!("{label}: {e}")),
        }
    }
    (native, stages)
}

pub(crate) fn chain_helpers(native: &mut String) {
    native.push_str("def certify {p q : Ports} {l : Nat} (f : SimulinkBlock p q) (h : SyncContract f l) :\n    Pipeline p q l := ⟨f, h⟩\n\n");
    native.push_str(
        r#"def singleType {p : Ports} {ty : Casper.HW.Ty} (_ : SimulinkBlock p (single ty)) := ty
-- Reindex a Boolean or zero-extend a narrower unsigned register input.
def extendWord (w : Nat) (ty : Casper.HW.Ty) (h : w ≤ ty.w) :
    SimulinkBlock (single (packed w)) (single ty) :=
  series (Diagram.zeroExt w ty.w h) (Diagram.reinterpretTy (packed ty.w) ty rfl)
theorem extendWord_sync (w : Nat) (ty : Casper.HW.Ty) (h : w ≤ ty.w) :
    SyncContract (extendWord w ty h) 0 :=
  series_sync (Diagram.zeroExt_sync w ty.w h) (Diagram.reinterpretTy_sync (packed ty.w) ty rfl)
def dropSync (ty : Casper.HW.Ty) : SimulinkBlock (single ty) (noSync (single ty)) :=
  ⟨fun x t => ⟨(x t).data, false⟩⟩
def lowSync (ty : Casper.HW.Ty) : SimulinkBlock (noSync (single ty)) (single ty) :=
  ⟨fun x t => ⟨(x t).data, false⟩⟩

"#,
    );
}
