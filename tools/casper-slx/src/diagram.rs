//! Compile each System independently. Only typed boundary lanes cross a
//! namespace boundary. The execution order is local, including loop state.
mod render;
pub(crate) mod tags;
use crate::{
    Translation,
    emit_pipeline::{self, Modules},
    lean::{list, pairs, quote},
    params::Fields,
    slx::{Block, Kind, Selection, System},
    stages::{
        Flow, StreamStage,
        pins::{Instance, Signature, Ty},
    },
};
use std::collections::{BTreeMap, BTreeSet};
use tags::Tags;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Pin(usize, u32);

impl std::fmt::Display for Pin {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "node{}:{}", self.0, self.1)
    }
}

type Links = BTreeMap<Pin, Pin>;
type Types = BTreeMap<Pin, Ty>;

struct Boundary {
    number: u32,
    source: Option<Pin>,
    name: String,
}

#[derive(Default)]
struct Graph {
    links: Links,
    inputs: Vec<Boundary>,
    outputs: Vec<Boundary>,
    diagnostics: Vec<String>,
}

fn ports(s: &System, kind: Kind) -> Vec<(u32, usize)> {
    let mut ports = s
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.kind == kind)
        .filter_map(|(i, b)| Some((b.port().ok()?, i)))
        .collect::<Vec<_>>();
    ports.sort_unstable();
    ports
}

fn after(s: &System, kind: Kind) -> u32 {
    ports(s, kind).last().map_or(0, |p| p.0)
}

impl Graph {
    fn new(s: &System, tags: &Tags) -> Self {
        let ids: BTreeMap<_, _> = s
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (&b.sid, i))
            .collect();
        let pin = |p: &crate::slx::Pin| Pin(ids[&p.sid], p.port);
        let mut graph = Graph::default();
        let mut drivers = BTreeMap::new();
        let mut pending = vec![];
        for (n, i) in ports(s, Kind::Inport) {
            graph.inputs.push(Boundary {
                number: n,
                source: Some(Pin(i, 1)),
                name: s.blocks[i].name.clone(),
            });
        }
        let base = after(s, Kind::Inport);
        for (k, tag) in tags.inputs.iter().enumerate() {
            let src = Pin(s.blocks.len() + k, 1);
            graph.inputs.push(Boundary {
                number: base + k as u32 + 1,
                source: Some(src),
                name: format!("From {tag}"),
            });
            drivers.insert(tag.as_str(), src);
        }
        for (&i, child_tags) in &tags.children {
            let sub = tags::child(&s.blocks[i]).expect("tag route through child");
            let base = after(sub, Kind::Outport);
            for (k, tag) in child_tags.outputs.iter().enumerate() {
                drivers.insert(tag.as_str(), Pin(i, base + k as u32 + 1));
            }
        }
        for (tag, src) in &s.tag_drivers {
            drivers.insert(tag, pin(src));
        }
        // Contract local aliases terminating at an imported tag as well.
        let lookup = |name: &str| {
            let mut src = *drivers.get(name)?;
            let mut seen = BTreeSet::new();
            while let Some(b) = s.blocks.get(src.0).filter(|b| b.block_type == "From") {
                if !seen.insert(src) {
                    return None;
                }
                src = *drivers.get(tags::tag(b)?)?;
            }
            Some(src)
        };
        for d in &s.diagnostics {
            if !drivers
                .keys()
                .any(|t| d == &format!("missing Goto for tag {t:?}") && lookup(t).is_some())
            {
                graph.diagnostics.push(d.clone());
            }
        }
        for b in &s.blocks {
            if matches!(b.kind, Kind::Inport | Kind::Outport)
                && let Err(e) = b.port()
            {
                graph.diagnostics.push(format!("{}: {e}", b.name));
            }
        }
        for w in &s.wires {
            pending.push((pin(&w.dst), pin(&w.src)));
        }
        for w in &s.tag_consumers {
            let src = pin(&w.src);
            let driver = tags::tag(&s.blocks[src.0]).and_then(lookup).unwrap_or(src);
            pending.push((pin(&w.dst), driver));
        }
        for (&i, ct) in &tags.children {
            let base = after(tags::child(&s.blocks[i]).unwrap(), Kind::Inport);
            for (k, tag) in ct.inputs.iter().enumerate() {
                if let Some(src) = lookup(tag) {
                    pending.push((Pin(i, base + k as u32 + 1), src));
                }
            }
        }
        let mut conflicts = BTreeSet::new();
        for (dst, src) in pending {
            if graph.links.insert(dst, src).is_some() {
                conflicts.insert(dst);
            }
        }
        for dst in conflicts {
            graph.links.remove(&dst);
            graph.diagnostics.push(format!(
                "{dst} has multiple drivers and needs explicit wiring"
            ));
        }
        for (n, i) in ports(s, Kind::Outport) {
            graph.outputs.push(Boundary {
                number: n,
                source: graph.links.get(&Pin(i, 1)).copied(),
                name: s.blocks[i].name.clone(),
            });
        }
        let base = after(s, Kind::Outport);
        for (k, tag) in tags.outputs.iter().enumerate() {
            graph.outputs.push(Boundary {
                number: base + k as u32 + 1,
                source: lookup(tag),
                name: format!("Goto {tag}"),
            });
        }
        graph
    }

    fn incoming(&self, i: usize, types: &Types) -> BTreeMap<u32, Ty> {
        self.links
            .range(Pin(i, 1)..=Pin(i, u32::MAX))
            .filter_map(|(dst, src)| Some((dst.1, types.get(src)?.clone())))
            .collect()
    }

    // Iterative postorder. Each edge to an active ancestor is a feedback
    // edge; no registration is inserted on a forward or fan-out edge.
    fn schedule(&self, nodes: &BTreeSet<usize>) -> Vec<usize> {
        let mut seen = BTreeSet::new();
        let mut order = vec![];
        for &root in nodes {
            let mut stack = vec![(root, false)];
            while let Some((i, exit)) = stack.pop() {
                if exit {
                    order.push(i);
                } else if seen.insert(i) {
                    stack.push((i, true));
                    for (_, src) in self.links.range(Pin(i, 1)..=Pin(i, u32::MAX)).rev() {
                        if nodes.contains(&src.0) {
                            stack.push((src.0, false));
                        }
                    }
                }
            }
        }
        order
    }
}

#[derive(Default)]
struct Compiler {
    modules: Modules,
    env: BTreeMap<String, String>,
    diagnostics: Vec<String>,
}

struct Compiled {
    code: String,
    signature: Signature,
}

fn declared(b: &Block) -> Option<Ty> {
    let ty = b.params.get("OutDataTypeStr")?.trim();
    if ty == "boolean" {
        return Some(crate::stages::Output::Flag.into());
    }
    let n = ty
        .trim_start_matches('u')
        .strip_prefix("int")?
        .parse::<u32>()
        .ok()?;
    Some(
        if ty.starts_with('u') {
            crate::stages::Output::Packed(n.into())
        } else {
            crate::stages::Output::Fixed(n, 0, true)
        }
        .into(),
    )
}

struct Local<'a> {
    selection: &'a Selection<'a>,
    namespace: &'a str,
    graph: Graph,
    stages: BTreeMap<usize, StreamStage>,
    order: Vec<usize>,
    types: Types,
    signatures: BTreeMap<usize, Signature>,
}

impl Local<'_> {
    fn specialize(
        &self,
        i: usize,
        env: &mut BTreeMap<String, String>,
    ) -> anyhow::Result<Option<Signature>> {
        let b = &self.selection.system.blocks[i];
        let mut incoming = self.graph.incoming(i, &self.types);
        if self.preserves_input(i)
            && let Some(t) = self.types.get(&Pin(i, 1))
        {
            incoming.entry(1).or_insert_with(|| t.clone());
        }
        let mut x = Instance {
            node: i,
            namespace: self.namespace,
            incoming,
            env,
        };
        self.stages[&i].pins(b, &Fields(&b.params, &self.selection.scope), &mut x)
    }

    // These stages carry the first data input type through unchanged.
    fn preserves_input(&self, i: usize) -> bool {
        self.stages.get(&i).is_some_and(|stage| {
            matches!(stage.flow, Flow::Pass | Flow::NoSync)
                || matches!(
                    self.selection.system.blocks[i].sysgen_op(),
                    "Logical" | "Register" | "FIFO" | "Inverter" | "Shift"
                )
        })
    }

    // Propagate known types to a fixed point before choosing parameters
    // for free inputs. This covers feedback from a fixed-width output even
    // if its producer is scheduled after its consumer.
    fn infer(&mut self) {
        let s = self.selection.system;
        loop {
            let before = self.types.len();
            for &i in &self.order {
                if !self.stages.contains_key(&i) {
                    continue;
                }
                let Ok(Some(sig)) = self.specialize(i, &mut BTreeMap::new()) else {
                    continue;
                };
                for pin in sig.outputs {
                    if pin.ty.known.is_some() {
                        self.types.entry(Pin(i, pin.number)).or_insert(pin.ty);
                    }
                }
                // A full-precision mux can constrain an otherwise opaque
                // external input to the common format of its known peers.
                // This is an explicit input contract, never a value for it.
                let p = Fields(&s.blocks[i].params, &self.selection.scope);
                if s.blocks[i].source.ends_with("/Mux")
                    && p.get("precision").ok() == Some("Full")
                    && let Ok(count) = p.nat("inputs")
                    && count > 1
                {
                    let data = &sig.inputs[1..=count as usize];
                    let mut known = data.iter().map(|p| &p.ty).filter(|t| t.known.is_some());
                    if let Some(peer) = known.next()
                        && known.all(|t| t == peer)
                    {
                        for pin in data {
                            if let Some(&src) = self.graph.links.get(&Pin(i, pin.number))
                                && s.blocks.get(src.0).is_some_and(|b| {
                                    b.kind == Kind::Unmatched || b.source.ends_with("/Black Box")
                                })
                            {
                                self.types.entry(src).or_insert_with(|| peer.clone());
                            }
                        }
                    }
                }
                for pin in &sig.inputs {
                    if let Some(&src) = self.graph.links.get(&Pin(i, pin.number))
                        && (!self.stages.contains_key(&src.0)
                            || (src.1 == 1 && self.preserves_input(src.0)))
                        && !s
                            .blocks
                            .get(src.0)
                            .is_some_and(|b| tags::child(b).is_some())
                        && pin.ty.known.is_some()
                    {
                        self.types.entry(src).or_insert_with(|| pin.ty.clone());
                    }
                }
            }
            if self.types.len() == before {
                break;
            }
        }
    }

    fn symbol(&self, env: &mut BTreeMap<String, String>, pin: Pin) -> Ty {
        let name = format!(
            "{}source{}_{}",
            self.namespace.replace('.', "_"),
            pin.0,
            pin.1
        );
        env.insert(name.clone(), "Casper.HW.Ty".into());
        Ty::symbolic(format!("env.{name}"))
    }
}

impl Compiler {
    fn system(
        &mut self,
        sel: &Selection,
        ns: &str,
        tags: &Tags,
        provided: BTreeMap<u32, Ty>,
    ) -> Compiled {
        let s = sel.system;
        let mut graph = Graph::new(s, tags);
        let (mut native, stages) =
            emit_pipeline::resolve(sel, &mut self.modules, &mut graph.diagnostics);
        let mut nodes: BTreeSet<_> = stages.keys().copied().collect();
        nodes.extend(
            s.blocks
                .iter()
                .enumerate()
                .filter(|(_, b)| tags::child(b).is_some())
                .map(|(i, _)| i),
        );
        let order = graph.schedule(&nodes);
        let mut types = Types::new();
        for input in &graph.inputs {
            let src = input.source.unwrap();
            if let Some(ty) = s
                .blocks
                .get(src.0)
                .and_then(declared)
                .or_else(|| provided.get(&input.number).cloned())
            {
                types.insert(src, ty);
            }
        }
        let mut here = Local {
            selection: sel,
            namespace: ns,
            graph,
            stages,
            order,
            types,
            signatures: BTreeMap::new(),
        };
        here.infer();
        for src in here
            .graph
            .inputs
            .iter()
            .filter_map(|p| p.source)
            .chain(here.graph.links.values().copied())
            .chain(here.graph.outputs.iter().filter_map(|p| p.source))
        {
            if !nodes.contains(&src.0) && !here.types.contains_key(&src) {
                let ty = s
                    .blocks
                    .get(src.0)
                    .and_then(declared)
                    .unwrap_or_else(|| here.symbol(&mut self.env, src));
                here.types.insert(src, ty);
            }
        }
        let mut children = String::new();
        for &i in &here.order {
            let b = &s.blocks[i];
            let signature = if let Some(sub) = tags::child(b) {
                let child = Selection {
                    path: format!("{}/{}", sel.path, b.name.replace('/', "//")),
                    scope: b.scope(&sel.scope),
                    system: sub,
                    bram_bus: sel.bram_bus.clone(),
                };
                let compiled = self.system(
                    &child,
                    &format!("{ns}sub{i}."),
                    tags.children.get(&i).unwrap_or(&Tags::default()),
                    here.graph.incoming(i, &here.types),
                );
                children += &format!("namespace sub{i}\n{}end sub{i}\n\n", compiled.code);
                let sig = compiled.signature;
                let bind = render::binder(!sig.args.is_empty());
                let args = &sig.args;
                let block = if args.is_empty() {
                    format!("sub{i}.subsystem.block")
                } else {
                    format!("(sub{i}.subsystem{args}).block")
                };
                children += &format!(
                    "def stage{i}{bind} := {block}\ntheorem spec{i}{bind} : Spec (stage{i}{args}) (sub{i}.diagram{args}).run := fun _ => rfl\ntheorem shape{i}{bind} : ShapeContract (stage{i}{args}) := typed _\n"
                );
                if let Some(d) = sig.latency {
                    children += &format!(
                        "theorem sync{i}{bind} : SyncContract (stage{i}{args}) {d} := sub{i}.diagram_sync{args}\n"
                    );
                }
                sig
            } else {
                match here.specialize(i, &mut self.env) {
                    Ok(Some(sig)) => sig,
                    Ok(None) => {
                        if here.graph.links.iter().any(|(a, b)| a.0 == i || b.0 == i) {
                            here.graph.diagnostics.push(format!(
                                "node{i} ({}): no physical pin mapping for {}",
                                b.name,
                                b.reference()
                            ));
                        }
                        continue;
                    }
                    Err(e) => {
                        native.remove(&i);
                        here.graph
                            .diagnostics
                            .push(format!("node{i} ({}): {e}", b.name));
                        continue;
                    }
                }
            };
            // Check the computed width against the specialized Lean stage,
            // even when no downstream pin can accept the result.
            if b.source.ends_with("/Concat")
                && let Some(width) = signature.outputs[0].ty.width()
            {
                children += &format!(
                    "theorem concatWidth{i} : (resultTy (stage{i}{})).w = {width} := rfl\n",
                    signature.args
                );
            }
            for pin in &signature.outputs {
                here.types.insert(Pin(i, pin.number), pin.ty.clone());
            }
            here.signatures.insert(i, signature);
        }
        let Compiled {
            code: diagram,
            signature,
        } = here.render(&mut self.env);
        let diagnostics = &here.graph.diagnostics;
        self.diagnostics
            .extend(diagnostics.iter().map(|s| format!("{ns}{s}")));
        let mut code = format!(
            "def sourcePath : String := {}\n\n-- Inspect these before using the definitions below.\ndef unresolved : List String := {}\n\n",
            quote(&sel.path),
            list(diagnostics.iter().map(|s| quote(s)))
        );
        let scope = sel.scope.flattened();
        if !scope.is_empty() {
            code += &format!(
                "def enclosingMask : List (String × String) := {}\n",
                pairs(&scope)
            );
        }
        code += &emit_pipeline::topology(s);
        // Only compose stages that passed the connected pin checks.
        here.stages.retain(|i, _| native.contains_key(i));
        let chains = emit_pipeline::compose(s, &here.stages);
        self.modules.chains |= !chains.is_empty();
        for declaration in native.values() {
            code += declaration;
        }
        code += &chains;
        code += &children;
        code += &diagram;
        Compiled { code, signature }
    }
}

pub(crate) fn translate(selection: &Selection) -> Translation {
    let mut compiler = Compiler::default();
    let tags = Tags::index(selection.system);
    let root = compiler.system(selection, "", &tags, BTreeMap::new());
    let mut lean = String::from("import CasperLean.Core.Diagram\n");
    for module in compiler.modules.imports {
        if module != "CasperLean.Core.Diagram" {
            lean += &format!("import {module}\n");
        }
    }
    lean += "\nnamespace SlxGenerated\nopen Casper.Simulink\n\nabbrev statementOf {P : Prop} (_ : P) : Prop := P\n\ndef resultTy {p : Ports} {ty : Casper.HW.Ty} (_ : SimulinkBlock p (single ty)) := ty\n";
    lean += emit_pipeline::TOPOLOGY;
    if compiler.modules.inline {
        lean += crate::sysgen_stage::HELPERS;
    }
    if compiler.modules.chains {
        emit_pipeline::chain_helpers(&mut lean);
    }
    if !compiler.env.is_empty() {
        lean += "\n-- External gateway traces, policies and inherited wire formats.\nstructure DiagramEnv where\n";
        for (name, ty) in compiler.env {
            lean += &format!("  {name} : {ty}\n");
        }
    }
    lean += "\n";
    lean += &root.code;
    lean += "end SlxGenerated\n";
    Translation {
        lean,
        diagnostics: compiler.diagnostics,
    }
}
