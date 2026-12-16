//! Eliminate subsystem boundaries by tracing each leaf input back to its driver.
use crate::{
    lean::{header, list, pairs, quote},
    slx::{Block, Kind, Pin, Selection, System, Wire},
    sysgen::external,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum End {
    Leaf(Pin),
    Boundary(String, Kind, u32),
}

#[derive(Default)]
struct Drawing {
    blocks: Vec<String>,
    inputs: u64,
    outputs: u64,
    edges: Vec<(End, End)>,
    diagnostics: Vec<String>,
}

fn path(parent: &str, block: &Block) -> String {
    let name = block.name.replace('/', "//");
    if parent.is_empty() {
        name
    } else {
        format!("{parent}/{name}")
    }
}

fn end(parent: &str, b: &Block, port: u32, side: Kind) -> anyhow::Result<End> {
    if !parent.is_empty() && matches!(b.kind, Kind::Inport | Kind::Outport) {
        anyhow::ensure!(
            port == 1 && side != b.kind,
            "invalid inner port on {}",
            b.name
        );
        return Ok(End::Boundary(parent.into(), b.kind, b.port()?));
    }
    let name = path(parent, b);
    if b.system.is_some() && b.kind != Kind::Annotation {
        Ok(End::Boundary(name, side, port))
    } else {
        Ok(End::Leaf(Pin { sid: name, port }))
    }
}

fn blackbox(b: &Block, observed: (u32, u32)) -> String {
    let mut ports = b
        .params
        .get("Ports")
        .into_iter()
        .flat_map(|s| {
            s.trim_matches(['[', ']'])
                .split([',', ' '])
                .filter(|v| !v.is_empty())
        })
        .map(|v| v.parse().unwrap_or(0));
    let nin = observed.0.max(ports.next().unwrap_or(0));
    let nout = observed.1.max(ports.next().unwrap_or(0));
    format!(
        ".lib {} {} {nin} {nout} (fun _ _ => #[])",
        quote(b.reference()),
        pairs(&b.params)
    )
}

impl Drawing {
    fn visit(&mut self, s: &System, parent: &str, scope: &crate::expr::Scope) {
        self.diagnostics
            .extend(s.diagnostics.iter().map(|d| format!("{parent}: {d}")));
        let mut blocks = BTreeMap::new();
        let mut ports = BTreeMap::<&str, (u32, u32)>::new();
        let mut numbers = BTreeSet::new();
        for wire in &s.wires {
            let src = ports.entry(&wire.src.sid).or_default();
            src.1 = src.1.max(wire.src.port);
            let dst = ports.entry(&wire.dst.sid).or_default();
            dst.0 = dst.0.max(wire.dst.port);
        }
        for b in &s.blocks {
            if b.kind == Kind::Virtual {
                continue;
            }
            blocks.insert(&b.sid, b);
            let name = path(parent, b);
            self.diagnostics
                .extend(b.expressions.iter().map(|d| format!("{name}: {d}")));
            if b.kind != Kind::Annotation
                && let Some(child) = &b.system
            {
                self.visit(child, &name, &b.scope(scope));
                continue;
            }
            if matches!(b.kind, Kind::Inport | Kind::Outport) {
                match b.port() {
                    Ok(p) if !numbers.insert((b.kind, p)) => self
                        .diagnostics
                        .push(format!("{name}: duplicate {:?} {p}", b.kind)),
                    Err(e) => self.diagnostics.push(format!("{name}: {e}")),
                    _ => {}
                }
                if !parent.is_empty() {
                    continue;
                }
            }
            let observed = ports.get(b.sid.as_str()).copied().unwrap_or_default();
            let prim = match external(b, scope, observed, &mut self.inputs, &mut self.outputs) {
                Ok(p) => p,
                Err(e) => {
                    self.diagnostics
                        .push(format!("{name} ({}): black box: {e}", b.reference()));
                    blackbox(b, observed)
                }
            };
            self.blocks.push(format!("({}, {prim})", quote(&name)));
        }
        for w in &s.wires {
            let (Some(src), Some(dst)) = (blocks.get(&w.src.sid), blocks.get(&w.dst.sid)) else {
                self.diagnostics
                    .push(format!("{parent}: unknown endpoint {w:?}"));
                continue;
            };
            match (
                end(parent, src, w.src.port, Kind::Outport),
                end(parent, dst, w.dst.port, Kind::Inport),
            ) {
                (Ok(a), Ok(b)) => self.edges.push((a, b)),
                (Err(e), _) | (_, Err(e)) => self.diagnostics.push(format!("{parent}: {e}")),
            }
        }
    }

    fn flatten(&mut self) -> Vec<Wire> {
        let mut drivers = BTreeMap::new();
        let mut used = BTreeSet::new();
        for (src, dst) in &self.edges {
            if drivers.insert(dst, Some(src)).is_some() {
                drivers.insert(dst, None);
                self.diagnostics
                    .push(format!("multiple drivers for {dst:?}"));
            }
            used.insert(src);
        }
        let mut wires = Vec::new();
        for (src, dst) in &self.edges {
            let End::Leaf(dst) = dst else {
                if !used.contains(dst) {
                    self.diagnostics
                        .push(format!("unconnected boundary {dst:?} from {src:?}"));
                }
                continue;
            };
            let mut cursor = src;
            let mut seen = BTreeSet::new();
            loop {
                match cursor {
                    End::Leaf(pin) => {
                        wires.push(Wire {
                            src: pin.clone(),
                            dst: dst.clone(),
                        });
                        break;
                    }
                    End::Boundary(..) => {
                        if !seen.insert(cursor) {
                            self.diagnostics
                                .push(format!("boundary cycle at {cursor:?}"));
                            break;
                        }
                        let Some(Some(next)) = drivers.get(cursor) else {
                            self.diagnostics
                                .push(format!("unresolved {cursor:?} driving {dst:?}"));
                            break;
                        };
                        cursor = next;
                    }
                }
            }
        }
        wires
    }
}

pub fn emit(selection: &Selection) -> String {
    translate(selection).lean
}

pub fn translate(selection: &Selection) -> crate::Translation {
    let last = |kind| {
        selection
            .system
            .blocks
            .iter()
            .filter(|b| b.kind == kind)
            .filter_map(|b| b.port().ok())
            .max()
            .map_or(0, u64::from)
    };
    let mut drawing = Drawing {
        inputs: last(Kind::Inport),
        outputs: last(Kind::Outport),
        ..Default::default()
    };
    drawing.visit(selection.system, "", &selection.scope);
    let wires = drawing.flatten();
    let mut out = String::from("import CasperLean.Core.Netlist\n");
    out.push_str(&header(&selection.path, &drawing.diagnostics));
    out.push_str(
        "-- Paths name the leaves. Ports are one-based. Unresolved .lib nodes return no values.\n",
    );
    out.push_str("def netlist : Casper.HW.Netlist String where\n  name := id\n  blocks := ");
    out.push_str(&list(drawing.blocks));
    out.push_str("\n  wires := ");
    out.push_str(&list(wires.iter().map(|w| {
        format!(
            "⟨{}, {}, {}, {}⟩",
            quote(&w.src.sid),
            w.src.port,
            quote(&w.dst.sid),
            w.dst.port
        )
    })));
    out.push_str("\n\nend SlxGenerated\n");
    crate::Translation {
        lean: out,
        diagnostics: drawing.diagnostics,
    }
}
