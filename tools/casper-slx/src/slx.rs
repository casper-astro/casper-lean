//! Saved Simulink hierarchy. Block IDs are local to their containing system.
use crate::{
    catalog::{self, Entry},
    expr::Scope,
    xml::{self, Node},
};
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{Read, Seek},
    path::Path,
};
use zip::ZipArchive;

pub type Params = BTreeMap<String, String>;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum BramBus {
    #[default]
    Standalone,
    Wishbone,
    Axi,
}

impl BramBus {
    pub fn lean(self) -> &'static str {
        match self {
            Self::Standalone => ".standalone",
            Self::Wishbone => ".wishbone",
            Self::Axi => ".axi",
        }
    }
}

/// Resolve an `xps:xsg` `hw_sys` value (e.g. `"RFSoC4x2:xczu48dr"` or `"SNAP:xc7k160t"`)
/// to its Shared BRAM bus mode, matching `xps_library/shared_bram_sim_sfunc.m` and
/// `jasper_library/casper_platform.py` (`jasper_library/platforms/*.yaml`).
pub fn platform_bus(hw_sys: &str) -> std::result::Result<BramBus, String> {
    let name = hw_sys.split(':').next().unwrap_or("").trim();
    match name.to_ascii_lowercase().as_str() {
        "adm_pcie_9h7" | "au50" | "au280" | "red_pitaya_10" | "red_pitaya_14" | "rfsoc2x2"
        | "rfsoc4x2" | "vcu118" | "zcu111" | "zcu208" | "zcu216" | "zrf16_29dr" | "zrf16_49dr" => {
            Ok(BramBus::Axi)
        }
        "snap" | "snap2" | "snap2_v1" | "snap2_v2" | "vcu128" => Ok(BramBus::Wishbone),
        _ => Err(format!(
            "could not resolve Shared BRAM platform {name:?} from hw_sys={hw_sys:?}"
        )),
    }
}

#[derive(Debug, Serialize, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Catalog,
    Sysgen,
    Inport,
    Outport,
    Subsystem,
    Annotation,
    Sink,
    Virtual,
    Constant,
    Unmatched,
}

#[derive(Debug, Serialize)]
pub struct Block {
    pub sid: String,
    pub name: String,
    pub block_type: String,
    pub source: String,
    pub mask_type: String,
    pub tag: String,
    pub kind: Kind,
    pub family: Option<&'static str>,
    pub params: Params,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub mask_keys: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub expressions: Vec<String>,
    #[serde(skip_serializing_if = "Params::is_empty")]
    pub evaluated: Params,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub system: Option<System>,
}

// R2025a saves VMC references under hdlBasic. Preserve the original
// SourceBlock in the topology and normalize only at dispatch.
fn sysgen_name(source: &str) -> Option<&str> {
    source
        .strip_prefix("xbsIndex_r4/")
        .or_else(|| source.strip_prefix("hdlBasic/"))
        .map(str::trim)
}

impl Block {
    pub(crate) fn sysgen_op(&self) -> &str {
        sysgen_name(&self.source).unwrap_or(self.source.trim())
    }

    pub fn entry(&self) -> Option<&'static Entry> {
        self.family.and_then(catalog::lookup)
    }

    pub fn port(&self) -> Result<u32> {
        // Simulink omits the default first port.
        number(self.params.get("Port").map_or("1", String::as_str))
    }

    pub fn reference(&self) -> &str {
        if self.source.is_empty() {
            &self.block_type
        } else {
            &self.source
        }
    }
}

#[derive(Debug, Serialize, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Pin {
    pub sid: String,
    pub port: u32,
}

#[derive(Debug, Serialize, Clone, PartialEq, Eq)]
pub struct Wire {
    pub src: Pin,
    pub dst: Pin,
}

#[derive(Debug, Default, Serialize)]
pub struct System {
    pub blocks: Vec<Block>,
    pub wires: Vec<Wire>,
    pub diagnostics: Vec<String>,
    // Local tag contraction is also used by inspect and netlist. Retain
    // the two boundary halves for the hierarchical pipeline compiler.
    #[serde(skip)]
    pub(crate) tag_drivers: BTreeMap<String, Pin>,
    #[serde(skip)]
    pub(crate) tag_consumers: Vec<Wire>,
}

#[derive(Debug, Serialize)]
pub struct Model {
    pub name: String,
    pub root: System,
    workspace: Scope,
    #[serde(skip)]
    is_library: bool,
}

#[derive(Serialize, Debug, Default)]
pub struct Summary {
    pub blocks: usize,
    pub counts: BTreeMap<Kind, usize>,
    pub wires: usize,
    pub diagnostics: usize,
}

impl System {
    pub fn summary(&self) -> Summary {
        fn visit(s: &System, t: &mut Summary) {
            t.blocks += s.blocks.len();
            t.wires += s.wires.len();
            t.diagnostics += s.diagnostics.len();
            for b in &s.blocks {
                *t.counts.entry(b.kind).or_default() += 1;
                if let Some(child) = &b.system {
                    visit(child, t);
                }
            }
        }
        let mut total = Summary::default();
        visit(self, &mut total);
        total
    }
}

#[derive(Debug, Serialize)]
pub struct Selection<'a> {
    pub path: String,
    pub system: &'a System,
    pub scope: Scope,
    #[serde(skip)]
    pub bram_bus: std::result::Result<BramBus, String>,
}

impl Block {
    pub(crate) fn scope(&self, parent: &Scope) -> Scope {
        parent.child(
            self.mask_keys
                .iter()
                .filter_map(|k| Some((k.clone(), self.params.get(k)?.clone())))
                .collect(),
        )
    }
}

impl Model {
    pub fn open(path: impl AsRef<Path>) -> Result<Self> {
        Self::open_with_params(path, Params::new())
    }

    pub fn open_with_params(path: impl AsRef<Path>, workspace: Params) -> Result<Self> {
        let path = path.as_ref();
        let name = path.file_stem().and_then(|s| s.to_str()).unwrap_or("model");
        // The standalone ADC conv/of1 archives share names with unrelated DSP blocks.
        let library = if path
            .parent()
            .is_some_and(|p| p.ends_with("xps_library/xps_models/ADCs"))
        {
            "xps_library"
        } else {
            name
        };
        Self::from_archive(File::open(path)?, name, library, workspace)
            .with_context(|| path.display().to_string())
    }

    pub fn read(reader: impl Read + Seek, name: &str) -> Result<Self> {
        Self::from_archive(reader, name, name, Params::new())
    }

    fn from_archive(
        reader: impl Read + Seek,
        name: &str,
        library: &str,
        workspace: Params,
    ) -> Result<Self> {
        let mut archive = Archive {
            zip: ZipArchive::new(reader)?,
            name: library,
            budget: 128 << 20,
            active: BTreeSet::new(),
            constant_default: None,
        };
        let defaults = "simulink/bddefaults.xml";
        if archive.zip.index_for_name(defaults).is_some() {
            let xml = archive.xml(defaults)?;
            archive.constant_default = xml
                .child("BlockParameterDefaults")
                .and_then(|d| {
                    d.all("Block")
                        .find(|b| b.attr("BlockType") == Some("Constant"))
                })
                .and_then(|b| b.property("Value"))
                .map(str::to_owned);
        }
        let doc = if archive
            .zip
            .index_for_name("simulink/blockdiagram.xml")
            .is_some()
        {
            archive.xml("simulink/blockdiagram.xml")?
        } else {
            archive.xml("simulink/systems/system_root.xml")?
        };
        let is_library = doc.child("Model").is_none() && doc.child("Library").is_some();
        let container = doc
            .child("Model")
            .or_else(|| doc.child("Library"))
            .unwrap_or(&doc);
        let mut root = if container.tag == "System" {
            archive.system(container, 0)?
        } else if let Some(node) = container.child("System") {
            archive.system(node, 0)?
        } else {
            archive.reference("system_root", 0)?
        };
        let workspace = Scope::default().child(workspace);
        root.inspect(&workspace);
        Ok(Self {
            workspace,
            name: name.into(),
            root,
            is_library,
        })
    }

    pub fn bram_bus(&self) -> std::result::Result<BramBus, String> {
        if self.is_library {
            return Ok(BramBus::Standalone);
        }
        let mut found = Vec::new();
        collect_xsgs(&self.root, &self.workspace, &mut found);
        match found.as_slice() {
            [] => Ok(BramBus::Standalone),
            [only] => only.clone(),
            _ => Err(format!(
                "multiple XSG platforms found in model {:?}",
                self.name
            )),
        }
    }

    pub fn select(&self, path: Option<&str>) -> Result<Selection<'_>> {
        let mut s = Selection {
            path: self.name.clone(),
            system: &self.root,
            scope: self.workspace.clone(),
            bram_bus: self.bram_bus(),
        };
        let path = path.unwrap_or("").trim_matches('/');
        if path.is_empty() {
            return Ok(s);
        }
        // Simulink doubles literal slashes in block names.
        let escaped = path.replace("//", "\0");
        for (i, segment) in escaped.split('/').enumerate() {
            let name = segment.replace('\0', "/");
            if i == 0
                && name == self.name
                && (escaped.contains('/') || !self.root.blocks.iter().any(|b| b.name == name))
            {
                continue;
            }
            let b = s
                .system
                .blocks
                .iter()
                .find(|b| b.name == name)
                .with_context(|| format!("no subsystem {name:?} in {}", s.path))?;
            s.system = b
                .system
                .as_ref()
                .with_context(|| format!("{name:?} has no saved System"))?;
            s.scope = b.scope(&s.scope);
            s.path.push('/');
            s.path.push_str(&name.replace('/', "//"));
        }
        Ok(s)
    }
}

struct Archive<'a, R> {
    zip: ZipArchive<R>,
    name: &'a str,
    budget: u64,
    active: BTreeSet<String>,
    constant_default: Option<String>,
}

impl<R: Read + Seek> Archive<'_, R> {
    fn xml(&mut self, file: &str) -> Result<Node> {
        let entry = self
            .zip
            .by_name(file)
            .with_context(|| format!("missing {file}"))?;
        ensure!(
            entry.size() <= self.budget,
            "XML size limit exceeded at {file}"
        );
        let mut buf = Vec::new();
        entry.take(self.budget + 1).read_to_end(&mut buf)?;
        self.budget = self
            .budget
            .checked_sub(buf.len() as u64)
            .context("XML size limit exceeded")?;
        xml::parse(&buf).with_context(|| format!("invalid {file}"))
    }

    fn reference(&mut self, id: &str, depth: usize) -> Result<System> {
        ensure!(
            !id.is_empty() && !id.contains(['/', '\\']),
            "invalid system reference {id:?}"
        );
        ensure!(self.active.insert(id.into()), "cyclic System Ref {id}");
        let node = self.xml(&format!("simulink/systems/{id}.xml"))?;
        ensure!(node.tag == "System", "{id} is not a System");
        let system = self.system(&node, depth + 1)?;
        self.active.remove(id);
        Ok(system)
    }

    fn system(&mut self, node: &Node, depth: usize) -> Result<System> {
        ensure!(depth <= 64, "system nesting limit exceeded");
        if let Some(id) = node.attr("Ref") {
            return self.reference(id, depth);
        }
        let mut s = System::default();
        let mut names = BTreeMap::new();
        let mut ids = BTreeSet::new();
        for n in node.all("Block") {
            let b = self.block(n, depth, &mut s.diagnostics)?;
            ensure!(ids.insert(b.sid.clone()), "duplicate SID {:?}", b.sid);
            ensure!(
                names.insert(b.name.clone(), b.sid.clone()).is_none(),
                "duplicate block name {:?}",
                b.name
            );
            s.blocks.push(b);
        }
        for (i, line) in node.all("Line").enumerate() {
            let src = match pin(line, "Src", &names, &ids) {
                Ok(pin) => pin,
                Err(e) => {
                    s.diagnostics.push(format!("line {}: {e}", i + 1));
                    continue;
                }
            };
            let mut todo = vec![line];
            while let Some(branch) = todo.pop() {
                let count = todo.len();
                todo.extend(branch.children.iter().rev().filter(|n| n.tag == "Branch"));
                if todo.len() == count
                    || branch.property("Dst").is_some()
                    || branch.property("DstBlock").is_some()
                {
                    match pin(branch, "Dst", &names, &ids) {
                        Ok(dst) => s.wires.push(Wire {
                            src: src.clone(),
                            dst,
                        }),
                        Err(e) => s.diagnostics.push(format!(
                            "line {} from {}:{}: {e}",
                            i + 1,
                            src.sid,
                            src.port
                        )),
                    }
                }
            }
        }
        s.route_tags();
        Ok(s)
    }

    fn block(&mut self, n: &Node, depth: usize, diagnostics: &mut Vec<String>) -> Result<Block> {
        let name = n.attr("Name").context("block missing Name")?;
        let sid = n.attr("SID").unwrap_or(name);
        ensure!(!sid.is_empty(), "empty block identifier");
        let block_type = n.attr("BlockType").context("block missing BlockType")?;
        let mask = n.child("Mask");
        let mask_obj = n
            .all("Object")
            .find(|o| o.attr("PropName") == Some("MaskObject"));
        let mut params = Params::new();
        let mut mask_keys = Vec::new();
        let args = mask
            .into_iter()
            .chain(n.all("InstanceData"))
            .flat_map(|m| &m.children)
            .filter(|p| matches!(p.tag.as_str(), "P" | "MaskParameter" | "Parameter"));
        for (p, is_arg) in n
            .all("P")
            .map(|p| (p, false))
            .chain(args.map(|p| (p, true)))
        {
            let Some(key) = p.attr("Name") else {
                diagnostics.push(format!("{name}: unnamed parameter {:?}", p.value()));
                continue;
            };
            if is_arg {
                mask_keys.push(key.to_owned());
            }
            if let Some(old) = params.insert(key.into(), p.value().into())
                && old != p.value()
            {
                diagnostics.push(format!(
                    "{name}: {key}={old:?} overridden by {:?}",
                    p.value()
                ));
            }
        }
        for group in mask_obj
            .into_iter()
            .flat_map(|o| &o.children)
            .filter(|c| c.attr("PropName") == Some("Parameters"))
        {
            let entries: &[Node] = if group.tag == "Array" {
                &group.children
            } else {
                std::slice::from_ref(group)
            };
            for entry in entries.iter().filter(|e| e.tag == "Object") {
                if let (Some(key), Some(val)) = (entry.property("Name"), entry.property("Value")) {
                    mask_keys.push(key.to_owned());
                    if let Some(old) = params.insert(key.into(), val.into())
                        && old != val
                    {
                        diagnostics.push(format!("{name}: {key}={old:?} overridden by {val:?}"));
                    }
                }
            }
        }
        if block_type == "Constant"
            && let Some(value) = &self.constant_default
        {
            params
                .entry("Value".into())
                .or_insert_with(|| value.clone());
        }
        let source = params
            .remove("SourceBlock")
            .or_else(|| n.attr("SourceBlock").map(str::to_owned))
            .unwrap_or_default();
        let tag = params
            .remove("Tag")
            .or_else(|| n.attr("Tag").map(str::to_owned))
            .unwrap_or_default();
        let mask_type = params
            .remove("MaskType")
            .or_else(|| n.attr("MaskType").map(str::to_owned))
            .or_else(|| {
                mask.and_then(|m| m.child("Type").map(Node::value).or_else(|| m.attr("Type")))
                    .map(str::to_owned)
            })
            .or_else(|| mask_obj.and_then(|o| o.property("Type")).map(str::to_owned))
            .unwrap_or_default();
        let system = n
            .child("System")
            .map(|child| self.system(child, depth + 1))
            .transpose()
            .with_context(|| format!("subsystem {name}"))?;
        // A user diagram can share its display name with a catalog entry.
        // Only library definitions may use that name as their sole identity.
        let user_system = block_type == "SubSystem"
            && source.is_empty()
            && mask_type.is_empty()
            && system.as_ref().is_some_and(|s| !s.blocks.is_empty())
            && !self.name.starts_with("casper_library")
            && self.name != "xps_library";
        let mut family = None;
        let kind = match block_type {
            "Inport" => Kind::Inport,
            "Outport" => Kind::Outport,
            "Goto" | "From" => Kind::Virtual,
            "Constant" => Kind::Constant,
            "Scope" | "Terminator" | "Display" | "ToWorkspace" => Kind::Sink,
            "FromWorkspace" | "GotoTagVisibility" => Kind::Annotation,
            _ if [&source[..], &mask_type, block_type]
                .into_iter()
                .any(is_annotation)
                || (!user_system && block_type == "SubSystem" && is_annotation(name)) =>
            {
                Kind::Annotation
            }
            _ if sysgen_name(&source).is_some() => Kind::Sysgen,
            _ => {
                let fallback = if !user_system && matches!(block_type, "Reference" | "SubSystem") {
                    name
                } else {
                    ""
                };
                let ancestor = params.get("AncestorBlock").filter(|_| source.is_empty());
                family = ancestor
                    .and_then(|a| catalog::identify(a, "", "", "", self.name))
                    .or_else(|| catalog::identify(&source, &mask_type, &tag, fallback, self.name))
                    .map(|e| e.family);
                if family.is_some() {
                    Kind::Catalog
                } else if tag == "xps:xsg"
                    || (block_type == "SubSystem"
                        && source.is_empty()
                        && mask_type.is_empty()
                        && tag.is_empty()
                        && system.as_ref().is_none_or(|s| s.blocks.is_empty())
                        && params
                            .get("Ports")
                            .is_none_or(|s| matches!(s.trim(), "[]" | "[0]" | "[0, 0]")))
                {
                    Kind::Annotation
                } else if block_type == "SubSystem" || system.is_some() {
                    Kind::Subsystem
                } else {
                    Kind::Unmatched
                }
            }
        };
        Ok(Block {
            sid: sid.into(),
            name: name.into(),
            block_type: block_type.into(),
            source,
            mask_type,
            tag,
            kind,
            family,
            mask_keys,
            expressions: vec![],
            evaluated: Params::new(),
            params,
            system,
        })
    }
}

fn number(value: &str) -> Result<u32> {
    value
        .trim()
        .parse()
        .ok()
        .filter(|&n| n > 0)
        .with_context(|| format!("invalid port {value:?}"))
}

fn pin(n: &Node, key: &str, names: &Params, ids: &BTreeSet<String>) -> Result<Pin> {
    let (sid, port) = if let Some(v) = n.property(key) {
        let sep = if key == "Src" { "#out:" } else { "#in:" };
        let Some((id, p)) = v.trim().rsplit_once(sep) else {
            bail!("unsupported {key} {v:?}");
        };
        ensure!(ids.contains(id), "unknown {key} SID {id:?}");
        (id, p)
    } else {
        let name = n
            .property(&format!("{key}Block"))
            .with_context(|| format!("missing {key}"))?;
        let id = names
            .get(name)
            .with_context(|| format!("unknown {key}Block {name:?}"))?;
        (
            id.as_str(),
            n.property(&format!("{key}Port"))
                .with_context(|| format!("missing {key}Port"))?,
        )
    };
    Ok(Pin {
        sid: sid.into(),
        port: number(port)?,
    })
}

fn is_xsg(b: &Block) -> bool {
    b.tag == "xps:xsg"
        || b.source.starts_with("xps_library/Platforms/")
        || matches!(
            b.mask_type.trim().to_ascii_lowercase().as_str(),
            "xsg core config" | "xsg_core_config"
        )
        || (matches!(b.family, Some("xps_snap" | "xps_rfsoc" | "xps_red_pitaya"))
            && b.params.contains_key("hw_sys"))
}

fn resolve_xsg_bus(b: &Block, scope: &Scope) -> std::result::Result<BramBus, String> {
    if b.params.contains_key("hw_sys") {
        let fields = crate::params::Fields(&b.params, scope);
        let hw_sys = fields.get("hw_sys").map_err(|e| format!("hw_sys: {e}"))?;
        return platform_bus(hw_sys);
    }
    let default_hw = match b.family {
        Some("xps_snap") => Some("SNAP:xc7k160tffg676-2"),
        Some("xps_rfsoc") => Some("RFSoC4x2:xczu48dr-ffvg1517-2-e"),
        Some("xps_red_pitaya") => Some("RED_PITAYA_10:xc7z010clg400-1"),
        _ => b.source.strip_prefix("xps_library/Platforms/"),
    };
    match default_hw {
        Some(hw_sys) => platform_bus(hw_sys),
        None => Err(format!("XSG block {:?} missing hw_sys", b.name)),
    }
}

fn collect_xsgs(s: &System, scope: &Scope, out: &mut Vec<std::result::Result<BramBus, String>>) {
    for b in &s.blocks {
        if is_xsg(b) {
            out.push(resolve_xsg_bus(b, scope));
        } else if let Some(child) = &b.system {
            collect_xsgs(child, &b.scope(scope), out);
        }
    }
}

fn is_annotation(s: &str) -> bool {
    matches!(
        s.rsplit('/')
            .next()
            .unwrap_or(s)
            .trim()
            .to_ascii_lowercase()
            .as_str(),
        "system generator"
            | "vmc hub"
            | "vitis model composer hub"
            | "model composer hub"
            | "xsg_core_config"
            | "xsg core config"
            | "warning"
            | "annotation"
    )
}

impl System {
    fn inspect(&mut self, scope: &Scope) {
        for b in &mut self.blocks {
            if !matches!(b.kind, Kind::Annotation | Kind::Sink | Kind::Virtual) {
                (b.evaluated, b.expressions) = crate::params::inspect(b, scope);
            }
            if b.system.is_some() {
                let child_scope = b.scope(scope);
                if let Some(child) = &mut b.system {
                    child.inspect(&child_scope)
                }
            }
        }
    }

    // Each invocation sees one System only. Keep the original nodes as metadata,
    // and replace both halves of each virtual connection by physical endpoints.
    fn route_tags(&mut self) {
        let mut gotos = BTreeMap::<&str, Vec<&str>>::new();
        let mut ids = BTreeSet::new();
        let mut from = BTreeMap::new();
        for b in self.blocks.iter().filter(|b| b.kind == Kind::Virtual) {
            ids.insert(b.sid.as_str());
            let Some(tag) = b
                .params
                .get("GotoTag")
                .map(|s| s.trim())
                .filter(|s| !s.is_empty())
            else {
                self.diagnostics
                    .push(format!("{} {} missing GotoTag", b.block_type, b.name));
                continue;
            };
            if b.block_type == "Goto" {
                gotos.entry(tag).or_default().push(&b.sid)
            } else {
                from.insert(b.sid.as_str(), tag);
            }
        }
        if ids.is_empty() {
            return;
        }
        let mut inputs = BTreeMap::<&str, Vec<&Pin>>::new();
        for w in &self.wires {
            if ids.contains(w.dst.sid.as_str()) {
                if w.dst.port != 1
                    || from.contains_key(w.dst.sid.as_str())
                    || (ids.contains(w.src.sid.as_str())
                        && (w.src.port != 1 || !from.contains_key(w.src.sid.as_str())))
                {
                    self.diagnostics
                        .push(format!("invalid virtual connection {w:?}"));
                    continue;
                }
                inputs.entry(&w.dst.sid).or_default().push(&w.src);
            }
        }
        let mut drivers = BTreeMap::new();
        for (&tag, blocks) in &gotos {
            let [id] = blocks.as_slice() else {
                self.diagnostics
                    .push(format!("duplicate Goto tag {tag:?}: {blocks:?}"));
                continue;
            };
            let pins = inputs.get(id).map_or(&[][..], Vec::as_slice);
            if let [pin] = pins {
                drivers.insert(tag, (*pin).clone());
            } else {
                self.diagnostics
                    .push(format!("Goto tag {tag:?} has {} drivers", pins.len()));
            }
        }
        for tag in from.values().copied().collect::<BTreeSet<_>>() {
            if !gotos.contains_key(tag) {
                self.diagnostics
                    .push(format!("missing Goto for tag {tag:?}"))
            }
        }
        let mut resolved = BTreeMap::new();
        for &start in from.keys() {
            let mut seen = BTreeSet::new();
            let mut src = Pin {
                sid: start.into(),
                port: 1,
            };
            while let Some(tag) = from.get(src.sid.as_str()) {
                if !seen.insert(*tag) {
                    self.diagnostics
                        .push(format!("virtual wire cycle at tag {tag:?}"));
                    break;
                }
                let Some(driver) = drivers.get(tag) else {
                    break;
                };
                src = driver.clone();
            }
            if !ids.contains(src.sid.as_str()) {
                resolved.insert(start, src);
            }
        }
        for (tag, pin) in &drivers {
            let src = resolved.get(pin.sid.as_str()).unwrap_or(pin);
            self.tag_drivers.insert((*tag).to_owned(), src.clone());
        }
        self.wires.retain_mut(|w| {
            if ids.contains(w.dst.sid.as_str()) {
                return false;
            }
            if !ids.contains(w.src.sid.as_str()) {
                return true;
            }
            if w.src.port != 1 || !from.contains_key(w.src.sid.as_str()) {
                self.diagnostics
                    .push(format!("invalid virtual source {:?}", w.src));
                return false;
            }
            let Some(src) = resolved.get(w.src.sid.as_str()) else {
                self.tag_consumers.push(w.clone());
                return false;
            };
            w.src = src.clone();
            true
        });
    }
}
