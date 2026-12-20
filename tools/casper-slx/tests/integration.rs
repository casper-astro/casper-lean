use casper_slx::{
    catalog::{self, CATALOG},
    emit_netlist, emit_pipeline,
    slx::{Kind, Model},
    sysgen::primitive,
};
use std::{
    collections::BTreeSet,
    io::{Cursor, Write},
    process::Command,
};
use zip::{ZipWriter, write::SimpleFileOptions};

fn archive(doc: &str, systems: &[(&str, &str)]) -> Cursor<Vec<u8>> {
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    let opts = SimpleFileOptions::default().compression_method(zip::CompressionMethod::Deflated);
    zip.start_file("simulink/blockdiagram.xml", opts).unwrap();
    zip.write_all(doc.as_bytes()).unwrap();
    for (id, xml) in systems {
        zip.start_file(format!("simulink/systems/{id}.xml"), opts)
            .unwrap();
        zip.write_all(xml.as_bytes()).unwrap();
    }
    zip.finish().unwrap()
}

fn model(blocks: &str) -> Model {
    Model::read(
        archive(
            &format!(
                "<ModelInformation><Model><System>{blocks}</System></Model></ModelInformation>"
            ),
            &[],
        ),
        "demo",
    )
    .unwrap()
}

fn reference(id: &str, source: &str, params: &str) -> String {
    format!(
        r#"<Block BlockType="Reference" Name="b{id}" SID="{id}"><P Name="SourceBlock">{source}</P><InstanceData>{params}</InstanceData></Block>"#
    )
}

fn wire(src: &str, dst: &str) -> String {
    format!(r#"<Line><P Name="Src">{src}#out:1</P><P Name="Dst">{dst}#in:1</P></Line>"#)
}

#[test]
fn catalog_is_complete_and_unambiguous() {
    assert_eq!(CATALOG.len(), 195);
    assert_eq!(
        CATALOG
            .iter()
            .map(|e| e.library)
            .collect::<BTreeSet<_>>()
            .len(),
        18
    );
    for e in CATALOG {
        let src = format!("{}/{}", e.library, e.family);
        assert_eq!(
            catalog::identify(&src, "", "", "", "demo").unwrap().family,
            e.family
        );
        assert!(e.simulink_ns.ends_with(".Simulink"));
        assert!(e.lean_module.starts_with("CasperLean."));
    }
    for (src, mask, tag, expected) in [
        ("xps_library/ADCs/conv", "", "", "xps_adc_conv"),
        ("casper_library_misc/conv", "", "", "conv"),
        ("", "swreg", "xps:sw_reg", "software_register"),
        ("", "bitsnap", "", "bitfield_snapshot"),
        ("$bdroot/ri_to_c", "", "", "ri_to_c"),
    ] {
        assert_eq!(
            catalog::identify(src, mask, tag, "renamed", "demo")
                .unwrap()
                .family,
            expected
        );
    }
    assert!(catalog::identify("hdlBasic/Convert", "", "", "Convert", "demo").is_none());
}

const MONO: &str = r#"<Model><System>
<Block Name="x &amp; y" BlockType="Inport" SID="1"/>
<Block Name="d" BlockType="SubSystem" SID="2">
  <Mask><Type>pipeline</Type><Parameter Name="csp_latency" Value="4"/>
    <MaskParameter Name="memo"><Value><![CDATA[a < b]]>&#10;ok</Value></MaskParameter></Mask>
</Block>
<Block Name="p" BlockType="SubSystem" SID="3"><P Name="Tag">xps:gpio</P></Block>
<Block Name="y" BlockType="Outport" SID="4"/>
<Line><P Name="Src">1#out:1</P>
  <Branch><P Name="Dst">2#in:1</P></Branch>
  <Branch><Branch><P Name="Dst">3#in:2</P></Branch>
  <Branch><P Name="Dst">4#in:1</P></Branch></Branch>
</Line></System></Model>"#;

#[test]
fn cli_inspect_and_output() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    std::fs::create_dir_all(dir).unwrap();
    let path = dir.join(format!("mono-{}.slx", std::process::id()));
    std::fs::write(&path, archive(MONO, &[]).into_inner()).unwrap();
    let run = |op: &str| {
        Command::new(env!("CARGO_BIN_EXE_casper-slx"))
            .arg(op)
            .arg(&path)
            .args(if op == "inspect" {
                vec!["--json"]
            } else {
                vec![]
            })
            .output()
            .unwrap()
    };
    let inspect = run("inspect");
    assert!(inspect.status.success());
    let j: serde_json::Value = serde_json::from_slice(&inspect.stdout).unwrap();
    assert_eq!(j["summary"]["counts"]["catalog"], 2);
    assert_eq!(j["summary"]["wires"], 3);
    assert_eq!(j["system"]["wires"][1]["dst"]["port"], 2);
    assert_eq!(j["system"]["blocks"][0]["name"], "x & y");
    assert_eq!(j["system"]["blocks"][1]["params"]["memo"], "a < b\nok");
    for op in ["netlist", "pipeline"] {
        let result = run(op);
        assert!(result.status.success());
        assert!(
            String::from_utf8(result.stdout)
                .unwrap()
                .contains("namespace SlxGenerated")
        );
    }
    std::fs::remove_file(path).unwrap();
}

#[test]
fn split_nested_legacy_fanout_and_mask_scope() {
    let doc =
        r#"<ModelInformation><Library><System Ref="system_root"/></Library></ModelInformation>"#;
    let root = r#"<System>
        <Block Name="a" BlockType="Inport" SID="1"/>
        <Block Name="top" BlockType="SubSystem" SID="2"><Mask><Parameter Name="ticks" Value="3"/></Mask><System Ref="system_2"/></Block>
        <Block Name="b" BlockType="Outport" SID="3"/>
        <Block Name="c" BlockType="Outport" SID="4"><P Name="Port">2</P></Block>
        <Line><P Name="Src">1#out:1</P><P Name="Dst">2#in:2</P></Line>
        <Line><P Name="Src">2#out:1</P><Branch><P Name="Dst">3#in:1</P></Branch><Branch><P Name="Dst">4#in:1</P></Branch></Line>
    </System>"#;
    let top = r#"<System>
        <Block Name="a" BlockType="Inport"><P Name="Port">2</P></Block>
        <Block Name="inner/slash" BlockType="SubSystem"><System Ref="system_3"/></Block>
        <Block Name="b" BlockType="Outport"/>
        <Line><P Name="SrcBlock">a</P><P Name="SrcPort">1</P><Branch><P Name="DstBlock">inner/slash</P><P Name="DstPort">1</P></Branch></Line>
        <Line><P Name="SrcBlock">inner/slash</P><P Name="SrcPort">1</P><P Name="DstBlock">b</P><P Name="DstPort">1</P></Line>
    </System>"#;
    let d = reference(
        "2:7",
        "xbsIndex_r4/Delay",
        r#"<P Name="latency">ticks</P><P Name="reg_retiming">on</P>"#,
    );
    let inner = format!(
        r#"<System><Block Name="a" SID="1" BlockType="Inport"/>{d}<Block Name="b" SID="3" BlockType="Outport"/>{}{}</System>"#,
        wire("1", "2:7"),
        wire("2:7", "3")
    );
    let m = Model::read(
        archive(
            doc,
            &[
                ("system_root", root),
                ("system_2", top),
                ("system_3", &inner),
            ],
        ),
        "lib",
    )
    .unwrap();
    assert_eq!(m.root.summary().blocks, 10);
    let selected = m.select(Some("lib/top/inner//slash")).unwrap();
    assert_eq!(selected.system.blocks[1].kind, Kind::Sysgen);
    assert!(emit_netlist::emit(&selected).contains(".delay 3 true"));
    let out = emit_netlist::emit(&m.select(None).unwrap());
    assert!(out.contains("unresolved : List String := []"));
    assert!(out.contains(r#"⟨"a", 1, "top/inner//slash/b2:7", 1⟩"#));
    assert_eq!(out.matches(r#"⟨"top/inner//slash/b2:7", 1,"#).count(), 2);
    assert_eq!(out.matches(".inport ").count(), 1);
    assert_eq!(out.matches(".outport ").count(), 2);
    assert!(m.select(Some("top/absent")).is_err());
}

fn stages(width: &str) -> String {
    let split = reference(
        "3",
        "casper_library_misc/c_to_ri",
        r#"<P Name="n_bits">8</P><P Name="bin_pt">7</P>"#,
    );
    let delay = reference(
        "1",
        "casper_library_delays/pipeline",
        r#"<P Name="csp_latency">3</P>"#,
    );
    let rev = reference(
        "2",
        "casper_library_misc/bit_reverse",
        &format!(r#"<P Name="n_bits">{width}</P>"#),
    );
    format!("{split}{delay}{rev}")
}

fn pipeline(xml: &str) -> String {
    emit_pipeline::emit(&model(xml).select(None).unwrap())
}

#[test]
fn wired_order_drives_proofs() {
    let graph = format!("{}{}{}", stages("16"), wire("1", "2"), wire("2", "3"));
    let lean = pipeline(&graph);
    assert_eq!(lean, pipeline(&graph));
    assert!(lean.contains("import CasperLean.Fixed.Pipeline.Timing"));
    assert!(lean.contains("stage1 (packed 16)"));
    assert!(lean.contains("s0.next (stage2) (sync2)"));
    assert!(lean.contains("s1.next (stage0) (sync0)"));
    assert!(lean.contains("SyncContract (chain0).block 3"));
    assert!(lean.contains("chain0_shape"));
    assert!(!lean.contains("sorry"));
    assert!(!pipeline(&stages("16")).contains("def chain"));
}

#[test]
fn incompatible_and_cyclic_wires_do_not_create_proofs() {
    let lean = pipeline(&format!("{}{}", stages("8"), wire("2", "3")));
    assert!(lean.contains("incompatible input"));
    assert!(!lean.contains("def chain"));
    let cycle = pipeline(&format!(
        "{}{}{}",
        stages("16"),
        wire("1", "2"),
        wire("2", "1")
    ));
    assert!(cycle.contains("feedback"));
    assert!(!cycle.contains("def chain"));
    let duplicate = pipeline(&format!(
        "{}{}{}",
        stages("16"),
        wire("1", "3"),
        wire("2", "3")
    ));
    assert!(duplicate.contains("needs explicit wiring"));
    assert!(!duplicate.contains("def chain"));
}

#[test]
fn matlab_expressions_and_unknown_references_stay_visible() {
    let expr = reference(
        "1",
        "xbsIndex_r4/Delay",
        r#"<P Name="latency">2^n_bits</P>"#,
    );
    let unknown = reference(
        "2",
        "xbsIndex_r4/NotSupported",
        r#"<P Name="Ports">[1, 2]</P>"#,
    );
    let m = model(&format!(
        "{expr}{unknown}{}{}",
        wire("1", "2"),
        r#"<Block Name="a&quot;\b&#10;c" BlockType="Gain" SID="3"/>"#
    ));
    let out = emit_netlist::emit(&m.select(None).unwrap());
    assert!(out.contains("2^n_bits"));
    assert!(out.contains("unsupported primitive xbsIndex_r4/NotSupported"));
    assert!(out.contains(r#".lib "Gain""#));
    assert!(out.contains(r#"a\"\\b\nc"#));
    assert_eq!(out.matches("fun _ _ => #[]").count(), 3);
    assert!(!out.contains(".delay "));
    let lean = pipeline(&stages("2^n_bits"));
    assert!(lean.contains("2^n_bits"));
    assert!(!lean.contains("def stage2 "));
}

#[test]
fn literal_primitives_and_unsupported_modes() {
    for (op, fields, expected) in [
        (
            "Constant",
            "const=-2;arith_type=Unsigned;n_bits=8;bin_pt=3",
            "(-16)",
        ),
        (
            "Slice",
            "boolean_output=off;mode=Two Bit Locations;bit1=-2;bit0=3;base1=MSB of Input;base0=LSB of Input",
            ".sliceT (-2) (3)",
        ),
        (
            "Logical",
            "precision=Full;logical_function=NAND;inputs=3;latency=1",
            ".logical .nand 3 1",
        ),
        (
            "Convert",
            "arith_type=Unsigned;n_bits=8;bin_pt=-1;quantization=Round  (unbiased: Even Values);overflow=Saturate;latency=2",
            ".xconvert .unsigned 8 (-1) .roundEven .saturate 2",
        ),
        ("Delay", "latency=1;reg_retiming=off;en=on", "ERR"),
        ("Reinterpret", "force_bin_pt=off", "ERR"),
        ("AddSub", "precision=Full;mode=Addition;latency=n", "ERR"),
    ] {
        let params: String = fields
            .split(';')
            .map(|f| {
                let (k, v) = f.split_once('=').unwrap();
                format!(r#"<P Name="{k}">{v}</P>"#)
            })
            .collect();
        let m = model(&reference("1", &format!("xbsIndex_r4/{op}"), &params));
        let prim = primitive(&m.root.blocks[0], &Default::default());
        if expected == "ERR" {
            assert!(prim.is_err());
        } else {
            assert!(prim.unwrap().contains(expected));
        }
    }
}

#[test]
fn bad_archives_and_xml_are_errors() {
    assert!(Model::read(Cursor::new(b"not a zip"), "x").is_err());
    for doc in [
        "",
        "<System>",
        "<System></Model>",
        "<System>&bad;</System>",
        "<System><Block/></System>",
        "<System Ref=\"missing\"/>",
    ] {
        assert!(Model::read(archive(doc, &[]), "bad").is_err(), "{doc}");
    }
    let cycle = r#"<System Ref="loop"/>"#;
    assert!(Model::read(archive(cycle, &[("loop", cycle)]), "x").is_err());
    let deep = format!("{}{}", "<a>".repeat(500), "</a>".repeat(500));
    assert!(Model::read(archive(&deep, &[]), "x").is_err());
    let malformed = model(
        r#"<Block Name="x" BlockType="Gain" SID="a"/><Line><P Name="Src">a#out:0</P></Line><Line><P Name="Src">a#out:1</P><P Name="Dst">z#in:1</P></Line>"#,
    );
    assert_eq!(malformed.root.diagnostics.len(), 2);
    assert!(malformed.root.wires.is_empty());
}

#[test]
fn complex_repacking_requires_both_wires() {
    let pack = reference("4", "casper_library_misc/ri_to_c", "");
    let graph = format!(
        "{}{}{}{}{}",
        stages("16"),
        pack,
        wire("1", "2"),
        wire("2", "3"),
        wire("3", "4")
    );
    let partial = pipeline(&graph);
    assert!(partial.contains("needs explicit wiring"));
    assert!(!partial.contains("def chain3"));
    let complete = pipeline(&format!(
        "{graph}{}",
        wire("3", "4").replace(":1</P>", ":2</P>")
    ));
    assert!(complete.contains("route3_sync"));
    assert!(complete.contains("chain3_sync"));
}

#[test]
fn sync_delay_contract_stops_at_one_cycle() {
    let mut graph = String::new();
    for i in 0..=2 {
        graph += &reference(
            &i.to_string(),
            "casper_library_delays/sync_delay",
            &format!(r#"<P Name="DelayLen">{i}</P>"#),
        );
    }
    let out = pipeline(&graph);
    assert!(out.contains("theorem sync0"));
    assert!(out.contains("theorem sync1"));
    assert!(out.contains("theorem shape2"));
    assert!(!out.contains("theorem sync2"));
    assert!(out.contains("retrigger"));
}

#[test]
fn register_direction_and_simulation_port_control_sync() {
    let args = r#"<P Name="names">reg</P><P Name="bitwidths">32</P><P Name="arith_types">0</P>
        <P Name="bin_pts">0</P><P Name="io_dir">To Processor</P><P Name="io_delay">2</P>
        <P Name="sim_port">off</P><P Name="show_format">on</P>
        <P Name="sample_period">1</P><P Name="init_val">0</P>"#;
    let reg = |p| reference("1", "xps_library/Memory/software_register", p);
    let lean = pipeline(&reg(args));
    assert!(lean.contains("Casper.SoftwareRegister.Config"));
    assert!(lean.contains("SyncContract (stage0) 3"));
    let input = args.replace("To Processor", "From Processor");
    assert!(!pipeline(&reg(&input)).contains("theorem sync0"));
    assert!(pipeline(&reg(&input.replace("off", "on"))).contains("SyncContract (stage0) 2"));
}

#[test]
fn feedback_and_fanout_use_physical_pins() {
    let pump = reference(
        "4",
        "casper_library_delays/pipeline",
        r#"<P Name="latency">4</P>"#,
    );
    let graph = format!(
        "{}{}{}{}{}",
        stages("16"),
        pump,
        wire("1", "2"),
        wire("2", "3"),
        wire("2", "4")
    );
    let lean = pipeline(&graph);
    assert!(lean.contains("chain0_sync"));
    assert!(lean.contains("chain3_sync"));
    let foreign = graph.replace("2#out:1", "2#out:2");
    assert!(pipeline(&foreign).contains("needs explicit wiring"));
    let delay = reference(
        "1",
        "xbsIndex_r4/Delay",
        r#"<P Name="latency">1</P><P Name="reg_retiming">off</P>"#,
    );
    let m = model(&format!("{delay}{}", wire("1", "1")));
    let net = emit_netlist::emit(&m.select(None).unwrap());
    assert!(net.contains(r#"⟨"b1", 1, "b1", 1⟩"#));
}

#[test]
fn parallel_repack_checks_latency_and_lane_numbers() {
    let split = reference(
        "1",
        "casper_library_misc/c_to_ri",
        r#"<P Name="n_bits">18</P><P Name="bin_pt">17</P>"#,
    );
    let delay = |id| {
        reference(
            id,
            "casper_library_delays/pipeline",
            r#"<P Name="csp_latency">6</P>"#,
        )
    };
    let pack = reference("4", "casper_library_misc/ri_to_c", "");
    let graph = [
        split,
        delay("2"),
        delay("3"),
        pack,
        wire("1", "2"),
        wire("1", "3").replace("#out:1", "#out:2"),
        wire("2", "4"),
        wire("3", "4").replace("#in:1", "#in:2"),
    ]
    .concat();
    let lean = pipeline(&graph);
    assert!(lean.contains("parallel_sync"));
    assert!(lean.contains("SyncContract chain3.block 6"));
    for bad in [
        graph.replacen(">6</P>", ">7</P>", 1),
        graph.replace("#in:2", "#in:1"),
    ] {
        assert!(!pipeline(&bad).contains("parallel_sync"));
    }
}

// Set CASPER_SLX_LEAN_CHECK to the Lean 4.35 wrapper to elaborate the same
// fixtures used by cargo test, without requiring a Lean installation in CI.
fn lean_check(name: &str, lean: &str) {
    assert!(!lean.contains("sorry"));
    let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") else {
        return;
    };
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    std::fs::create_dir_all(dir).unwrap();
    let file = dir.join(format!("{name}.lean"));
    std::fs::write(&file, lean).unwrap();
    let result = Command::new(checker).arg(&file).output().unwrap();
    assert!(
        result.status.success(),
        "{}\n{}\n{}",
        file.display(),
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}

fn tagged(id: &str, kind: &str, tag: &str) -> String {
    format!(
        r#"<Block Name="b{id}" SID="{id}" BlockType="{kind}"><P Name="GotoTag">{tag}</P></Block>"#
    )
}

fn sg(id: &str, op: &str, fields: &str) -> String {
    let ps: String = fields
        .split(';')
        .map(|field| {
            let (k, v) = field.split_once('=').unwrap();
            format!(r#"<P Name="{k}">{v}</P>"#)
        })
        .collect();
    reference(id, &format!("xbsIndex_r4/{op}"), &ps)
}

#[test]
fn routed_mixed_pipeline_and_cli_workspace() {
    let nodes = [
        sg(
            "0",
            "Constant",
            "const=hex2dec('FF');arith_type=Unsigned;n_bits=8;bin_pt=0",
        ),
        tagged("1", "Goto", "abc"),
        tagged("2", "From", "abc"),
        tagged("3", "From", "abc"),
        sg("4", "Delay", "latency=2^n;reg_retiming='off'"),
        reference(
            "5",
            "casper_library_delays/pipeline",
            r#"<P Name="latency">extra</P>"#,
        ),
        reference(
            "6",
            "casper_library_misc/bit_reverse",
            r#"<P Name="n_bits">width</P>"#,
        ),
        wire("0", "1"),
        wire("2", "4"),
        wire("4", "5"),
        wire("5", "6"),
        wire("3", "7"),
        r#"<Block Name="scope" SID="7" BlockType="Scope"/>"#.into(),
    ]
    .concat();
    let doc = format!(
        r#"<System><Block Name="top" BlockType="SubSystem"><Mask>
        <Parameter Name="n" Value="parent_n+1"/><Parameter Name="width" Value="2^(n+1)"/></Mask>
        <System><Block Name="nested" BlockType="SubSystem"><System>{nodes}</System></Block></System>
        </Block></System>"#
    );
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("cli");
    std::fs::create_dir_all(&dir).unwrap();
    let slx = dir.join("routed.slx");
    let json = dir.join("workspace.json");
    std::fs::write(&slx, archive(&doc, &[]).into_inner()).unwrap();
    std::fs::write(&json, r#"{"parent_n":0,"extra":2,"v":[1,2,3]}"#).unwrap();
    let run = |cmd: &str, params: bool| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_casper-slx"));
        c.arg(cmd).arg(&slx).args(["--subsystem", "top/nested"]);
        if params {
            c.arg("--params-json").arg(&json).args([
                "--param",
                "parent_n=1",
                "--param",
                "extra=numel(v)-2",
            ]);
        }
        if cmd == "inspect" {
            c.arg("--json");
        }
        let r = c.output().unwrap();
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
        String::from_utf8(r.stdout).unwrap()
    };
    assert!(run("pipeline", false).contains("UnresolvedVar(parent_n)"));
    let inspection: serde_json::Value = serde_json::from_str(&run("inspect", true)).unwrap();
    assert_eq!(
        inspection["system"]["blocks"][4]["evaluated"]["latency"],
        "4"
    );
    assert_eq!(inspection["system"]["wires"][0]["src"]["sid"], "0");
    assert_eq!(inspection["system"]["wires"].as_array().unwrap().len(), 4);
    let net = run("netlist", true);
    assert!(net.contains(".delay 4 false"));
    assert!(net.contains(r#"⟨"b0", 1, "b4", 1⟩"#));
    assert!(!net.contains(".lib \"Goto\""));
    let mut lean = run("pipeline", true);
    assert!(lean.contains("unresolved : List String := []"), "{lean}");
    assert!(lean.contains("def sinks : List Node := [node7]"));
    assert!(lean.contains("SyncContract (chain6).block 5"));
    assert!(lean.contains("Casper.Blocks.BitReverse.Simulink.spec 8"));
    lean += r#"
open Casper.Simulink SlxGenerated
def stimulus : Casper.Simulink.Stream syncOnly := fun t => ⟨fun i => Empty.elim i, t == 0⟩
#eval show IO Unit from do
  let y := chain6.block.run stimulus
  unless (y 4).data () == 0 && (y 5).data () == 255 && !(y 4).sync && (y 5).sync do
    throw (IO.userError "unexpected data or pulse through routed path")
"#;
    lean_check("RoutedPipeline", &lean);
    lean_check("RoutedNetlist", &net);
}

#[test]
fn missing_duplicate_and_cyclic_tags_are_local() {
    let graph = [
        tagged("1", "Goto", "x"),
        tagged("2", "Goto", "x"),
        tagged("3", "From", "x"),
        tagged("4", "From", "y"),
        tagged("5", "Goto", "loop"),
        tagged("6", "From", "loop"),
        wire("6", "5"),
        format!(
            r#"<Block Name="child" BlockType="SubSystem"><System>{}</System></Block>"#,
            tagged("7", "From", "x")
        ),
    ]
    .concat();
    let m = model(&graph);
    let top = emit_pipeline::emit(&m.select(None).unwrap());
    assert!(top.contains("duplicate Goto tag"));
    assert!(top.contains("missing Goto for tag"));
    assert!(top.contains("virtual wire cycle"));
    let child = emit_pipeline::emit(&m.select(Some("child")).unwrap());
    assert!(child.contains("missing Goto for tag"));
    assert!(m.root.wires.is_empty());
}

#[test]
fn utility_nodes_and_literal_constants() {
    let mut graph = String::from(
        r#"<Block Name="value" BlockType="Constant" SID="0"><P Name="Value">1/4</P></Block>"#,
    );
    for (i, kind) in [
        "Scope",
        "Terminator",
        "Display",
        "ToWorkspace",
        "FromWorkspace",
        "SubSystem",
    ]
    .iter()
    .enumerate()
    {
        graph += &format!(r#"<Block Name="m{i}" BlockType="{kind}"/>"#);
    }
    for (i, name) in [
        " System Generator",
        "Vitis Model Composer Hub",
        "VMC Hub",
        "Model Composer Hub",
        "XSG_core_config",
    ]
    .iter()
    .enumerate()
    {
        graph += &reference(&(i + 1).to_string(), &format!("xbsIndex_r4/{name}"), "");
    }
    let lean = pipeline(&graph);
    assert!(lean.contains("unresolved : List String := []"));
    assert!(lean.contains("def annotations : List Node := [node5"));
    assert!(lean.contains(".constant { w := 1, arith := .unsigned, bp := 2 } (1)"));
    let unknown = pipeline(&graph.replace(">1/4<", ">fab_ip<"));
    assert!(unknown.contains("UnresolvedVar(fab_ip)"));
    assert!(!unknown.contains("def stage0"));
}

#[test]
fn slice_width_controls_the_primitive_and_stage_type() {
    for (mode, location, op, suffix) in [
        ("Lower", "bit0=0;base0=LSB of Input", "sliceL", " false"),
        ("Upper", "bit1=0;base1=MSB of Input", "sliceU", ""),
    ] {
        let slice = |width, flag| {
            sg(
                "1",
                "Slice",
                &format!(
                    "mode={mode} Bit Location + Width;{location};nbits={width};boolean_output={flag}"
                ),
            )
        };
        for (width, flag, bo, ty) in [
            (1, "on", true, "flagTy"),
            (1, "off", false, "(packed 1)"),
            (3, "on", false, "(packed 3)"),
        ] {
            let graph = slice(width, flag)
                + &sg("2", "Delay", "latency=1;reg_retiming=off")
                + &wire("1", "2");
            let m = model(&graph);
            let selection = m.select(None).unwrap();
            let expected = format!(".{op} {width} (0) {bo}{suffix}");
            let t = emit_pipeline::translate(&selection);
            assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
            assert!(t.lean.contains(&expected));
            assert!(
                t.lean
                    .contains(&format!("inlineBlock op0 (Bridge.unary (ty := ty)) {ty}"))
            );
            assert!(t.lean.contains(&format!("stage1 {ty}")));
            assert!(emit_netlist::emit(&selection).contains(&expected));
        }
        for flag in ["on", "off"] {
            let m = model(&slice(0, flag));
            let selection = m.select(None).unwrap();
            assert!(primitive(&m.root.blocks[0], &selection.scope).is_err());
            let t = emit_pipeline::translate(&selection);
            assert!(
                t.diagnostics
                    .iter()
                    .any(|d| d.contains("Slice width must be positive"))
            );
            assert!(!t.lean.contains("def stage0 "));
        }
    }
}

#[test]
fn all_inline_modes_elaborate() {
    let mut graph = String::new();
    let variants = [
        (
            "Constant",
            "const=3/8;arith_type=Unsigned;n_bits=8;bin_pt=3",
        ),
        (
            "Slice",
            "mode=Two Bit Locations;bit1=-1;bit0=0;base1=MSB of Input;base0=LSB of Input;boolean_output=off",
        ),
        ("Concat", "num_inputs=2"),
        (
            "Reinterpret",
            "force_bin_pt=on;force_arith_type=on;arith_type=Signed;bin_pt=-1",
        ),
        ("Delay", "latency=1;reg_retiming=off"),
        (
            "Counter",
            "n_bits=8;cnt_type=Free Running;operation=Up;arith_type=Unsigned;bin_pt=0;cnt_by_val=1;start_count=0;load_pin=on;rst=on;en=on",
        ),
        ("AddSub", "precision=Full;mode=Subtraction;latency=3"),
        (
            "Logical",
            "precision=Full;logical_function=XOR;inputs=3;latency=2",
        ),
        ("Inverter", "latency=1"),
        (
            "Convert",
            "arith_type=Signed;n_bits=8;bin_pt=1;quantization=Truncate;overflow=Wrap;latency=2",
        ),
        (
            "Mult",
            "precision=Full;latency=2;use_behavioral_HDL=off;use_embedded=on",
        ),
        ("Relational", "mode=a!=b;op_type=Bool;latency=1;en=on"),
        ("Mux", "precision=Full;inputs=2;latency=2"),
        ("Scale", "scale_factor=-4"),
        (
            "Negate",
            "arith_type=Signed;precision=User Defined;quantization=Truncate;n_bits=8;bin_pt=0;overflow=Wrap;latency=1",
        ),
        ("Register", "rst=on;en=on;init=-1"),
        (
            "Shift",
            "shift_dir=Right;shift_bits=3;precision=Full;latency=1",
        ),
        (
            "ROM",
            "depth=3;initVector=[0 1 2];latency=1;distributed_mem=Block RAM;n_bits=4;arith_type=Unsigned;bin_pt=0",
        ),
        (
            "Assert",
            "assert_type=on;type_source=Explicitly;n_bits=4;arith_type=Unsigned;bin_pt=0",
        ),
        (
            "AddSub",
            "precision=Full;mode=Addition;latency=1;use_behavioral_HDL=on;hw_selection=Fabric",
        ),
        (
            "AddSub",
            "precision=User Defined;mode=Addition;latency=1;arith_type=Unsigned;n_bits=8;bin_pt=0;quantization=Truncate;overflow=Wrap",
        ),
        (
            "Mux",
            "precision=User Defined;latency=1;inputs=3;arith_type=Unsigned;n_bits=8;bin_pt=0;quantization=Truncate;overflow=Wrap",
        ),
        (
            "Mult",
            "precision=User Defined;latency=2;use_behavioral_HDL=off;use_embedded=on;arith_type=Signed;n_bits=8;bin_pt=0;quantization=Truncate;overflow=Wrap",
        ),
        (
            "Slice",
            "mode=Upper Bit Location + Width;nbits=1;bit1=0;base1=MSB of Input;boolean_output=on",
        ),
        (
            "Slice",
            "mode=Lower Bit Location + Width;nbits=3;bit0=0;base0=LSB of Input;boolean_output=on",
        ),
    ];
    for (i, (op, fields)) in variants.iter().enumerate() {
        graph += &sg(&i.to_string(), op, fields);
    }
    graph += &wire("0", "1");
    graph += &wire("1", "3");
    graph += &wire("3", "4");
    graph += &wire("4", "8");
    graph += &wire("8", "13");
    graph += &wire("13", "16");
    let m = model(&graph);
    let selection = m.select(None).unwrap();
    let t = emit_pipeline::translate(&selection);
    assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
    for pattern in ["def stage", "theorem shape", "theorem spec"] {
        assert_eq!(t.lean.matches(pattern).count(), variants.len());
    }
    assert!(t.lean.contains("theorem chain16_sync"));
    assert!(!t.lean.contains("theorem sync15 "));
    lean_check("InlineModes", &t.lean);
    lean_check("NetlistModes", &emit_netlist::emit(&selection));
}

#[test]
fn external_ports_and_memory_keep_pin_numbers() {
    let graph=[
        r#"<Block Name="first" BlockType="Inport"><P Name="Port">3</P></Block>
        <Block Name="last" BlockType="Outport"><P Name="Port">2</P></Block>
        <Block Name="external" BlockType="FromWorkspace"><P Name="OutDataTypeStr">uint32</P></Block>
        <Block Name="tap" BlockType="ToWorkspace"/>"#.into(),
        sg("0","ROM","depth=2;initVector=[0 1];latency=1;distributed_mem=Block RAM;n_bits=1;arith_type=Unsigned;bin_pt=0").replace("b0","current_map"),
        sg("1","Dual Port RAM","depth=2;initVector=zeros(1,2);latency=2;distributed_mem=Block RAM;n_bits=8;arith_type=Unsigned;bin_pt=0"),
        wire("external","tap")
    ].concat();
    let t = emit_netlist::translate(&model(&graph).select(None).unwrap());
    assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
    for term in [".ext 4 ", ".tap 3 ", ".romLoop ", ".dualPortRam "] {
        assert!(t.lean.contains(term))
    }
    lean_check("ExternalPins", &t.lean);
}

#[test]
fn catalog_specs_and_platform_contracts_elaborate() {
    let mut graph = String::new();
    for (i, e) in CATALOG.iter().filter(|e| e.kind == "platform").enumerate() {
        graph += &reference(&format!("p{i}"), &format!("{}/{}", e.library, e.family), "");
    }
    for (family, fields) in [
        (
            "simple_bram_vacc",
            "vec_len=16;n_bits=8;bin_pt=7;arith_type=Signed",
        ),
        (
            "bus_convert",
            "misc=off;of=off;cmplx=off;n_bits_in=8;n_bits_out=4;bin_pt_in=7;bin_pt_out=3;type_in=1;type_out=1;quantization=0;overflow=0;latency=2",
        ),
        ("power", "BitWidth=8;add_latency=2;mult_latency=3"),
        (
            "delay_bram",
            "DelayLen=9;bram_latency=2;async=off;use_dsp48=off",
        ),
        ("sync_delay", "DelayLen=1"),
        ("edge", ""),
        ("posedge", ""),
        ("negedge", ""),
        ("ri_to_c", ""),
    ] {
        let e = catalog::lookup(family).unwrap();
        let ps: String = fields
            .split(';')
            .filter_map(|f| f.split_once('='))
            .map(|(k, v)| format!(r#"<P Name="{k}">{v}</P>"#))
            .collect();
        graph += &reference(family, &format!("{}/{}", e.library, e.family), &ps);
    }
    let t = emit_pipeline::translate(&model(&graph).select(None).unwrap());
    assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
    assert_eq!(
        t.lean.matches("theorem contract").count(),
        CATALOG.iter().filter(|e| e.kind == "platform").count()
    );
    assert_eq!(t.lean.matches("theorem spec").count(), 9);
    lean_check("CatalogContracts", &t.lean);
}

fn link(a: &str, sp: u32, b: &str, dp: u32) -> String {
    format!(r#"<Line><P Name="Src">{a}#out:{sp}</P><P Name="Dst">{b}#in:{dp}</P></Line>"#)
}

fn port(id: &str, kind: &str, n: u32) -> String {
    format!(r#"<Block Name="p{id}" SID="{id}" BlockType="{kind}"><P Name="Port">{n}</P></Block>"#)
}

fn child(id: &str, parts: &[String]) -> String {
    format!(
        r#"<Block Name="child{id}" SID="{id}" BlockType="SubSystem"><System>{}</System></Block>"#,
        parts.concat()
    )
}

fn uint8(id: &str, v: u8) -> String {
    sg(
        id,
        "Constant",
        &format!("const={v};arith_type=Unsigned;n_bits=8;bin_pt=0"),
    )
}

#[test]
fn nested_boundaries_preserve_port_order_and_inherited_tags() {
    let inner = child(
        "nested",
        &[
            port("b", "Inport", 2),
            port("a", "Inport", 1),
            tagged("read", "From", "upper"),
            sg("cat", "Concat", "num_inputs=3"),
            port("z", "Outport", 1),
            link("b", 1, "cat", 3),
            link("read", 1, "cat", 1),
            link("a", 1, "cat", 2),
            wire("cat", "z"),
        ],
    );
    let outer = child(
        "outer",
        &[
            inner,
            port("in", "Inport", 1),
            port("out", "Outport", 1),
            uint8("byte", 3),
            wire("in", "nested"),
            link("byte", 1, "nested", 2),
            wire("nested", "out"),
        ],
    );
    let graph = [
        outer,
        uint8("hi", 1),
        uint8("lo", 2),
        tagged("tag", "Goto", "upper"),
        port("out", "Outport", 1),
        wire("lo", "outer"),
        wire("hi", "tag"),
        wire("outer", "out"),
    ]
    .concat();
    let lean = pipeline(&graph);
    assert_eq!(lean.matches("def subsystem ").count(), 2);
    assert_eq!(lean.matches("def diagram :").count(), 3);
    assert_eq!(
        lean.matches("def unresolved : List String := []").count(),
        3
    );
    assert!(lean.contains(r#"inputPins : List String := ["pa", "pb", "From upper"]"#));
    assert!(lean.contains("def stage0 := sub0.subsystem.block"));
    lean_check(
        "NestedPorts",
        &format!(
            r#"{lean}
open SlxGenerated Casper.Simulink
example : SyncContract diagram 0 := diagram_sync
example : extOut.ty ⟨0, by decide⟩ = packed 24 := rfl
#guard ((diagram.run (fun _ => Diagram.zeroFrame extIn) 0).data ⟨0, by decide⟩).toNat == 66051
"#
        ),
    );
}

#[test]
fn global_tag_crosses_siblings_and_opaque_pins_stay_open() {
    let goto = tagged("tag", "Goto", "bus")
        .replace("</Block>", r#"<P Name="TagVisibility">global</P></Block>"#);
    let left = child("a", &[uint8("v", 42), goto, wire("v", "tag")]);
    let right = child(
        "b",
        &[
            tagged("read", "From", "bus"),
            reference("opaque", "xbsIndex_r4/Black Box", ""),
            port("z", "Outport", 1),
            wire("read", "opaque"),
            link("opaque", 2, "z", 1),
        ],
    );
    let lean = pipeline(&[right, left, port("out", "Outport", 1), wire("b", "out")].concat());
    assert!(lean.contains("unsupported primitive xbsIndex_r4/Black Box"));
    assert!(lean.contains(r#"outputPins : List String := ["Goto bus"]"#));
    assert!(lean.contains(r#"inputPins : List String := ["From bus", "external node1:2"]"#));
    assert!(!lean.contains("missing Goto"));
    assert!(!lean.contains("retained as topology only"));
    assert!(!lean.contains("constZero"));
    lean_check("GlobalTag", &lean);
}

#[test]
fn dag_uses_physical_lanes_for_permutation_fanout_and_extension() {
    let graph = [
        uint8("v", 0xab),
        reference(
            "split",
            "casper_library_flow_control/bus_expand",
            r#"<P Name="outputNum">2</P><P Name="outputWidth">4</P>"#,
        ),
        sg("cat", "Concat", "num_inputs=3"),
        sg("delay", "Delay", "latency=1;reg_retiming=off"),
        reference(
            "reg",
            "xps_library/Memory/software_register",
            r#"<P Name="io_dir">To Processor</P><P Name="bitwidths">16</P>"#,
        ),
        port("out", "Outport", 1),
        link("split", 2, "cat", 3),
        link("split", 1, "cat", 2),
        link("split", 2, "cat", 1),
        wire("v", "split"),
        wire("cat", "delay"),
        wire("delay", "reg"),
        wire("reg", "out"),
    ]
    .concat();
    let lean = pipeline(&graph);
    assert!(
        lean.contains("def unresolved : List String := []"),
        "{lean}"
    );
    assert!(lean.contains("stage3 (packed 12)"));
    assert!(lean.contains("Diagram.zeroExt 12 16"));
    assert!(lean.contains("theorem diagram_sync : SyncContract diagram 2"));
    lean_check(
        "PinFanout",
        &format!(
            r#"{lean}
open SlxGenerated Casper.Simulink
#guard ((diagram.run (fun _ => Diagram.zeroFrame extIn) 2).data ⟨0, by decide⟩).toNat == 0xbab
"#
        ),
    );
    let narrow = pipeline(&graph.replace("bitwidths\">16", "bitwidths\">8"));
    assert!(narrow.contains("node3:1 → node4:1: incompatible input (packed 12) → (packed 8)"));
    assert!(!narrow.contains("Diagram.zeroExt 12 8"));
    lean_check("NarrowOpenPin", &narrow);
}

#[test]
fn registered_feedback_is_zero_initially_and_samples_once_per_tick() {
    let graph = [
        sg(
            "xor",
            "Logical",
            "logical_function=XOR;precision=Full;inputs=2;latency=0",
        ),
        uint8("one", 1),
        port("y", "Outport", 1),
        link("xor", 1, "xor", 2),
        wire("one", "xor"),
        wire("xor", "y"),
    ]
    .concat();
    let lean = pipeline(&graph);
    assert!(lean.contains("Diagram.causalLoop (fb := feedbackPins)"));
    assert!(!lean.contains("theorem diagram_sync"));
    assert!(lean.contains("def unresolved : List String := []"));
    lean_check(
        "ToggleFeedback",
        &format!(
            r#"{lean}
open SlxGenerated Casper.Simulink
example : Diagram.Causal diagram := diagram_causal
#guard (List.range 5).map (fun t => ((diagram.run (fun _ => Diagram.zeroFrame extIn) t).data ⟨0, by decide⟩).toNat) == [1,0,1,0,1]
"#
        ),
    );
}

#[test]
fn seven_pin_concat_proves_both_exact_fit_and_real_overflow() {
    for (width, sum) in [(1, 32), (4, 38)] {
        let mut graph = [
            sg("cat", "Concat", "num_inputs=7"),
            sg(
                "pad",
                "Constant",
                "const=0;arith_type=Unsigned;n_bits=26;bin_pt=0",
            ),
            sg("flag", "Constant", "const=1;arith_type=Boolean"),
            sg(
                "valid",
                "Constant",
                &format!("const=1;arith_type=Unsigned;n_bits={width};bin_pt=0"),
            ),
            reference(
                "reg",
                "xps_library/Memory/software_register",
                r#"<P Name="io_dir">To Processor</P><P Name="bitwidths">32</P>"#,
            ),
            wire("cat", "reg"),
        ]
        .concat();
        for n in (1..=7).rev() {
            graph += &link(
                match n {
                    1 => "pad",
                    2..=5 => "flag",
                    _ => "valid",
                },
                1,
                "cat",
                n,
            );
        }
        let t = emit_pipeline::translate(&model(&graph).select(None).unwrap());
        assert!(
            t.lean
                .lines()
                .any(|line| line.starts_with("theorem concatWidth0 ")
                    && line.ends_with(&format!(").w = {sum} := rfl"))),
            "{:?}",
            t.diagnostics
        );
        if width == 1 {
            assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
        } else {
            assert_eq!(
                t.diagnostics,
                ["node0:1 → node4:1: incompatible input (packed 38) → (packed 32)"]
            );
            assert!(t.lean.contains("open node4:1"));
        }
        lean_check(&format!("SevenPins{sum}"), &t.lean);
    }
}

#[test]
fn scoped_tags_respect_visibility_and_local_shadowing() {
    let graph = |visibility| {
        let goto = tagged("g", "Goto", "bus").replace(
            "</Block>",
            &format!(r#"<P Name="TagVisibility">{visibility}</P></Block>"#),
        );
        let writer = child("a", &[uint8("v", 42), goto, wire("v", "g")]);
        let reader = child(
            "b",
            &[
                tagged("read", "From", "bus"),
                port("z", "Outport", 1),
                wire("read", "z"),
            ],
        );
        let local = child(
            "c",
            &[
                uint8("v", 7),
                tagged("g", "Goto", "bus"),
                wire("v", "g"),
                tagged("read", "From", "bus"),
                port("z", "Outport", 1),
                wire("read", "z"),
            ],
        );
        [
            tagged("scope", "GotoTagVisibility", "bus"),
            reader,
            writer,
            local,
            port("x", "Outport", 1),
            port("y", "Outport", 2),
            wire("b", "x"),
            wire("c", "y"),
        ]
        .concat()
    };
    let lean = pipeline(&graph("scoped"));
    assert!(!lean.contains("missing Goto"));
    lean_check(
        "ScopedTags",
        &format!(
            r#"{lean}
open SlxGenerated Casper.Simulink
#guard ((diagram.run (fun _ => Diagram.zeroFrame extIn) 0).data ⟨0, by decide⟩).toNat == 42
#guard ((diagram.run (fun _ => Diagram.zeroFrame extIn) 0).data ⟨1, by decide⟩).toNat == 7
"#
        ),
    );
    let local = pipeline(&graph("local"));
    assert!(local.contains("missing Goto"));
    assert!(!local.contains("Goto bus"));
    lean_check("LocalTags", &local);
}

#[test]
fn register_demand_reaches_an_inherited_input_through_delays() {
    let graph = [
        port("x", "Inport", 1),
        sg("d", "Delay", "latency=1;reg_retiming=off"),
        sg("d2", "Delay", "latency=2;reg_retiming=off"),
        reference(
            "reg",
            "xps_library/Memory/software_register",
            r#"<P Name="io_dir">To Processor</P><P Name="bitwidths">16</P>"#,
        ),
        wire("x", "d"),
        wire("d", "d2"),
        wire("d2", "reg"),
    ]
    .concat();
    let lean = pipeline(&graph);
    assert!(lean.contains("def extIn : Ports := Diagram.pins [(packed 16)]"));
    assert!(lean.contains("def unresolved : List String := []"));
    lean_check("InheritedInput", &lean);
}

#[test]
fn child_uses_declared_width_and_exposes_its_processor_write() {
    // A user-defined block can have the same name as a library family.
    let serial = child(
        "box",
        &[
            port("x", "Inport", 1)
                .replace("</Block>", r#"<P Name="OutDataTypeStr">uint8</P></Block>"#),
            reference(
                "reg",
                "xps_library/Memory/software_register",
                r#"<P Name="io_dir">To Processor</P><P Name="bitwidths">8</P>"#,
            ),
            wire("x", "reg"),
        ],
    )
    .replace("childbox", "bus_expand");
    let graph = [
        serial,
        sg(
            "v",
            "Constant",
            "const=6;arith_type=Unsigned;n_bits=4;bin_pt=0",
        ),
        wire("v", "box"),
    ]
    .concat();
    let lean = pipeline(&graph);
    assert!(lean.contains("def stage0 := sub0.subsystem.block"));
    assert!(lean.contains("Diagram.zeroExt 4 8"));
    assert!(lean.contains("sub0.node1 processor gateway"));
    lean_check("ChildGateway", &lean);
}

#[test]
fn shared_bram_axi_wishbone_and_standalone_diagrams_preserve_latency_and_read_order() {
    let bram_subsystem = |prim: &str, core: &str| {
        child(
            "mem",
            &[
                port("addr", "Inport", 1),
                port("din", "Inport", 2),
                port("we", "Inport", 3),
                reference(
                    "bram",
                    "xps_library/Memory/shared_bram",
                    &format!(
                        r#"<P Name="data_width">32</P><P Name="addr_width">8</P><P Name="reg_prim_output">{prim}</P><P Name="reg_core_output">{core}</P>"#
                    ),
                ),
                port("dout", "Outport", 1),
                link("addr", 1, "bram", 1),
                link("din", 1, "bram", 2),
                link("we", 1, "bram", 3),
                link("bram", 1, "dout", 1),
            ],
        )
    };
    let typed_in = |id: &str, n: u32, dt: &str| {
        port(id, "Inport", n).replace(
            "</Block>",
            &format!(r#"<P Name="OutDataTypeStr">{dt}</P></Block>"#),
        )
    };
    let top_io = [
        typed_in("addr", 1, "uint8"),
        typed_in("din", 2, "uint32"),
        typed_in("we", 3, "boolean"),
        port("dout", "Outport", 1),
        link("addr", 1, "mem", 1),
        link("din", 1, "mem", 2),
        link("we", 1, "mem", 3),
        link("mem", 1, "dout", 1),
    ]
    .concat();
    let xsg = |hw_sys: &str| {
        format!(
            r#"<Block BlockType="SubSystem" Name="XSG" SID="xsg"><P Name="Tag">xps:xsg</P><Mask><Type>xsg core config</Type><MaskParameter Name="hw_sys"><Value>{hw_sys}</Value></MaskParameter></Mask></Block>"#
        )
    };
    let harness = |expected_sync: u64, env_field: &str, expected_trace: &str| {
        format!(
            r#"
open SlxGenerated Casper.Simulink

example (env : DiagramEnv) : SyncContract (diagram env) {expected_sync} := diagram_sync env

def testEnv : DiagramEnv := {{ {env_field} := [fun _ => BitVec.ofNat 32 11] }}

def writeThenRead : Stream extIn := fun t =>
  ⟨fun
    | ⟨0, _⟩ => BitVec.ofNat 8 0
    | ⟨1, _⟩ => BitVec.ofNat 32 99
    | ⟨2, _⟩ => BitVec.ofBool (t == 0),
   t == 0⟩

#guard (List.range 4).map (fun t => (((diagram testEnv).run writeThenRead t).data ⟨0, by decide⟩).toNat) == {expected_trace}
"#
        )
    };

    // 1. AXI4-Lite (RFSoC4x2): ignores reg_prim_output=on & reg_core_output=on -> latency 1, write-first.
    let axi_m = model(&format!(
        "{}{}{}",
        xsg("RFSoC4x2:xczu48dr-ffvg1517-2-e"),
        bram_subsystem("on", "on"),
        top_io
    ));
    let axi_top = emit_pipeline::emit(&axi_m.select(None).unwrap());
    assert!(axi_top.contains("⟨⟨.axi, .w32, false, 8, 0, true, true,"));
    assert!(axi_top.contains("SyncContract (diagram env) 1"));
    lean_check(
        "SharedBramAxiTop",
        &format!(
            "{axi_top}{}",
            harness(1, "sub1_n3_initial", "[0, 99, 99, 99]")
        ),
    );

    // Selecting the nested subsystem directly via --subsystem still inherits the root Model's AXI platform.
    let axi_sub = emit_pipeline::emit(&axi_m.select(Some("childmem")).unwrap());
    assert!(axi_sub.contains("⟨⟨.axi, .w32, false, 8, 0, true, true,"));
    assert!(axi_sub.contains("SyncContract (diagram env) 1"));
    lean_check(
        "SharedBramAxiSub",
        &format!("{axi_sub}{}", harness(1, "n3_initial", "[0, 99, 99, 99]")),
    );

    // 2. Wishbone (SNAP): read-first (UpdateReadFirst) and latency = 1 + prim + core.
    let wb1_m = model(&format!(
        "{}{}{}",
        xsg("SNAP:xc7k160t"),
        bram_subsystem("off", "off"),
        top_io
    ));
    let wb1 = emit_pipeline::emit(&wb1_m.select(Some("childmem")).unwrap());
    assert!(wb1.contains("⟨⟨.wishbone, .w32, false, 8, 0, false, false,"));
    assert!(wb1.contains("SyncContract (diagram env) 1"));
    lean_check(
        "SharedBramWishbone1",
        &format!("{wb1}{}", harness(1, "n3_initial", "[0, 11, 99, 99]")),
    );

    let wb2_m = model(&format!(
        "{}{}{}",
        xsg("SNAP:xc7k160t"),
        bram_subsystem("on", "off"),
        top_io
    ));
    let wb2 = emit_pipeline::emit(&wb2_m.select(None).unwrap());
    assert!(wb2.contains("⟨⟨.wishbone, .w32, false, 8, 0, true, false,"));
    assert!(wb2.contains("SyncContract (diagram env) 2"));
    lean_check(
        "SharedBramWishbone2",
        &format!("{wb2}{}", harness(2, "sub1_n3_initial", "[0, 0, 11, 99]")),
    );

    // 3. Standalone (no XSG): write-first and latency = 1 + prim + core.
    let sa_m = model(&format!("{}{}", bram_subsystem("on", "off"), top_io));
    let sa = emit_pipeline::emit(&sa_m.select(None).unwrap());
    assert!(sa.contains("⟨⟨.standalone, .w32, false, 8, 0, true, false,"));
    assert!(sa.contains("SyncContract (diagram env) 2"));
    lean_check(
        "SharedBramStandalone2",
        &format!("{sa}{}", harness(2, "sub0_n3_initial", "[0, 0, 99, 99]")),
    );
}
