//! Exercise the real archive reader, dispatch, stage renderer and composer.
//! With CASPER_SLX_LEAN_CHECK, also execute the emitted blocks on pin traces.
use casper_slx::{Translation, emit_pipeline, slx::Model};
use std::{
    io::{Cursor, Write},
    process::{Command, Stdio},
};
use zip::{ZipWriter, write::SimpleFileOptions};

fn block(id: u32, op: &str, fields: &[(&str, &str)]) -> String {
    let params: String = fields
        .iter()
        .map(|(k, v)| format!(r#"<P Name="{k}"><![CDATA[{v}]]></P>"#))
        .collect();
    format!(
        r#"<Block Name="{op}{id}" SID="{id}" BlockType="Reference">
        <P Name="SourceBlock">xbsIndex_r4/{op}</P>
        <InstanceData>{params}</InstanceData></Block>"#
    )
}

fn wire(src: u32, dst: u32, pin: u32) -> String {
    format!(r#"<Line><P Name="Src">{src}#out:1</P><P Name="Dst">{dst}#in:{pin}</P></Line>"#)
}

fn translate(graph: &str) -> Translation {
    let mut z = ZipWriter::new(Cursor::new(Vec::new()));
    z.start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    write!(z, "<Model><System>{graph}</System></Model>").unwrap();
    let m = Model::read(z.finish().unwrap(), "sysgen_ext").unwrap();
    emit_pipeline::translate(&m.select(None).unwrap())
}

fn resolved(graph: &str) -> String {
    let t = translate(graph);
    assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
    assert!(t.lean.contains("import CasperLean.Core.SysgenExt\n"));
    assert!(t.lean.contains("import CasperLean.Core.NetlistPorts\n"));
    t.lean
}

fn check(lean: &str, examples: &str) {
    let Some(path) = std::env::var_os("CASPER_SLX_LEAN_CHECK") else {
        return;
    };
    let mut child = Command::new(path)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(
        child.stdin.take().unwrap(),
        "{lean}\nopen Casper.Simulink SlxGenerated\n{examples}"
    )
    .unwrap();
    let r = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&r.stdout);
    assert!(
        r.status.success() && !stdout.contains("warning:"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&r.stderr)
    );
}

fn counter(id: u32, edits: &[(&str, &str)]) -> String {
    let mut fields = vec![
        ("cnt_type", "Count Limited"),
        ("operation", "Up"),
        ("n_bits", "5"),
        ("arith_type", "Unsigned"),
        ("bin_pt", "0"),
        ("cnt_to", "22"),
        ("start_count", "0"),
        ("cnt_by_val", "1"),
        ("rst", "off"),
        ("load_pin", "off"),
        ("en", "off"),
    ];
    fields.retain(|(key, _)| !edits.iter().any(|(k, _)| k == key));
    fields.extend_from_slice(edits);
    block(id, "Counter", &fields)
}

#[test]
fn limited_counts_wrap_and_control_priority_while_free_running_stays_inline() {
    let graph = [
        counter(0, &[("cnt_to", "200000000 - 1"), ("n_bits", "32")]),
        counter(1, &[("rst", "on")]),
        counter(
            2,
            &[
                ("cnt_type", "Count limited"),
                ("cnt_to", "7"),
                ("operation", "Down"),
                ("rst", "on"),
                ("en", "on"),
                ("start_count", "19"),
                ("cnt_by_val", "3"),
            ],
        ),
        counter(3, &[("cnt_type", "Free Running")]),
        counter(
            5,
            &[
                ("cnt_type", "Free running"),
                ("load_pin", "on"),
                ("rst", "on"),
                ("en", "on"),
                ("start_count", "3"),
            ],
        ),
        block(4, "Delay", &[("latency", "2"), ("reg_retiming", "off")]),
        wire(0, 4, 1),
    ]
    .concat();
    let lean = resolved(&graph.replace("xbsIndex_r4/", "hdlBasic/"));
    assert!(lean.contains("limit := 199999999"));
    assert!(lean.contains("def op3 : Casper.HW.Prim := .counter"));
    assert!(lean.contains("inlineBlock op3 noData (packed 5) (some 0)"));
    assert!(lean.contains("theorem sync0 : SyncContract (stage0) 0"));
    assert!(lean.contains("theorem chain5_sync : SyncContract (chain5).block 2"));
    assert!(lean.contains("stage4 ([flagTy, (packed 5), flagTy, flagTy] : List Casper.HW.Ty).get"));
    assert!(!lean.contains("theorem sync1 "));
    assert!(!lean.contains("theorem sync2 "));
    check(
        &lean,
        r#"
def reset : Stream (single flagTy) := fun t => ⟨fun _ => if t == 24 then 1 else 0, true⟩
#guard [0, 21, 22, 23, 24, 25].map (fun t => (((stage1 flagTy).run reset t).data ()).toNat)
    == [0, 21, 22, 0, 1, 0]
#guard !((stage1 flagTy).run reset 5).sync
def controls : Stream (pins (n := 2) (fun _ => flagTy)) := fun t =>
  ⟨fun i => if i.val == 0 then (if t == 6 then 1 else 0) else (if t == 1 || t == 6 then 0 else 1), true⟩
#guard (List.range 8).map (fun t => (((stage2 (fun _ => flagTy)).run controls t).data ()).toNat)
    == [19,16,16,13,10,7,19,19]
def ctrTy := ([flagTy, packed 5, flagTy, flagTy] : List Casper.HW.Ty).get
def ctrPins : Stream (pins ctrTy) := fun t =>
  let rows := [[0,5,0,1], [1,27,0,1], [1,17,0,0], [0,2,0,1], [1,18,1,0], [1,27,1,1]]
  ⟨fun i => BitVec.ofNat _ ((rows.getD t []).getD i.val 0), true⟩
#guard (List.range 7).map (fun t => (((stage4 ctrTy).run ctrPins t).data ()).toNat)
    == [3,4,27,27,28,3,3]
"#,
    );
}

#[test]
fn limited_counter_requires_reachable_terminal_and_no_load() {
    for (edits, reason) in [
        (vec![("load_pin", "on")], "load_pin"),
        (vec![("cnt_by_val", "0")], "positive"),
        (vec![("cnt_by_val", "5")], "unreachable"),
        (vec![("start_count", "23")], "unreachable"),
        (vec![("operation", "Down")], "unreachable"),
        (
            vec![
                ("operation", "Down"),
                ("start_count", "31"),
                ("cnt_by_val", "2"),
            ],
            "unreachable",
        ),
    ] {
        let t = translate(&counter(0, &edits));
        assert!(
            t.diagnostics.iter().any(|d| d.contains(reason)),
            "{:?}",
            t.diagnostics
        );
        assert!(!t.lean.contains("def stage0"));
    }
    resolved(&counter(0, &[("start_count", "22"), ("cnt_by_val", "3")]));
}

fn fifo(id: u32, mode: &str, depth: &str, latency: &str) -> String {
    block(
        id,
        "FIFO",
        &[
            ("depth", depth),
            ("performance_options", mode),
            ("rst", "on"),
            ("rst_latency", latency),
            ("en", "on"),
            ("use_dcount", "on"),
            ("use_percent_full_port", "on"),
            ("percent_nbits", "2"),
            ("use_almost_empty", "on"),
            ("almost_empty_thresh", "1"),
            ("use_almost_full", "on"),
            ("almost_full_thresh", "2"),
            ("Ports", "[5, 7]"),
        ],
    )
}

#[test]
fn both_fifo_modes_pin_order_bounds_and_reset_latency() {
    let graph = [
        fifo(0, "First_Word_Fall_Through", "2", "1"),
        fifo(1, "Standard_FIFO", "2", "1"),
        block(
            2,
            "FIFO",
            &[
                ("depth", "1K"),
                ("performance_options", "First_Word_Fall_Through"),
                ("rst", "on"),
                ("rst_latency", "2"),
                ("en", "off"),
                ("use_percent_full_port", "on"),
                ("percent_nbits", "1"),
                ("use_almost_full", "off"),
                ("use_almost_empty", "off"),
                ("use_dcount", "off"),
                ("Ports", "[4, 4]"),
            ],
        ),
    ]
    .concat();
    let lean = resolved(&graph);
    assert!(lean.contains("depth := 1024, fwft := true, rst := true, rstLatency := 2"));
    assert!(lean.contains("def stage2 (dinTy : Casper.HW.Ty) := SysgenExt.Fifo.block cfg2 dinTy"));
    assert!(!lean.contains("theorem sync"));
    check(
        &lean,
        r#"
open Casper.Simulink.SysgenExt
def dt := signedTy 8 3
#guard (List.ofFn fun i : Fin 5 => (Fifo.inputs cfg0 dt).ty i) ==
  [dt, flagTy, flagTy, flagTy, flagTy]
#guard (List.ofFn fun i : Fin 7 => (Fifo.outputs cfg0 dt).ty i) ==
  [dt, flagTy, flagTy, packed 2, packed 2, flagTy, flagTy]
#guard (List.ofFn fun i : Fin 4 => (Fifo.outputs cfg2 dt).ty i) ==
  [dt, flagTy, packed 1, flagTy]
def fifoIn : Stream (Fifo.inputs cfg0 dt) := fun t =>
  let rows := [[11,1,1,0,1], [12,1,0,0,1], [13,1,1,0,1], [14,1,1,0,0],
               [15,1,1,0,1], [16,1,0,1,0]]
  ⟨fun i => BitVec.ofNat _ ((rows.getD t []).getD i.val 0), true⟩
def flags (t : Nat) := List.ofFn fun i : Fin 7 => (((stage0 dt).run fifoIn t).data i).toNat
#guard flags 0 == [0,1,1,0,0,0,0]
#guard flags 1 == [11,0,1,1,2,0,0]
#guard flags 2 == [11,0,0,2,3,1,1]
#guard flags 3 == [12,0,1,1,2,0,0]
#guard flags 4 == flags 3
#guard flags 5 == [15,0,1,1,2,0,0]
#guard flags 6 == flags 0
#guard (List.range 7).map (fun t => (((stage1 dt).run fifoIn t).data (0 : Fin 7)).toNat) ==
  [0,0,0,11,11,12,0]
def delayed : Stream (Fifo.inputs cfg2 dt) := fun t =>
  ⟨fun i => BitVec.ofNat _ (([[9,1,0,0], [0,0,0,1]].getD t []).getD i.val 0), false⟩
#guard (List.range 4).map (fun t => (((stage2 dt).run delayed t).data (0 : Fin 4)).toNat) == [0,9,9,0]
"#,
    );
}

#[test]
fn fifo_depth_popups_and_expressions() {
    for (raw, expected) in [
        ("16", 16),
        ("'32'", 32),
        ("2K", 2048),
        ("64K", 65536),
        ("128K", 131072),
        ("2^7 + 3", 131),
    ] {
        let lean = resolved(&fifo(0, "Standard FIFO", raw, "1"));
        assert!(lean.contains(&format!("depth := {expected},")));
    }
}

#[test]
fn lfsr_feedback_seed_reload_serial_and_parallel_ports() {
    let graph = [
        block(
            0,
            "LFSR",
            &[
                ("n_bits", "64"),
                ("lfsr_type", "Fibonacci"),
                ("gate_type", "XNOR"),
                ("polynomial", "'6c00000000000001'"),
                ("rst_value", "'0FFFFFFFFFFFFFFF'"),
                ("rst", "on"),
                ("en", "off"),
                ("reloadable_seed", "off"),
                ("output_type", "on"),
                ("arith_type", "Signed  (2's comp)"),
                ("bin_pt", "63"),
                ("Ports", "[1, 1]"),
            ],
        ),
        block(
            1,
            "LFSR",
            &[
                ("n_bits", "4"),
                ("lfsr_type", "Galois"),
                ("gate_type", "XOR"),
                ("polynomial", "9"),
                ("rst_value", "1"),
                ("rst", "on"),
                ("en", "on"),
                ("reloadable_seed", "on"),
                ("input_type", "on"),
                ("output_type", "on"),
                ("arith_type", "Unsigned"),
                ("bin_pt", "0"),
                ("Ports", "[4, 1]"),
            ],
        ),
        block(
            2,
            "LFSR",
            &[
                ("n_bits", "32"),
                ("lfsr_type", "Fibonacci"),
                ("gate_type", "XOR"),
                ("polynomial", "C0000401"),
                ("rst_value", "12345678"),
                ("output_type", "on"),
                ("arith_type", "Unsigned"),
                ("bin_pt", "0"),
            ],
        ),
        block(
            3,
            "LFSR",
            &[
                ("n_bits", "4"),
                ("lfsr_type", "Galois"),
                ("gate_type", "XNOR"),
                ("polynomial", "9"),
                ("rst_value", "2"),
                ("output_type", "off"),
                ("reloadable_seed", "on"),
                ("input_type", "off"),
                ("Ports", "[2, 1]"),
            ],
        ),
    ]
    .concat();
    let lean = resolved(&graph);
    assert!(lean.contains("ty := (signedTy 64 (63))"));
    assert!(lean.contains("theorem sync2 : SyncContract (stage2) 0"));
    assert!(!lean.contains("theorem sync0 "));
    check(
        &lean,
        r#"
def lfsrReset : Stream (single flagTy) := fun t => ⟨fun _ => if t == 2 then 1 else 0, false⟩
example : SimulinkBlock (single flagTy) (single (signedTy 64 63)) := stage0 flagTy
#guard (List.range 4).map (fun t => (((stage0 flagTy).run lfsrReset t).data ()).toNat)
    == [0x0fffffffffffffff, 0x1fffffffffffffff, 0x3fffffffffffffff, 0x0fffffffffffffff]
def seedIn : Stream (pins (n := 4) (fun _ => packed 8)) := fun t =>
  let rows := [[0,0,0,1], [0,0,0,1], [19,1,0,1], [5,1,0,0], [5,1,1,0]]
  ⟨fun i => BitVec.ofNat _ ((rows.getD t []).getD i.val 0), false⟩
#guard (List.range 6).map (fun t => (((stage1 (fun _ => packed 8)).run seedIn t).data ()).toNat)
    == [1,2,4,3,3,1]
def clockIn : Stream syncOnly := fun _ => ⟨fun i => Empty.elim i, true⟩
#guard (List.range 4).map (fun t => ((stage2.run clockIn t).data ()).toNat)
    == [0x12345678,0x2468acf1,0x48d159e2,0x91a2b3c5]
example : SimulinkBlock (pins (n := 2) (fun _ => flagTy)) (single (packed 1)) :=
  stage3 (fun _ => flagTy)
#guard SysgenExt.Lfsr.advance cfg3 2 == 12
#guard SysgenExt.Lfsr.advance cfg3 8 == 1
#guard SysgenExt.Lfsr.step cfg3 2 (fun _ => 1) == 5
def serial : Stream (pins (n := 2) (fun _ => flagTy)) := fun _ => ⟨fun _ => 1, false⟩
#guard (List.range 4).map (fun t => (((stage3 (fun _ => flagTy)).run serial t).data ()).toNat)
    == [0,0,1,0]
"#,
    );
}

#[test]
fn qt_html_byte_swap_and_named_pins_compose_at_zero_latency() {
    let html = r#"<!DOCTYPE HTML><html><head><style>p, li { white-space: pre-wrap; }</style></head>
        <body><p style="margin:0"><span>out={in[7:0],in[15:8],</span><span>in[23:16],in[31:24], 32&apos;b0}</span></p></body></html>"#;
    let names =
        "port_label('input', 2, 'hi');port_label('input',1,'lo');port_label('output',1,'out');";
    let graph = [
        block(
            0,
            "BitBasher",
            &[
                ("bitexpr", html),
                ("arith_type1", "Unsigned"),
                ("bin_pt1", "0"),
                ("Ports", "[1, 1]"),
            ],
        ),
        block(
            1,
            "BitBasher",
            &[
                (
                    "bitexpr",
                    "out = {hi[3:2], lo[0], 2{lo[1]}, 2'b01, 4'hA, 3'd6};",
                ),
                ("sg_mask_display", names),
                ("Ports", "[2, 1]"),
                ("arith_type1", "Signed"),
                ("bin_pt1", "4"),
            ],
        ),
        r#"<Block Name="lo" SID="2" BlockType="Constant"><P Name="Value">2</P></Block>
           <Block Name="hi" SID="3" BlockType="Constant"><P Name="Value">12</P></Block>"#
            .into(),
        wire(3, 1, 2),
        wire(2, 1, 1),
        block(
            4,
            "BitBasher",
            &[("bitexpr", "out = {hi,lo}"), ("sg_mask_display", names)],
        ),
        block(5, "Delay", &[("latency", "1"), ("reg_retiming", "off")]),
        wire(4, 5, 1),
    ]
    .concat();
    let lean = resolved(&graph);
    assert!(lean.contains(".slice 0 31 24"));
    assert!(lean.contains(".constBits 32 0"));
    assert!(lean.contains(".repeat 2 (.slice 0 1 1)"));
    assert!(lean.contains("theorem chain1_sync : SyncContract (chain1).block 0"));
    assert!(lean.contains("let word0 := singleType (stage4 tys)"));
    check(
        &lean,
        r#"
def bytesIn : Stream (single (packed 32)) := fun _ => ⟨fun _ => 0x12345678, true⟩
#guard SysgenExt.BitBasher.outWidth cfg0 == 64
#guard (((stage0 (packed 32)).run bytesIn 0).data ()).toNat == 0x7856341200000000
#guard ((stage0 (packed 32)).run bytesIn 0).sync
#guard SysgenExt.BitBasher.eval cfg1 (fun i => if i == 0 then 2 else 12) == 0x36d6
#guard singleType (stage1 (fun _ => packed 4)) == signedTy 14 4
#guard singleType (stage4 (fun i => if i.val == 0 then packed 3 else packed 4)) == packed 7
"#,
    );
}

#[test]
fn invalid_masks_and_expressions_remain_diagnostics() {
    for (expr, fragment) in [
        ("out = {nope[3]}", "unknown BitBasher input"),
        ("out = {in[0:7]}", "invalid BitBasher slice"),
        ("out = {in[-1]}", "nonnegative"),
        ("out = {in[7:0], 3'b112}", "invalid BitBasher literal"),
        ("out = {in[0], 8'o1}", "unsupported BitBasher literal base"),
        ("out = {in[0], 0{in[1]}}", "invalid BitBasher width"),
        ("out = {in[0],}", "expected BitBasher term"),
        ("out = {in[0]} more={in[1]}", "trailing"),
        ("out={in[1] &amp; in[2]}", "expected '}'"),
        ("out={in[1] < in[2] >}", "expected '}'"),
        ("out = {in[7:0]", "expected '}'"),
        ("<p", "unterminated"),
    ] {
        let t = translate(&block(0, "BitBasher", &[("bitexpr", expr)]));
        assert!(
            t.diagnostics.iter().any(|s| s.contains(fragment)),
            "{expr}: {:?}",
            t.diagnostics
        );
        assert!(!t.lean.contains("def stage0"));
    }
    for (graph, fragment) in [
        (fifo(0, "Standard_FIFO", "0", "1"), "depth"),
        (fifo(0, "Unknown", "1K", "1"), "performance_options"),
        (counter(0, &[("operation", "Up or Down")]), "operation"),
        (counter(0, &[("Ports", "[3, 1]")]), "Ports"),
        (
            block(
                0,
                "BitBasher",
                &[
                    ("bitexpr", "out={a[0],b[0]}"),
                    (
                        "sg_mask_display",
                        "port_label('input',1,'a');port_label('input',1,'b');",
                    ),
                ],
            ),
            "duplicate BitBasher input index",
        ),
        (
            block(
                0,
                "LFSR",
                &[
                    ("n_bits", "32"),
                    ("lfsr_type", "Fibonacci"),
                    ("gate_type", "XOR"),
                    ("polynomial", "'XX'"),
                ],
            ),
            "hexadecimal polynomial",
        ),
    ] {
        let t = translate(&graph);
        assert!(
            t.diagnostics.iter().any(|s| s.contains(fragment)),
            "{:?}",
            t.diagnostics
        );
        assert!(!t.lean.contains("def stage0"));
    }
}

fn numeric(id: u32, kind: &str, bp: &str) -> String {
    block(
        id,
        "Constant",
        &[
            ("const", "0"),
            ("arith_type", kind),
            ("bin_pt", bp),
            ("n_bits", "8"),
        ],
    )
}

#[test]
fn full_subtraction_signs_only_the_result() {
    for (mode, left, bp, expected) in [
        ("Subtraction", "Unsigned", "0", "(signedTy 9 (0))"),
        ("Addition", "Unsigned", "0", "(packed 9)"),
        ("Subtraction", "Unsigned", "4", "(signedTy 13 (4))"),
        ("Subtraction", "Signed", "0", "(signedTy 10 (0))"),
    ] {
        let graph = [
            numeric(0, left, bp),
            numeric(1, "Unsigned", "0"),
            block(
                2,
                "AddSub",
                &[("precision", "Full"), ("mode", mode), ("latency", "0")],
            ),
            block(3, "Delay", &[("latency", "1"), ("reg_retiming", "off")]),
            wire(0, 2, 1),
            wire(1, 2, 2),
            wire(2, 3, 1),
        ]
        .concat()
        .replace("xbsIndex_r4/", "hdlBasic/");
        let t = translate(&graph);
        assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
        let sub = mode == "Subtraction";
        assert!(t.lean.contains(&format!("Prim.addFullEval {sub} ")));
        assert!(
            t.lean
                .contains(&format!("Diagram.drive (stage3 {expected})"))
        );
        check(&t.lean, "");
    }
}

#[test]
fn scale_checks_numeric_input_and_inclusive_binary_point_range() {
    for (kind, factor, error) in [
        ("Boolean", "0", Some("numeric input")),
        ("Unsigned", "-5", Some("binary point 9")),
        ("Signed", "5", Some("binary point -1")),
        ("Signed", "-2147483648", Some("binary point 2147483652")),
        ("Unsigned", "-4", None),
        ("Signed", "4", None),
    ] {
        let graph = [
            numeric(0, kind, "4"),
            block(1, "Scale", &[("scale_factor", factor)]),
            block(2, "Delay", &[("latency", "1"), ("reg_retiming", "off")]),
            wire(0, 1, 1),
            wire(1, 2, 1),
        ]
        .concat();
        let t = translate(&graph);
        if let Some(fragment) = error {
            assert!(
                t.diagnostics.iter().any(|d| d.contains(fragment)),
                "{:?}",
                t.diagnostics
            );
            assert!(!t.lean.contains("def stage1 "));
            assert!(!t.lean.contains("def chain"));
        } else {
            assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
            assert!(t.lean.contains("def stage1 "));
        }
        check(&t.lean, "");
    }
}

#[test]
fn relational_rejects_either_boolean_data_pin_but_accepts_boolean_enable() {
    for (left, right) in [
        ("Boolean", "Unsigned"),
        ("Signed", "Boolean"),
        ("Signed", "Unsigned"),
    ] {
        let t = translate(
            &[
                numeric(0, left, "0"),
                numeric(1, right, "0"),
                numeric(2, "Boolean", "0"),
                block(
                    3,
                    "Relational",
                    &[("mode", "a=b"), ("latency", "1"), ("en", "on")],
                ),
                wire(0, 3, 1),
                wire(1, 3, 2),
                wire(2, 3, 3),
            ]
            .concat(),
        );
        if left == "Boolean" || right == "Boolean" {
            assert!(
                t.diagnostics
                    .iter()
                    .any(|d| d.contains("Relational requires numeric inputs"))
            );
            assert!(!t.lean.contains("def stage3 "));
            assert!(!t.lean.contains("def gather "));
        } else {
            assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
            assert!(t.lean.contains("def stage3 "));
        }
    }
}

#[test]
fn direct_even_rounding_is_only_supported_on_convert() {
    for op in ["AddSub", "Mult", "Convert"] {
        let t = translate(&block(
            0,
            op,
            &[
                ("mode", "Subtraction"),
                ("precision", "User Defined"),
                ("arith_type", "Signed"),
                ("n_bits", "6"),
                ("bin_pt", "2"),
                ("quantization", "Round  (unbiased: Even Values)"),
                ("overflow", "Wrap"),
                ("latency", "2"),
                ("use_behavioral_HDL", "off"),
                ("use_embedded", "on"),
            ],
        ));
        if op == "Convert" {
            assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
            assert!(t.lean.contains(".roundEven"));
        } else {
            assert!(t.diagnostics.iter().any(|d| d.contains("even rounding")));
            assert!(!t.lean.contains("def stage0 "));
        }
    }
}

#[test]
fn zero_latency_delay_cannot_have_an_enable() {
    let delay = |en| {
        translate(&block(
            0,
            "Delay",
            &[("latency", "0"), ("reg_retiming", "off"), ("en", en)],
        ))
    };
    assert!(
        delay("on")
            .diagnostics
            .iter()
            .any(|d| d.contains("positive latency"))
    );
    assert!(delay("off").diagnostics.is_empty());
}
