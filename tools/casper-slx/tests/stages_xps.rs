use casper_slx::{Translation, catalog::CATALOG, emit_pipeline, slx::Model};
use std::{
    io::{Cursor, Write},
    path::Path,
    process::Command,
};
use zip::{ZipWriter, write::SimpleFileOptions};

fn model(blocks: &str) -> Model {
    let mut archive = ZipWriter::new(Cursor::new(Vec::new()));
    archive
        .start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    write!(
        archive,
        "<ModelInformation><Model><System>{blocks}</System></Model></ModelInformation>"
    )
    .unwrap();
    Model::read(archive.finish().unwrap(), "xps").unwrap()
}

fn reference(family: &str, edits: &[(&str, &str)]) -> String {
    let params: String = edits
        .iter()
        .map(|(key, value)| format!(r#"<P Name="{key}">{value}</P>"#))
        .collect();
    format!(
        r#"<Block BlockType="Reference" Name="instance_{family}" SID="{family}">
<P Name="SourceBlock">xps_library/{family}</P><InstanceData>{params}</InstanceData></Block>"#
    )
}

fn translate(family: &str, edits: &[(&str, &str)]) -> Translation {
    let model = model(&reference(family, edits));
    assert_eq!(model.root.blocks[0].family, Some(family));
    emit_pipeline::translate(&model.select(None).unwrap())
}

fn resolved(family: &str, edits: &[(&str, &str)]) -> String {
    let result = translate(family, edits);
    assert!(
        result.diagnostics.is_empty(),
        "{family}: {:?}",
        result.diagnostics
    );
    assert!(result.lean.contains("def unresolved : List String := []"));
    assert!(!result.lean.contains("sorry"), "{family}");
    result.lean
}

#[test]
fn every_xps_mask_has_a_native_default_stage_or_platform() {
    let entries: Vec<_> = CATALOG
        .iter()
        .filter(|e| e.library == "xps_library")
        .collect();
    assert_eq!(entries.len(), 29);
    for e in &entries {
        let family = e.family;
        let ns = e.simulink_ns;
        let lean = resolved(family, &[]);
        assert!(
            lean.contains(&format!("import {}\n", e.lean_module)),
            "{family}"
        );
        if e.kind == "platform" {
            assert!(
                lean.contains(&format!("def platform0 : PlatformBlock := {ns}.platform")),
                "{family}"
            );
            assert!(
                lean.contains(&format!("theorem contract0 : statementOf (@{ns}.contract)")),
                "{family}"
            );
            assert!(!lean.contains("def stage0"), "{family}");
        } else {
            assert_eq!(e.kind, "stream");
            for decl in ["def stage0 ", "theorem spec0 ", "theorem shape0 "] {
                assert!(lean.contains(decl), "{family} missing {decl}");
            }
            assert!(lean.contains(&format!("{ns}.block ")), "{family}");
            assert!(lean.contains(&format!("{ns}.spec ")), "{family}");
        }
        let sync = matches!(
            family,
            "forty_gbe"
                | "gpio"
                | "gpio_bidir"
                | "of_detect_bus"
                | "onehundred_gbe"
                | "raw_axi_register"
                | "red_pitaya_dac"
                | "shared_bram"
                | "snap_adc"
                | "software_register"
                | "ten_gbe"
                | "xps_adc_conv"
                | "xps_adc_of1"
        );
        assert_eq!(lean.contains("theorem sync0 "), sync, "{family}");
        assert_eq!(lean.contains(&format!("{ns}.sync ")), sync, "{family}");
    }

    // Match the integration suite's optional Lean check. A combined model
    // also catches accidental references to another stage's declarations.
    let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") else {
        return;
    };
    let blocks: String = entries.iter().map(|e| reference(e.family, &[])).collect();
    let model = model(&blocks);
    let result = emit_pipeline::translate(&model.select(None).unwrap());
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    assert!(!result.lean.contains("sorry"));
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    std::fs::create_dir_all(dir).unwrap();
    let path = dir.join("xps.lean");
    std::fs::write(&path, result.lean).unwrap();
    let status = Command::new(checker).arg(path).status().unwrap();
    assert!(status.success());
}

#[test]
fn adc_masks_resolve_layout_width_and_sync_preconditions() {
    let adc = resolved("adc_sim", &[("nStreams", "2"), ("bit_width", "6+4")]);
    assert!(adc.contains(".block 10 1 w bp (.allElements lanes) fill"));
    let bus = resolved("of_detect_bus", &[("nStreams", "2^4")]);
    assert!(bus.contains(".block 8 w bp 8 (.elementwise lanes)"));
    let single = resolved("generic_adc", &[("out", "1")]);
    assert!(single.contains("SyncContract (stage0 first second w bp) 2"));
    let silent = resolved("generic_adc", &[("out", "1"), ("sync_support", "off")]);
    assert!(!silent.contains("theorem sync0"));
    let snap = resolved(
        "snap_adc",
        &[("adc_resolution", "12"), ("sample_rate", "245.76")],
    );
    assert!(snap.contains(".finite 12, (6144/25), 12"));
    assert!(snap.contains("scheduled0 policies w bp (fun _ t => t)"));
    let of1 = resolved("xps_adc_of1", &[("bit_num", "-2")]);
    assert!(of1.contains("⟨8, -2⟩"));
}

#[test]
fn ethernet_widths_and_latency_are_preserved() {
    let one = resolved(
        "one_gbe",
        &[("local_ip", "hex2dec('ffffffff')"), ("local_mac", "2^48-1")],
    );
    assert!(one.contains("localIp := 4294967295"));
    assert!(one.contains("localMac := 281474976710655"));
    let ten = resolved(
        "ten_gbe",
        &[
            ("txsnaplen", "0 - no snap"),
            ("rxsnaplen", "2048"),
            ("txctr", "on"),
        ],
    );
    assert!(ten.contains("txsnaplen := .off, rxsnaplen := .depth2048"));
    assert!(ten.contains("configuration_partition cfg0"));
    let forty = resolved(
        "forty_gbe",
        &[("input_pipeline_delay", "3"), ("debug_dis_all", "on")],
    );
    assert!(forty.contains("debugDisableAll := true"));
    assert!(forty.contains("SyncContract (stage0 g) 3"));
    let hundred = resolved(
        "onehundred_gbe",
        &[
            ("input_pipeline_delay", "4"),
            ("rxerrctr", "on"),
            ("txsnaplen", "256"),
        ],
    );
    assert!(hundred.contains(".rxerrctr => true"));
    assert!(hundred.contains(".samples256"));
    assert!(hundred.contains("SyncContract (stage0 initial g) 4"));
}

#[test]
fn rfdc_popups_are_literal_but_numeric_edits_still_require_bindings() {
    let edits = [
        ("DT_adc0_coarse_freq", "Fs/2"),
        ("QT_adc1_coarse_freq", "-Fs/2"),
        ("t224_DT_adc0_coarse_freq", "Fs/4"),
        ("t228_QT_dac1_coarse_freq", "-Fs/4"),
        ("t228_DT_dac0_datapath_mode", "DUC 0 to Fs/2"),
        ("t229_QT_dac1_datapath_mode", "DUC Fs/4 to Fs/2"),
        ("t230_QT_dac2_datapath_mode", "No DUC 0 to Fs/2"),
    ];
    let lean = resolved("rfdc", &edits);
    assert!(lean.contains("def platform0 : PlatformBlock"));
    assert!(lean.contains(r#"("DT_adc0_coarse_freq", "Fs/2")"#));
    let invalid = model(&reference("rfdc", &[("t224_sample_rate", "Fs/2")]));
    assert!(
        invalid.root.blocks[0]
            .expressions
            .iter()
            .any(|d| d.contains("UnresolvedVar(Fs)"))
    );
    let result = emit_pipeline::translate(&invalid.select(None).unwrap());
    assert!(!result.lean.contains("def platform0 "));
}

#[test]
fn register_init_preserves_the_expression_and_inspects_its_hex_value() {
    for (expr, value) in [("dec2hex(0)", "'0'"), ("dec2hex(171, 4)", "'00AB'")] {
        let lean = resolved("software_register", &[("init_val", expr)]);
        assert!(lean.contains(&format!(r#"("init_val", "{value}")"#)));
        assert!(lean.contains(&format!(r#""1", "{expr}"⟩"#)));
    }
    let invalid = translate("software_register", &[("init_val", "dec2hex(-1)")]);
    assert!(!invalid.diagnostics.is_empty());
    assert!(!invalid.lean.contains("def stage0 "));
}

#[test]
fn register_fields_broadcast_and_keep_direction() {
    let edits = [
        ("names", "[power, valid]"),
        ("bitwidths", "[16 1]"),
        ("arith_types", "[1 2]"),
        ("bin_pts", "0"),
        ("io_dir", "From Processor"),
        ("io_delay", "2"),
        ("sim_port", "off"),
    ];
    let sw = resolved("software_register", &edits);
    let raw = resolved("raw_axi_register", &edits);
    for lean in [&sw, &raw] {
        assert!(lean.contains(r#"⟨"power", 16, 0, .signed⟩"#));
        assert!(lean.contains(r#"⟨"valid", 1, 0, .boolean⟩"#));
        assert!(!lean.contains("def routed0"));
    }
    assert!(!sw.contains("theorem sync0"));
    assert!(raw.contains(".spec fields0 cfg0).2"));
    assert!(raw.contains("SyncContract (stage0) 2"));
    let mixed = resolved(
        "software_register",
        &[("names", "a b"), ("bitwidths", "8, 12"), ("bin_pts", "1 2")],
    );
    assert!(mixed.contains(r#"⟨"b", 12, 2, .unsigned⟩"#));
    let legacy = resolved(
        "software_register",
        &[("AttributesFormatString", "1input:uf32.0 = 32 bits")],
    );
    assert!(legacy.contains(".fromProcessor, 0, true"));
}

#[test]
fn memory_and_io_masks_use_the_selected_formats() {
    let bram = resolved(
        "shared_bram",
        &[
            ("data_width", "128"),
            ("reg_prim_output", "on"),
            ("reg_core_output", "on"),
            ("init_vals", "[0:2^4-1]"),
            ("optimization", "Low_Power"),
        ],
    );
    assert!(bram.contains("Casper.SharedBram.Word .w128"));
    assert!(bram.contains("SyncContract (stage0 initial) 3"));
    let gpio = resolved(
        "gpio",
        &[
            ("arith_type", "Signed  (2's comp)"),
            ("bitwidth", "10"),
            ("bin_pt", "-1"),
            ("io_dir", "in"),
        ],
    );
    assert!(gpio.contains("⟨.signed, 10, -1⟩"));
    assert!(gpio.contains("SyncContract (stage0 rounding overflow w bp) 0"));
    let xaui = resolved(
        "xaui",
        &[("port", "ROACH:3"), ("demux", "2"), ("swing", "500")],
    );
    assert!(xaui.contains("⟨.two, 3, true, false, 3, 1⟩"));
}

#[test]
fn missing_workspace_bindings_never_fall_back_to_defaults() {
    for (family, key) in [
        ("adc_sim", "nStreams"),
        ("ddr4", "sample_period"),
        ("exception_constraint", "num_clock_cycles"),
        ("forty_gbe", "fab_udp"),
        ("generic_adc", "bits"),
        ("gpio", "bit_index"),
        ("gpio_bidir", "bitwidth"),
        ("i2c_interface", "scl_gpio_index"),
        ("of_detect_bus", "bit_width"),
        ("one_gbe", "local_mac"),
        ("onehundred_gbe", "input_pipeline_delay"),
        ("raw_axi_register", "arith_types"),
        ("red_pitaya_adc", "bits"),
        ("red_pitaya_dac", "bits"),
        ("rfdc", "t224_sample_rate"),
        ("shared_bram", "init_vals"),
        ("snap_adc", "sample_rate"),
        ("software_register", "bitwidths"),
        ("ten_gbe", "txerrctr_len"),
        ("vla_dts", "mux_factor_bits"),
        ("xaui", "demux"),
        ("xil_device", "baseaddr"),
        ("xps_adc_conv", "bit_width"),
        ("xps_adc_of1", "bit_num"),
        ("xps_red_pitaya", "clk_rate"),
        ("xps_rfsoc", "pl_clk_rate"),
        ("xps_snap", "sample_period"),
    ] {
        let result = translate(family, &[(key, "missingBinding")]);
        assert!(
            result
                .diagnostics
                .iter()
                .any(|s| s.contains("UnresolvedVar(missingBinding)")),
            "{family}: {:?}",
            result.diagnostics
        );
        assert!(
            !result.lean.contains("def stage0 ") && !result.lean.contains("def platform0 "),
            "{family}"
        );
    }
}

#[test]
fn unsupported_masks_do_not_create_proof_obligations() {
    for (family, edits) in [
        ("adc_sim", vec![("nStreams", "3")]),
        ("generic_adc", vec![("interleaved", "on"), ("out", "3")]),
        ("ten_gbe", vec![("rxerrctr", "on"), ("rxerrctr_len", "0")]),
        ("forty_gbe", vec![("txsnaplen", "257")]),
        ("shared_bram", vec![("data_width", "24")]),
        ("vla_dts", vec![("mux_factor_bits", "10")]),
        (
            "raw_axi_register",
            vec![("names", "a b"), ("bitwidths", "17")],
        ),
        (
            "software_register",
            vec![("names", "a b"), ("bitwidths", "[1 2 3]")],
        ),
    ] {
        let result = translate(family, &edits);
        assert!(!result.diagnostics.is_empty(), "{family}");
        assert!(!result.lean.contains("def stage0 "), "{family}");
    }
}
