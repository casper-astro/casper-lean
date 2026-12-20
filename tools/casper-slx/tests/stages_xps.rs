use casper_slx::{
    Translation,
    catalog::CATALOG,
    emit_pipeline,
    slx::{BramBus, Model, Params, platform_bus},
};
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
fn mts_requires_the_enabled_master_of_the_same_converter() {
    for master in [224, 228] {
        let enable = format!("Tile{master}_enable");
        let mts = format!("t{master}_enable_mts");
        let only_mts = translate("rfdc", &[(&mts, "on")]);
        assert!(!only_mts.diagnostics.is_empty());
        for tile in master + 1..master + 4 {
            let active = format!("Tile{tile}_enable");
            let sync = format!("t{tile}_enable_mts");
            resolved("rfdc", &[(&active, "off"), (&sync, "on")]);
            let mut edits = vec![
                (active.as_str(), "on"),
                (sync.as_str(), "on"),
                (&enable, "1"),
            ];
            let bad = translate("rfdc", &edits);
            assert!(
                bad.diagnostics
                    .iter()
                    .any(|d| d.contains(&format!("Tile {master}")))
            );
            assert!(!bad.lean.contains("def platform0 "));
            edits.push((&mts, "1"));
            resolved("rfdc", &edits);
        }
    }
}

#[test]
fn ddr4_burst_address_width() {
    for width in ["1", "30-3"] {
        resolved("ddr4", &[("user_addr_width", width)]);
    }
    for width in ["0", "28", "missing_width"] {
        let bad = translate("ddr4", &[("user_addr_width", width)]);
        assert!(!bad.diagnostics.is_empty());
        assert!(!bad.lean.contains("def stage0 "));
    }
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

fn xsg_block(hw_sys: &str) -> String {
    format!(
        r#"<Block BlockType="SubSystem" Name="XSG" SID="xsg"><P Name="Tag">xps:xsg</P><Mask><Type>xsg core config</Type><MaskParameter Name="hw_sys"><Value>{hw_sys}</Value></MaskParameter></Mask></Block>"#
    )
}

#[test]
fn shared_bram_bus_follows_all_jasper_platforms_and_standalone_fallback() {
    let axi_platforms = [
        "ADM_PCIE_9H7:xcvu37p",
        "AU50:xcu50",
        "AU280:xcu280",
        "RED_PITAYA_10:xc7z010",
        "RED_PITAYA_14:xc7z010clg400-1",
        "rfsoc2x2:xczu28dr",
        "RFSoC4x2:xczu48dr-ffvg1517-2-e",
        "VCU118:xcvu9p",
        "ZCU111:xczu28dr",
        "ZCU208:xczu48dr",
        "ZCU216:xczu49dr",
        "ZRF16_29DR:xczu29dr",
        "ZRF16_49DR:xczu49dr",
    ];
    for hw_sys in axi_platforms {
        assert_eq!(platform_bus(hw_sys), Ok(BramBus::Axi), "{hw_sys}");
        let xml = format!(
            "{}{}",
            xsg_block(hw_sys),
            reference(
                "shared_bram",
                &[("reg_prim_output", "on"), ("reg_core_output", "on")]
            )
        );
        let m = model(&xml);
        let t = emit_pipeline::translate(&m.select(None).unwrap());
        assert!(t.diagnostics.is_empty(), "{hw_sys}: {:?}", t.diagnostics);
        assert!(
            t.lean.contains("⟨⟨.axi, .w32, false, 10, 0, true, true,"),
            "{hw_sys}:\n{}",
            t.lean
        );
        assert!(
            t.lean.contains("SyncContract (stage1 initial) 1"),
            "{hw_sys}:\n{}",
            t.lean
        );
    }

    let wishbone_platforms = [
        "SNAP:xc7k160t",
        "SNAP2:xcku115",
        "SNAP2_v1:xcku115",
        "SNAP2_V2:xcku115",
        "VCU128:xcvu37p",
    ];
    for hw_sys in wishbone_platforms {
        assert_eq!(platform_bus(hw_sys), Ok(BramBus::Wishbone), "{hw_sys}");
        for (prim, core, expected_latency) in [
            ("off", "off", 1),
            ("on", "off", 2),
            ("off", "on", 2),
            ("on", "on", 3),
        ] {
            let xml = format!(
                "{}{}",
                xsg_block(hw_sys),
                reference(
                    "shared_bram",
                    &[("reg_prim_output", prim), ("reg_core_output", core)]
                )
            );
            let m = model(&xml);
            let t = emit_pipeline::translate(&m.select(None).unwrap());
            assert!(t.diagnostics.is_empty(), "{hw_sys}: {:?}", t.diagnostics);
            assert!(
                t.lean.contains(&format!(
                    "⟨⟨.wishbone, .w32, false, 10, 0, {}, {},",
                    prim == "on",
                    core == "on"
                )),
                "{hw_sys}:\n{}",
                t.lean
            );
            assert!(
                t.lean
                    .contains(&format!("SyncContract (stage1 initial) {expected_latency}")),
                "{hw_sys}:\n{}",
                t.lean
            );
        }
    }

    // Standalone fallback when no XSG block is present.
    let standalone = resolved(
        "shared_bram",
        &[("reg_prim_output", "on"), ("reg_core_output", "off")],
    );
    assert!(standalone.contains("⟨⟨.standalone, .w32, false, 10, 0, true, false,"));
    assert!(standalone.contains("SyncContract (stage0 initial) 2"));

    // A Simulink <Library> palette containing multiple XSG platform definitions
    // alongside shared_bram (like xps_library.slx) remains .standalone.
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    zip.start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    write!(
        zip,
        "<ModelInformation><Library><System>{}{}{}</System></Library></ModelInformation>",
        xsg_block("SNAP:xc7k160t")
            .replace("Name=\"XSG\" SID=\"xsg\"", "Name=\"SNAP\" SID=\"xsg1\""),
        xsg_block("RFSoC4x2:xczu48dr")
            .replace("Name=\"XSG\" SID=\"xsg\"", "Name=\"RFSoC\" SID=\"xsg2\""),
        reference("shared_bram", &[("reg_prim_output", "on")])
    )
    .unwrap();
    let lib = Model::read(zip.finish().unwrap(), "xps_library").unwrap();
    let lib_t = emit_pipeline::translate(&lib.select(None).unwrap());
    assert!(lib_t.diagnostics.is_empty(), "{:?}", lib_t.diagnostics);
    assert!(
        lib_t
            .lean
            .contains("⟨⟨.standalone, .w32, false, 10, 0, true, false,")
    );

    // Legacy Simulink.Mask Object (R2012b-R2019b) XSG block and workspace --param hw_sys binding.
    let legacy_xsg = r#"<Block BlockType="SubSystem" Name="SNAP2_v2" SID="50">
        <P Name="Tag">xps:xsg</P>
        <Object PropName="MaskObject" ObjectID="9" ClassName="Simulink.Mask">
          <P Name="Type" Class="char">xsg core config</P>
          <Array PropName="Parameters" Type="Simulink.MaskParameter" Dimension="1*1">
            <Object ObjectID="10">
              <P Name="Name" Class="char">hw_sys</P>
              <P Name="Value" Class="char">SNAP2_V2:xcku115</P>
            </Object>
          </Array>
        </Object>
      </Block>"#;
    let legacy_m = model(&format!("{legacy_xsg}{}", reference("shared_bram", &[])));
    let legacy_t = emit_pipeline::translate(&legacy_m.select(None).unwrap());
    assert!(
        legacy_t.diagnostics.is_empty(),
        "{:?}",
        legacy_t.diagnostics
    );
    assert!(legacy_t.lean.contains("⟨⟨.wishbone,"));

    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    std::fs::create_dir_all(dir).unwrap();
    let slx_file = dir.join("param_hw_sys.slx");
    let mut param_zip = ZipWriter::new(Cursor::new(Vec::new()));
    param_zip
        .start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    write!(
        param_zip,
        "<ModelInformation><Model><System>{}{}</System></Model></ModelInformation>",
        xsg_block("target_board"),
        reference("shared_bram", &[("reg_prim_output", "on")])
    )
    .unwrap();
    std::fs::write(&slx_file, param_zip.finish().unwrap().into_inner()).unwrap();
    let mut ws = Params::new();
    ws.insert("target_board".into(), "'RED_PITAYA_14:xc7z010'".into());
    let ws_m = Model::open_with_params(&slx_file, ws).unwrap();
    let ws_t = emit_pipeline::translate(&ws_m.select(None).unwrap());
    assert!(ws_t.diagnostics.is_empty(), "{:?}", ws_t.diagnostics);
    assert!(
        ws_t.lean
            .contains("⟨⟨.axi, .w32, false, 10, 0, true, false,")
    );
    assert!(ws_t.lean.contains("SyncContract (stage1 initial) 1"));
    std::fs::remove_file(slx_file).unwrap();
}

#[test]
fn shared_bram_rejects_multiple_or_unknown_xsg_platforms_without_proof_obligations() {
    let dup = model(&format!(
        "{}{}{}",
        xsg_block("SNAP:xc7k160t")
            .replace("Name=\"XSG\" SID=\"xsg\"", "Name=\"SNAP\" SID=\"xsg1\""),
        xsg_block("RFSoC4x2:xczu48dr")
            .replace("Name=\"XSG\" SID=\"xsg\"", "Name=\"RFSoC\" SID=\"xsg2\""),
        reference("shared_bram", &[])
    ));
    let dup_t = emit_pipeline::translate(&dup.select(None).unwrap());
    assert!(
        dup_t
            .diagnostics
            .iter()
            .any(|d| d.contains("multiple XSG platforms")),
        "{:?}",
        dup_t.diagnostics
    );
    assert!(!dup_t.lean.contains("def stage"));

    for bad_hw in [
        "ROACH2:sx475t",
        "SKARAB:xc7vx690t",
        "UZ7EV:xczu7ev",
        "missingBoard",
    ] {
        assert!(platform_bus(bad_hw).is_err(), "{bad_hw}");
        let bad_m = model(&format!(
            "{}{}",
            xsg_block(bad_hw),
            reference("shared_bram", &[])
        ));
        let bad_t = emit_pipeline::translate(&bad_m.select(None).unwrap());
        assert!(
            bad_t
                .diagnostics
                .iter()
                .any(|d| d.contains("could not resolve Shared BRAM platform")),
            "{bad_hw}: {:?}",
            bad_t.diagnostics
        );
        assert!(!bad_t.lean.contains("def stage"), "{bad_hw}");
    }

    // Models without shared_bram (e.g. test.slx with SKARAB) are unaffected.
    let no_bram = model(&format!(
        "{}{}",
        xsg_block("SKARAB:xc7vx690t"),
        reference("gpio", &[])
    ));
    let no_bram_t = emit_pipeline::translate(&no_bram.select(None).unwrap());
    assert!(
        no_bram_t.diagnostics.is_empty(),
        "{:?}",
        no_bram_t.diagnostics
    );
    assert!(no_bram_t.lean.contains("def stage1 "));
}
