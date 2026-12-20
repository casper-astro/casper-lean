use casper_slx::{Translation, catalog, emit_pipeline, slx::Model, stages};
use std::io::{Cursor, Write};
use zip::{ZipWriter, write::SimpleFileOptions};

// All entries in this module are streaming. Latencies below are for the
// stored library masks, including the fixed-point default of adder_tree.
const FAMILIES: [(&str, Option<u64>); 23] = [
    ("bus_create", Some(0)),
    ("bus_expand", Some(0)),
    ("munge", Some(0)),
    ("parallel_to_serial_converter", None),
    ("shifter_unit", None),
    ("frame_len_checker", None),
    ("gbe_mux", None),
    ("pkt_buf", None),
    ("spead_pack", None),
    ("spead_unpack", Some(3)),
    ("bitfield_snapshot", None),
    ("snapshot", None),
    ("correlation_control_block", Some(10)),
    ("gaussian_random_number_generator", None),
    ("pure_tone_gen", None),
    ("tt800_uprng", Some(26)),
    ("u2n", Some(10)),
    ("white_gaussian_noise", Some(36)),
    ("adder_tree", None),
    ("armed_trigger", None),
    ("bit_reverse", Some(0)),
    ("c_to_ri", Some(0)),
    ("caddsub_dsp48e", Some(2)),
];

fn archive<'a>(blocks: impl IntoIterator<Item = (&'a str, &'a [(&'a str, &'a str)])>) -> Model {
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    zip.start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    zip.write_all(b"<Model><System>").unwrap();
    for (i, (family, params)) in blocks.into_iter().enumerate() {
        let library = catalog::lookup(family).unwrap().library;
        write!(
            zip,
            r#"<Block BlockType="Reference" Name="uut{i}" SID="{i}">
            <P Name="SourceBlock">{library}/{family}</P><InstanceData>"#
        )
        .unwrap();
        for (key, value) in params {
            write!(zip, r#"<P Name="{key}">{value}</P>"#).unwrap();
        }
        zip.write_all(b"</InstanceData></Block>").unwrap();
    }
    zip.write_all(b"</System></Model>").unwrap();
    Model::read(zip.finish().unwrap(), "flow_comms_scopes_sources").unwrap()
}

fn model(family: &str, params: &[(&str, &str)]) -> Model {
    archive([(family, params)])
}

fn translate(family: &str, params: &[(&str, &str)]) -> Translation {
    let m = model(family, params);
    let s = m.select(None).unwrap();
    assert_eq!(s.system.blocks[0].family, Some(family));
    emit_pipeline::translate(&s)
}

fn resolved(family: &str, params: &[(&str, &str)]) -> String {
    let t = translate(family, params);
    assert!(t.diagnostics.is_empty(), "{family}: {:?}", t.diagnostics);
    assert!(t.lean.contains("def unresolved : List String := []"));
    if family == "snapshot" {
        assert!(
            t.lean
                .contains("-- public mask forces provide_outputs off, gateways remain inputs")
        );
    }
    assert!(!t.lean.contains("sorry"));
    for decl in ["def stage0", "theorem spec0", "theorem shape0"] {
        assert!(t.lean.contains(decl), "{family} missing {decl}");
    }
    t.lean
}

#[test]
fn all_23_library_defaults_emit_native_streams() {
    for (family, latency) in FAMILIES {
        let lean = resolved(family, &[]);
        let entry = catalog::lookup(family).unwrap();
        assert!(lean.contains(&format!("import {}\n", entry.lean_module)));
        let ns = if family == "adder_tree" {
            "FixedTree0"
        } else {
            entry.simulink_ns
        };
        for member in ["block", "spec"] {
            assert!(lean.contains(&format!("{ns}.{member}")), "{family}");
        }
        let sync = lean.lines().find(|l| l.starts_with("theorem sync0"));
        assert_eq!(sync.is_some(), latency.is_some(), "{family}");
        if let Some(l) = latency {
            assert!(
                sync.unwrap().contains(&format!(") {l} := {ns}.sync ")),
                "{family}"
            );
        }
    }
}

#[test]
fn snapshot_resolves_with_gateways_and_no_public_data_sideband() {
    let m = model(
        "snapshot",
        &[("provide_outputs", "on"), ("data_width", "128")],
    );
    let s = m.select(None).unwrap();
    let stage = stages::resolve(0, &s.system.blocks[0], &s.scope)
        .unwrap()
        .render(0);
    assert!(stage.contains("SnapshotFamily.initializePublicMask"));
    assert!(stage.contains("dataWidth := 128"));
    assert!(stage.contains("(g : Nat → Casper.Blocks.SnapshotFamily.Simulink.Gateways)"));
    assert!(!stage.contains("SyncContract"));
}

#[test]
fn real_bus_and_bitfield_mask_conventions() {
    let bus = resolved(
        "bus_expand",
        &[
            ("mode", "divisions of arbitrary size"),
            ("outputNum", "1"),
            ("outputWidth", "[28 1 2 1]"),
            ("outputBinaryPt", "0"),
            ("outputArithmeticType", "[0 2 0 2]"),
        ],
    );
    assert_eq!(bus.matches("⟨1, 0, .boolean⟩").count(), 2);
    assert!(bus.contains("⟨28, 0, .unsigned⟩"));
    let snap = resolved(
        "bitfield_snapshot",
        &[
            ("io_names", "[m00, m01]"),
            ("io_widths", "64, 64"),
            ("io_bps", "0"),
            ("io_types", "1"),
            ("snap_data_width", "128"),
            ("snap_value", "off"),
        ],
    );
    assert!(snap.contains(r#"⟨["m00", "m01"], [64, 64], [0], [1]⟩"#));
    let munge = resolved(
        "munge",
        &[
            ("divisions", "4"),
            ("div_size", "[32 0 16 16]"),
            ("order", "[3 0 1 2]"),
        ],
    );
    assert!(munge.contains("⟨4, [32, 0, 16, 16], [3, 0, 1, 2]"));
    assert!(munge.contains("Casper.Munge.full params0"));
}

#[test]
fn literal_forms_and_computed_arguments() {
    let pack = resolved(
        "spead_pack",
        &[
            ("header_ids", "0x1600, 0x1234"),
            ("header_ind_ids", "0x1800"),
        ],
    );
    assert!(pack.contains("[5632, 4660], [6144]"));
    assert!(pack.contains("Casper.SpeadPack.redraw params0"));
    let unpack = resolved(
        "spead_unpack",
        &[
            ("header_ids", "[]"),
            ("header_ind_ids", "17, 22"),
            ("combine_errors", "off"),
        ],
    );
    assert!(unpack.contains("[], [17, 22], false"));
    let frame = resolved("frame_len_checker", &[("frame_len", "640 + 3 + 1")]);
    assert!(frame.contains("Simulink.block 11 643"));
    let serial = resolved(
        "parallel_to_serial_converter",
        &[
            ("pin_width", "64"),
            ("sout_width", "8"),
            ("chunk_order", "LSB-first"),
        ],
    );
    assert!(serial.contains("Simulink.block .lsb 8 8"));
    let seed = resolved("tt800_uprng", &[("seed", "hex2dec('FFFFFFFF')")]);
    assert!(seed.contains("BitVec.ofNat 32 4294967295"));
    let tone = resolved("pure_tone_gen", &[("tone_channel", "-5.25")]);
    assert!(tone.contains("noncomputable def stage0"));
    assert!(tone.contains("(.div (.integer (-21)) (.integer 4))"));
    let dsp = resolved(
        "caddsub_dsp48e",
        &[
            ("mode", "Subtraction"),
            ("full_precision", "off"),
            ("cast_latency", "3"),
            ("overflow", "Flag as error"),
        ],
    );
    assert!(dsp.contains(".flagError, 3"));
    assert!(dsp.contains("SyncContract (stage0) 5"));
}

#[test]
fn adder_modes_keep_distinct_contracts_and_enable_timing() {
    let enabled = resolved("adder_tree", &[("dvalid_en", "on")]);
    assert!(enabled.contains("enabled_all_count_run_contract"));
    assert!(!enabled.contains("SyncContract"));
    let float = resolved(
        "adder_tree",
        &[
            ("floating_point", "on"),
            ("n_inputs", "5"),
            ("csp_latency", "3"),
        ],
    );
    assert!(float.contains("Simulink.block cfg0 32"));
    assert!(float.contains("SyncContract (stage0) 9"));
    let gated = resolved(
        "adder_tree",
        &[
            ("floating_point", "on"),
            ("float_type", "custom"),
            ("exp_width", "5"),
            ("frac_width", "11"),
            ("dvalid_en", "on"),
        ],
    );
    assert!(gated.contains("Simulink.block cfg0 16"));
    assert!(!gated.contains("SyncContract"));
    let single = resolved("adder_tree", &[("floating_point", "on"), ("n_inputs", "1")]);
    assert!(single.contains("floating_singleton_passthrough"));
    assert!(!single.contains("SyncContract"));
}

#[test]
fn missing_workspace_values_do_not_fall_back_to_mask_defaults() {
    for (family, key) in [
        ("bus_create", "inputNum"),
        ("bus_expand", "outputWidth"),
        ("munge", "order"),
        ("parallel_to_serial_converter", "sout_width"),
        ("shifter_unit", "pin_offset"),
        ("frame_len_checker", "frame_len"),
        ("pkt_buf", "depth_hdr_bits"),
        ("spead_pack", "header_ids"),
        ("spead_unpack", "combine_errors"),
        ("bitfield_snapshot", "io_types"),
        ("snapshot", "data_width"),
        ("pure_tone_gen", "tone_channel"),
        ("tt800_uprng", "seed"),
        ("u2n", "log_lut_bitwidth"),
        ("white_gaussian_noise", "u2n_log_lut_binpoint"),
        ("adder_tree", "n_inputs"),
        ("bit_reverse", "n_bits"),
        ("c_to_ri", "bin_pt"),
        ("caddsub_dsp48e", "cast_latency"),
    ] {
        let t = translate(family, &[(key, "missing_workspace_value")]);
        assert!(
            t.diagnostics
                .iter()
                .any(|e| e.contains("UnresolvedVar(missing_workspace_value)")),
            "{family}: {:?}",
            t.diagnostics
        );
        assert!(!t.lean.contains("def stage0"), "{family}");
    }
}

#[test]
fn rejected_masks_do_not_emit_unprovable_stages() {
    for (family, key, value) in [
        ("bus_create", "inputNum", "0"),
        ("bus_expand", "outputArithmeticType", "2"),
        ("munge", "divisions", "1025"),
        ("parallel_to_serial_converter", "sout_width", "3"),
        ("pkt_buf", "depth_data_bits", "0"),
        ("spead_pack", "bytes_per_word", "3"),
        ("spead_unpack", "header_ind_ids", "0x800000"),
        ("bitfield_snapshot", "io_names", "[a a]"),
        ("snapshot", "storage", "dram"),
        ("white_gaussian_noise", "seed", "0"),
        ("pure_tone_gen", "num_fft_channels", "0"),
        ("adder_tree", "n_inputs", "0"),
        ("caddsub_dsp48e", "n_bits_a", "24"),
    ] {
        let t = translate(family, &[(key, value)]);
        assert!(!t.diagnostics.is_empty(), "{family}");
        assert!(!t.lean.contains("def stage0"), "{family}");
    }
}

// Follow the integration suite's opt-in Lean check. Mixing defaults and
// variants also exercises declaration names and imports at nonzero indices.
#[test]
fn combined_pipeline_elaborates() {
    let defaults = FAMILIES.iter().map(|&(family, _)| (family, [].as_slice()));
    let variants = [
        ("adder_tree", [("dvalid_en", "on")].as_slice()),
        ("frame_len_checker", &[("frame_len", "1")]),
        ("snapshot", &[("offset", "off"), ("circap", "on")]),
        ("adder_tree", &[("floating_point", "on"), ("n_inputs", "5")]),
        ("adder_tree", &[("floating_point", "on"), ("n_inputs", "1")]),
        ("munge", &[("divisions", "128"), ("order", "[127:-1:0]")]),
        (
            "bus_expand",
            &[
                ("mode", "divisions of arbitrary size"),
                ("outputWidth", "[8 16]"),
            ],
        ),
    ];
    let m = archive(defaults.chain(variants));
    let t = emit_pipeline::translate(&m.select(None).unwrap());
    assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
    assert!(
        t.lean
            .contains("-- public mask forces provide_outputs off, gateways remain inputs")
    );
    assert_eq!(
        t.lean.matches("def stage").count(),
        FAMILIES.len() + variants.len()
    );
    assert!(!t.lean.contains("sorry"));
    if let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") {
        let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
        std::fs::create_dir_all(dir).unwrap();
        let file = dir.join("flow_comms_scopes_sources.lean");
        std::fs::write(&file, t.lean).unwrap();
        let result = std::process::Command::new(checker)
            .arg(&file)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}\n{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
    }
}
