use casper_slx::{Translation, catalog, emit_pipeline, slx::Model};
use std::{
    io::{Cursor, Write},
    process::Command,
};
use zip::{ZipWriter, write::SimpleFileOptions};

// Name, one evaluated field, and the default mask's fixed sync delay (if any).
const CASES: [(&str, &str, Option<u64>); 22] = [
    ("addr_bram_vacc", "vec_len", Some(17)),
    ("dsp48e_bram_vacc", "n_bits_out", Some(8)),
    ("simple_bram_vacc", "bin_pt", Some(8)),
    ("vacc_async", "vec_len", None),
    ("vacc_tvg", "len", None),
    ("bus_accumulator", "n_bits_in", None),
    ("bus_adder_tree", "n_busses", Some(3)),
    ("bus_addsub", "opmode", Some(1)),
    ("bus_constant", "values", None),
    ("bus_convert", "type_out", Some(2)),
    ("bus_delay", "enable", None),
    ("bus_dual_port_ram", "b_to_a_ratio_bits", None),
    ("bus_logical", "bin_pt_a", None),
    ("bus_maddsub", "replication_ab", None),
    ("bus_mult", "mult_latency", Some(3)),
    ("bus_mux", "n_inputs", Some(0)),
    ("bus_negate", "overflow", Some(2)),
    ("bus_register", "n_bits", None),
    ("bus_relational", "type_b", Some(1)),
    ("bus_replicate", "replication", Some(4)),
    ("bus_scale", "scale_factor", Some(0)),
    ("bus_single_port_ram", "init_vector", Some(1)),
];

fn translate(blocks: &[(&str, &str)]) -> Translation {
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    zip.start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    write!(zip, "<Model><System>").unwrap();
    for (i, &(name, mask)) in blocks.iter().enumerate() {
        let entry = catalog::lookup(name).unwrap();
        write!(
            zip,
            r#"<Block BlockType="Reference" Name="b{i}" SID="{i}"><P Name="SourceBlock">{}/{name}</P><InstanceData>"#,
            entry.library
        ).unwrap();
        for field in mask.split('|').filter(|s| !s.is_empty()) {
            let (key, value) = field.split_once('=').unwrap();
            write!(
                zip,
                r#"<P Name="{key}">{}</P>"#,
                quick_xml::escape::escape(value)
            )
            .unwrap();
        }
        write!(zip, "</InstanceData></Block>").unwrap();
    }
    write!(zip, "</System></Model>").unwrap();
    let model = Model::read(zip.finish().unwrap(), "accum_bus").unwrap();
    emit_pipeline::translate(&model.select(None).unwrap())
}

fn resolved(blocks: &[(&str, &str)]) -> String {
    let t = translate(blocks);
    assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
    assert!(t.lean.contains("def unresolved : List String := []"));
    assert!(!t.lean.contains("sorry"));
    for (i, &(family, _)) in blocks.iter().enumerate() {
        let e = catalog::lookup(family).unwrap();
        assert!(
            t.lean.contains(&format!("import {}\n", e.lean_module)),
            "{family}"
        );
        for (decl, term) in [
            ("def stage", format!("{}.block ", e.simulink_ns)),
            ("theorem spec", format!("{}.spec ", e.simulink_ns)),
            ("theorem shape", format!("(stage{i}")),
        ] {
            assert!(
                t.lean
                    .lines()
                    .any(|s| s.starts_with(&format!("{decl}{i} ")) && s.contains(&term)),
                "{family} {decl}{i}"
            );
        }
    }
    t.lean
}

fn check_sync(lean: &str, i: usize, expected: Option<u64>) {
    let line = lean
        .lines()
        .find(|s| s.starts_with(&format!("theorem sync{i} ")));
    match expected {
        None => assert!(line.is_none(), "{line:?}"),
        Some(d) => {
            let line = line.unwrap_or_else(|| panic!("missing sync{i}"));
            assert!(
                line.contains(&format!(") {d} := ")) && line.contains(".Simulink.sync "),
                "{line}"
            );
        }
    }
}

// Same opt-in checker as the main integration suite. All tests also run
// without a Lean installation or a checkout of the MATLAB library.
fn lean_check(name: &str, code: &str) {
    if let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") {
        let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
        std::fs::create_dir_all(dir).unwrap();
        let path = dir.join(format!("AccumBus{name}.lean"));
        std::fs::write(&path, code).unwrap();
        let r = Command::new(checker).arg(path).output().unwrap();
        assert!(
            r.status.success(),
            "{}\n{}",
            String::from_utf8_lossy(&r.stdout),
            String::from_utf8_lossy(&r.stderr)
        );
    }
}

#[test]
fn all_accumulator_and_bus_families_have_native_stages() {
    let families: Vec<_> = catalog::CATALOG
        .iter()
        .filter(|e| {
            matches!(
                e.library,
                "casper_library_accumulators" | "casper_library_bus"
            )
        })
        .map(|e| e.family)
        .collect();
    assert_eq!(families, CASES.map(|(name, _, _)| name));
    let lean = resolved(&CASES.map(|(name, _, _)| (name, "")));
    for (i, (_, _, delay)) in CASES.into_iter().enumerate() {
        check_sync(&lean, i, delay);
    }
    lean_check("Defaults", &lean);
}

#[test]
fn missing_workspace_bindings_never_select_defaults() {
    for (family, field, _) in CASES {
        let t = translate(&[(family, &format!("{field}=undefined_mask_value"))]);
        assert!(
            t.diagnostics
                .iter()
                .any(|s| s.contains("UnresolvedVar(undefined_mask_value)")),
            "{family}: {:?}",
            t.diagnostics
        );
        assert!(!t.lean.contains("def stage0 "), "{family}");
    }
}

#[test]
fn sync_requires_the_actual_control_and_alignment_conditions() {
    let cases = [
        ("bus_accumulator", "reset=off|enable=off|cmplx=on", Some(1)),
        ("bus_addsub", "async=on", None),
        (
            "bus_addsub",
            "pipeline_en=on|pipeline_latency=3|csp_latency=2",
            Some(8),
        ),
        ("bus_delay", "enable=off|csp_latency=2^3", Some(8)),
        (
            "bus_dual_port_ram",
            "async_b=off|fan_latency=2|bram_latency=3",
            Some(5),
        ),
        ("bus_dual_port_ram", "async_b=off|addrb_register=off", None),
        (
            "bus_logical",
            "en=off|logical_function=XOR|cmplx=off",
            Some(1),
        ),
        (
            "bus_maddsub",
            "async_add=off|align_c=on|replication_ab=off|replication_c=on",
            Some(4),
        ),
        ("bus_maddsub", "async_add=off|align_c=off", None),
        (
            "bus_mult",
            "cmplx_a=on|cmplx_b=on|fan_latency=2|pipeline_cmult_en=on|multiplier_implementation=embedded multiplier core",
            Some(9),
        ),
        ("bus_register", "reset=off|enable=off|misc=off", Some(1)),
        ("bus_relational", "en=on|mode=a<=b|csp_latency=2", None),
        ("bus_relational", "en=on|csp_latency=0", Some(0)),
        ("bus_single_port_ram", "async=on", None),
    ];
    let lean = resolved(&cases.map(|(name, params, _)| (name, params)));
    for (i, (_, _, delay)) in cases.into_iter().enumerate() {
        check_sync(&lean, i, delay);
    }
    lean_check("Controls", &lean);
}

#[test]
fn saved_masks_and_vector_lanes_reach_the_configuration() {
    let lean = resolved(&[
        (
            "dsp48e_bram_vacc",
            "arith_type=Signed  (2's comp)|bin_pt_in=5|n_bits_out=24",
        ),
        (
            "bus_replicate",
            "replication=4|csp_latency=0|implementation=behavioral|misc=off",
        ),
        (
            "bus_constant",
            "values=[0.5 -2]|n_bits=[8 5]|bin_pts=[3 0]|types=[0 1]",
        ),
        (
            "bus_convert",
            "n_bits_in=[8 1]|bin_pt_in=[3 0]|type_in=[1 2]|cmplx=on|type_out=0|overflow=2|quantization=2|latency=4",
        ),
        (
            "bus_scale",
            "n_bits_in=[5;7]|bin_pt_in=2|scale_factor=[-1 2]|cmplx=on",
        ),
        ("bus_mux", "n_inputs=3|n_bits=[4 7]|cmplx=on|mux_latency=2"),
        (
            "bus_single_port_ram",
            "init_vector=zeros(16,2)|n_bits=[8 4]|bin_pts=[3 1]|fan_latency=2|bram_latency=2",
        ),
    ]);
    for text in [
        "⟨8, 24, 5, .signed,",
        r#"⟨some 4, 0, "off", "behavioral", 1, 1⟩"#,
        "⟨8, 3, 4⟩",
        "⟨5, 0, -2⟩",
        "[-1, -1, 2, 2]",
        "⟨3, [8, 14], 2, false⟩",
        "⟨[8, 4], [3, 1], 16, 2, 2,",
    ] {
        assert!(lean.contains(text), "{text}");
    }
    assert_eq!(
        lean.matches(".boolean, false, .roundEven, .error").count(),
        2
    );
    check_sync(&lean, 1, Some(0));
    check_sync(&lean, 3, Some(4));
    check_sync(&lean, 6, Some(4));
    lean_check("Masks", &lean);
}

#[test]
fn malformed_masks_are_diagnostics() {
    for (family, fields) in [
        ("addr_bram_vacc", "vec_len=7"),
        ("dsp48e_bram_vacc", "n_bits_out=33"),
        ("vacc_async", "vec_len=54"),
        ("vacc_tvg", "len=0"),
        ("bus_convert", "type_in=2|n_bits_in=8"),
        ("bus_constant", "types=3"),
        ("bus_delay", "enable=on|csp_latency=0"),
        ("bus_replicate", "replication=0"),
        ("bus_logical", "bin_pt_a=2|bin_pt_b=3|align_bp=off"),
        ("bus_mult", "n_bits_a=0"),
        ("bus_negate", "overflow=3"),
        ("bus_scale", "scale_factor=[1 2 3]"),
        ("bus_scale", "n_bits_in=[1 2;3 4]"),
        ("bus_dual_port_ram", "n_bits=50000"),
        ("bus_single_port_ram", "depth=131073|n_bits=50000"),
        ("bus_single_port_ram", "init_vector=zeros(2,3)|n_bits=[4 8]"),
    ] {
        let t = translate(&[(family, fields)]);
        assert!(
            !t.diagnostics.is_empty() && !t.lean.contains("def stage0 "),
            "{family}"
        );
    }
}
