use casper_slx::{Translation, catalog, emit_pipeline, slx::Model};
use std::{
    io::{Cursor, Write},
    process::Command,
};
use zip::{ZipWriter, write::SimpleFileOptions};

// One real mask key to exercise workspace errors and the default sync delay,
// if the native theorem applies to the default configuration.
const CASES: &[(&str, &str, Option<u64>)] = &[
    ("first_tap", "PFBSize", None),
    ("first_tap_real", "n_pol_blocks", None),
    ("last_tap", "TotalTaps", Some(5)),
    ("last_tap_async", "data_in_bits", Some(4)),
    ("last_tap_real", "mult_latency", Some(2)),
    ("pfb_coeff_gen", "nput", Some(4)),
    ("pfb_fir", "mult_spec", None),
    ("pfb_fir_coeff_gen", "n_taps", Some(3)),
    ("pfb_fir_generic", "CoeffBitWidth", None),
    ("pfb_fir_real", "conv_latency", None),
    ("pfb_fir_taps", "bin_pt_coeff", None),
    ("tap", "coeff_frac_width", None),
    ("tap_async", "this_tap", None),
    ("tap_real", "delay", None),
    ("auto_tap", "n_simultan", None),
    ("baseline_tap", "ant_sep", Some(0)),
    ("cmac", "n_bits_a", None),
    ("cross_multiplier", "aggregation", Some(4)),
    ("dual_pol_cmac", "bin_pt_in", None),
    ("xeng", "use_ded_mult", None),
    ("xeng_descramble", "num_ants", None),
    ("xeng_descramble_4ant", "demux_factor", None),
    ("xeng_tvg", "sync_period", None),
];

fn reference(i: usize, family: &str, params: &[(&str, &str)]) -> String {
    let lib = catalog::lookup(family).unwrap().library;
    let fields: String = params
        .iter()
        .map(|(key, value)| format!(r#"<P Name="{key}">{value}</P>"#))
        .collect();
    format!(
        r#"<Block BlockType="Reference" Name="b{i}" SID="{i}">
        <P Name="SourceBlock">{lib}/{family}</P><InstanceData>{fields}</InstanceData>
        </Block>"#
    )
}

fn translate(blocks: &str) -> Translation {
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    zip.start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    write!(
        zip,
        "<ModelInformation><Model><System>{blocks}</System></Model></ModelInformation>"
    )
    .unwrap();
    let model = Model::read(zip.finish().unwrap(), "pfbs_correlator").unwrap();
    emit_pipeline::translate(&model.select(None).unwrap())
}

fn resolved(blocks: &str) -> String {
    let t = translate(blocks);
    assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
    assert!(t.lean.contains("def unresolved : List String := []"));
    assert!(!t.lean.contains("sorry"));
    t.lean
}

fn check_lean(name: &str, code: &str) {
    // Same optional checker convention as tests/integration.rs.
    let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") else {
        return;
    };
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    std::fs::create_dir_all(dir).unwrap();
    let path = dir.join(format!("PfbsCorrelator{name}.lean"));
    std::fs::write(&path, code).unwrap();
    let output = Command::new(checker).arg(path).output().unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn all_families_have_native_stream_proofs() {
    let families: std::collections::BTreeSet<_> = catalog::CATALOG
        .iter()
        .filter(|e| {
            matches!(
                e.library,
                "casper_library_pfbs" | "casper_library_correlator"
            )
        })
        .map(|e| e.family)
        .collect();
    assert_eq!(families.len(), 23);
    assert_eq!(families, CASES.iter().map(|c| c.0).collect());
    let mut blocks = String::new();
    for (i, &(family, _, latency)) in CASES.iter().enumerate() {
        let block = reference(i + 1, family, &[]);
        // Translate individually so another block cannot supply a missing import.
        let code = resolved(&block);
        let entry = catalog::lookup(family).unwrap();
        assert!(
            code.contains(&format!("import {}\n", entry.lean_module)),
            "{family}"
        );
        for declaration in ["def stage0 ", "theorem spec0 ", "theorem shape0 "] {
            assert!(code.contains(declaration), "{family} missing {declaration}");
        }
        let ns = entry.simulink_ns;
        assert!(code.contains(&format!(":= {ns}.block ")), "{family}");
        assert!(
            code.contains(&format!("statementOf ({ns}.spec ")),
            "{family}"
        );
        let sync = code.lines().find(|line| line.starts_with("theorem sync0 "));
        assert_eq!(sync.is_some(), latency.is_some(), "{family}");
        if let Some(n) = latency {
            assert!(sync.unwrap().contains(&format!(") {n} :=")), "{family}");
            assert!(code.contains(&format!("{ns}.sync ")), "{family}");
        }
        blocks.push_str(&block);
    }
    let combined = resolved(&blocks);
    assert_eq!(combined.matches("def stage").count(), 23);
    check_lean("Defaults", &combined);
}

#[test]
fn workspace_errors_do_not_fall_back_to_defaults() {
    for &(family, key, _) in CASES {
        let t = translate(&reference(1, family, &[(key, "unknown_workspace_name")]));
        assert!(
            t.diagnostics
                .iter()
                .any(|msg| msg.contains("UnresolvedVar(unknown_workspace_name)")),
            "{family}: {:?}",
            t.diagnostics
        );
        assert!(!t.lean.contains("def stage0 "), "{family}");
    }
}

#[test]
fn bypass_singletons_and_non_power_of_two_tree_delays() {
    let mut blocks = String::new();
    for (i, (family, key, value)) in [
        ("tap", "delay", "0"),
        ("tap_real", "delay", "0"),
        ("pfb_fir", "TotalTaps", "1"),
        ("pfb_fir_real", "TotalTaps", "1"),
        ("pfb_fir_taps", "n_taps", "1"),
        ("last_tap", "TotalTaps", "2^2+1"),
        ("last_tap_async", "total_taps", "7"),
    ]
    .iter()
    .enumerate()
    {
        blocks += &reference(i + 1, family, &[(key, value)]);
    }
    let code = resolved(&blocks);
    for (i, latency) in [0, 0, 7, 7, 4, 6, 6].iter().enumerate() {
        assert!(
            code.lines()
                .any(|s| s.starts_with(&format!("theorem sync{i} "))
                    && s.contains(&format!(") {latency} :="))),
            "sync{i}"
        );
    }
    check_lean("Sync", &code);
}

#[test]
fn mask_values_reach_the_native_configurations() {
    let blocks = reference(
        1,
        "pfb_coeff_gen",
        &[("fwidth", "3/4"), ("WindowType", "hann")],
    ) + &reference(
        2,
        "cross_multiplier",
        &[
            ("streams", "3"),
            ("quantisation", "Round  (unbiased: even values)"),
            ("overflow", "Error"),
        ],
    ) + &reference(
        3,
        "xeng",
        &[
            ("n_ants", "4"),
            ("use_ded_mult", "[0 1 2]"),
            ("demux_factor", "2"),
        ],
    ) + &reference(
        4,
        "pfb_fir",
        &[("mult_spec", "[0 1]"), ("MakeBiplex", "on")],
    ) + &reference(
        5,
        "pfb_fir_generic",
        // A large ROM catches accidental unfolding of the folding test in Lean.
        &[
            ("TotalTaps", "32"),
            ("PFBSize", "16"),
            ("BitWidthOut", "0"),
            ("complex", "on"),
        ],
    );
    let code = resolved(&blocks);
    for expected in [
        "\"hann\", 3, 4⟩",
        "⟨3, 2, 4, 3, 9, 6, 2, 1, 0, .nearestEven, .flagError⟩",
        "[0, 1, 2], .two",
        "[.finite 0 1, .finite 1 1]",
        "19 + gain.val, gain.val, true",
    ] {
        assert!(code.contains(expected), "{expected}");
    }
    check_lean("Masks", &code);
}

#[test]
fn shipping_width_and_cmac_boundaries() {
    let mut blocks = String::new();
    for (i, family, factor, exact, short) in [
        (1, "xeng", "4", "20", "19"),
        (2, "xeng_descramble", "8", "40", "39"),
        (3, "xeng_descramble_4ant", "2", "6", "5"),
    ] {
        let block = |acc| reference(i, family, &[("demux_factor", factor), ("acc_len", acc)]);
        let bad = translate(&block(short));
        assert!(bad.diagnostics.iter().any(|d| d.contains("ship_el_del")));
        assert!(!bad.lean.contains("def stage0 "));
        blocks += &block(exact);
    }
    // Signed n_bits is admitted when the resolved lane width is positive.
    // For -2, the width changes from zero at 8 to one at 9.
    let width = |acc| {
        reference(
            4,
            "xeng_descramble_4ant",
            &[("n_bits", "-2"), ("acc_len", acc)],
        )
    };
    assert!(!translate(&width("8")).diagnostics.is_empty());
    blocks += &width("9");
    for (i, bp) in [(5, "0"), (6, "4")] {
        blocks += &reference(i, "dual_pol_cmac", &[("bin_pt_in", bp)]);
    }
    check_lean("Boundaries", &resolved(&blocks));
}

#[test]
fn empty_drawings_and_out_of_domain_masks_are_diagnostic() {
    for (family, key, value) in [
        ("pfb_fir_coeff_gen", "n_taps", "0"),
        ("pfb_fir_generic", "TotalTaps", "0"),
        ("pfb_fir_taps", "n_taps", "0"),
        ("xeng", "n_ants", "0"),
        ("pfb_fir_generic", "floating_point", "on"),
        ("pfb_fir_coeff_gen", "n_taps", "5"),
        ("tap", "delay", "2"),
        ("tap_async", "this_tap", "2"),
        ("baseline_tap", "ant_sep", "4"),
        ("xeng_descramble", "demux_factor", "3"),
        ("dual_pol_cmac", "bin_pt_in", "-1"),
        ("dual_pol_cmac", "bin_pt_in", "5"),
        ("cmac", "multiplier_implementation", "unknown"),
    ] {
        let t = translate(&reference(1, family, &[(key, value)]));
        assert!(!t.diagnostics.is_empty(), "{family} {key}");
        assert!(!t.lean.contains("def stage0 "));
    }

    // X-engine per-address RAM lifetime violations (rejected by xeng_init.m & DrawLegal)
    // must be rejected as diagnostics rather than emitting unprovable stages.
    for (ants, acc, demux, bad_addr) in [("8", "32", "4", "35"), ("4", "22", "4", "9")] {
        let t = translate(&reference(
            1,
            "xeng",
            &[
                ("n_ants", ants),
                ("acc_len", acc),
                ("demux_factor", demux),
            ],
        ));
        assert!(
            t.diagnostics
                .iter()
                .any(|d| d.contains(&format!("wide address {bad_addr}"))),
            "ants={ants} acc={acc} demux={demux}: {:?}",
            t.diagnostics
        );
        assert!(!t.lean.contains("def stage0 "));
    }
    let ok_xeng = resolved(&reference(
        1,
        "xeng",
        &[("n_ants", "4"), ("acc_len", "22"), ("demux_factor", "2")],
    ));
    assert!(ok_xeng.contains("Casper.Xeng.DrawLegal"));
    check_lean("XengLifetimeOk", &ok_xeng);
}
