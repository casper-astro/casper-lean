//! Real archive parsing and translation, without a MATLAB or Lean installation.
use casper_slx::{Translation, catalog, emit_pipeline, slx::Model};
use std::io::{Cursor, Write};
use zip::{ZipWriter, write::SimpleFileOptions};

type Mask<'a> = &'a [(&'a str, &'a str)];

fn translate_blocks(blocks: &[(&str, Mask)]) -> Translation {
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    zip.start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    write!(zip, "<Model><System>").unwrap();
    for (i, &(family, mask)) in blocks.iter().enumerate() {
        write!(
            zip,
            r#"<Block BlockType="Reference" Name="block{i}" SID="{i}">
            <P Name="SourceBlock">casper_library_misc/{family}</P><InstanceData>"#
        )
        .unwrap();
        for (key, value) in mask {
            write!(zip, r#"<P Name="{key}">{value}</P>"#).unwrap();
        }
        write!(zip, "</InstanceData></Block>").unwrap();
    }
    write!(zip, "</System></Model>").unwrap();
    let model = Model::read(zip.finish().unwrap(), "misc_test").unwrap();
    assert_eq!(model.root.blocks.len(), blocks.len());
    for (b, &(family, _)) in model.root.blocks.iter().zip(blocks) {
        assert_eq!(b.family, Some(family));
    }
    emit_pipeline::translate(&model.select(None).unwrap())
}

fn translate(family: &str, mask: Mask) -> Translation {
    translate_blocks(&[(family, mask)])
}

fn resolved(family: &str, mask: Mask) -> String {
    let out = translate(family, mask);
    assert!(
        out.diagnostics.is_empty(),
        "{family}: {:?}",
        out.diagnostics
    );
    assert!(out.lean.contains("def unresolved : List String := []"));
    assert!(!out.lean.contains("sorry"), "{family}");
    out.lean
}

#[test]
fn all_26_families_emit_their_native_declarations() {
    // Expected latency with absent edits. convert_of defaults to a cleared drawing.
    let cases = [
        ("casper_test", None),
        ("complex_addsub", Some(4)),
        ("complex_conj", Some(1)),
        ("complex_convert", Some(3)),
        ("conv", Some(0)),
        ("convert", Some(4)),
        ("convert_of", None),
        ("edge", None),
        ("edge_detect", None),
        ("freeze_cntr", None),
        ("info_block", None),
        ("negedge", None),
        ("negedge_delay", None),
        ("of1", Some(0)),
        ("polynomial", Some(0)),
        ("posedge", None),
        ("power", Some(5)),
        ("power_dsp48e", Some(4)),
        ("pulse_ext", None),
        ("rcs", None),
        ("ri_to_c", Some(0)),
        ("sample_and_hold", None),
        ("spect_power", Some(4)),
        ("stopwatch", None),
        ("sync_gen", None),
        ("triggered_counter", None),
    ];
    assert_eq!(cases.len(), 26);
    assert!(cases.windows(2).all(|w| w[0].0 < w[1].0));
    for (family, latency) in cases {
        let lean = resolved(family, &[]);
        let entry = catalog::lookup(family).unwrap();
        let ns = entry.simulink_ns;
        assert!(lean.contains(&format!("import {}", entry.lean_module)));
        if matches!(family, "casper_test" | "info_block" | "rcs") {
            assert!(lean.contains(&format!("def platform0 : PlatformBlock := {ns}.platform")));
            assert!(lean.contains(&format!("theorem contract0 : statementOf (@{ns}.contract)")));
            assert!(!lean.contains("def stage0"));
        } else {
            assert!(
                lean.contains("def stage0 ") && lean.contains(&format!(":= {ns}.block")),
                "{family}"
            );
            assert!(
                lean.contains("theorem spec0 ")
                    && lean.contains(&format!("statementOf ({ns}.spec")),
                "{family}"
            );
            assert!(lean.contains("theorem shape0 "), "{family}");
        }
        assert_eq!(
            lean.contains("theorem sync0 "),
            latency.is_some(),
            "{family}"
        );
        if let Some(d) = latency {
            assert!(lean.contains(&format!(") {d} := {ns}.sync")), "{family}");
        }
    }
    // As in integration.rs, allow a single Lean invocation in environments
    // with the prebuilt modules. Include both sides of the conditional proofs.
    let mut blocks: Vec<(&str, Mask)> = cases.iter().map(|&(f, _)| (f, &[][..])).collect();
    blocks.extend_from_slice(&[
        ("complex_conj", &[("n_inputs", "0")]),
        (
            "convert",
            &[("quantization", "Round  (unbiased: Odd Values)")],
        ),
        ("convert_of", &[("bit_width_i", "16")]),
        ("polynomial", &[("n_polys", "2"), ("degree", "3")]),
        ("spect_power", &[("mode", "behavioral")]),
    ]);
    let out = translate_blocks(&blocks);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    assert!(!out.lean.contains("sorry"));
    if let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") {
        let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
        std::fs::create_dir_all(dir).unwrap();
        let path = dir.join("MiscStages.lean");
        std::fs::write(&path, out.lean).unwrap();
        assert!(
            std::process::Command::new(checker)
                .arg(path)
                .status()
                .unwrap()
                .success()
        );
    }
}

#[test]
fn active_and_cleared_drawings_have_different_proofs() {
    let empty = resolved(
        "complex_conj",
        &[("n_inputs", "0"), ("floating_point", "on")],
    );
    assert!(
        empty.contains("ComplexConjFull.empty_no_ports")
            && empty.contains("SimulinkBlock empty empty")
    );
    assert!(!empty.contains("theorem sync0"));
    let float = resolved(
        "complex_conj",
        &[
            ("n_inputs", "3"),
            ("floating_point", "on"),
            ("float_type", "custom"),
            ("exp_width", "5"),
            ("frac_width", "11"),
            ("overflow", "Flag as error"),
        ],
    );
    assert!(float.contains("⟨3, 16, 0, .floating, .flagError, 1, 5, 11⟩"));
    assert!(float.contains(".sync 96 cfg0 ok0"));
    let active = resolved(
        "convert_of",
        &[
            ("bit_width_i", "16"),
            ("binary_point_i", "12"),
            ("csp_latency", "1+2"),
            ("quantization", "Round  (unbiased: even values)"),
            ("overflow", "Error"),
        ],
    );
    assert!(active.contains("⟨16, 12, 8, 7, 3, .nearestEven, .flagError⟩"));
    assert!(active.contains(".spec cfg0 (.inr ok0)"));
    assert!(active.contains("SyncContract (stage0) 3"));
    let poly = resolved(
        "polynomial",
        &[
            ("n_polys", "2"),
            ("degree", "3"),
            ("mult_latency", "4"),
            ("conv_latency", "1"),
        ],
    );
    assert!(poly.contains(".active ⟨2, 3, 4, 1, 8, 0, 18, 17"));
    assert!(poly.contains("SyncContract (stage0 layout profile) 17"));
}

#[test]
fn masks_determine_types_and_counter_constants() {
    for (family, mask, expected) in [
        (
            "pulse_ext",
            &[("pulse_len", "2^26")][..],
            ".block 27 67108864",
        ),
        (
            "pulse_ext",
            &[("pulse_len", "20000000")],
            ".block 25 20000000",
        ),
        ("negedge_delay", &[("pulse_len", "1")], ".block 1 (-1)"),
        ("sample_and_hold", &[("period", "1")], "⟨0, 0⟩"),
        ("triggered_counter", &[("len", "-9")], ".block (-9)"),
        ("freeze_cntr", &[("CounterBits", "3+4")], ".block 7"),
        (
            "edge_detect",
            &[("edge", "Both"), ("polarity", "Active Low")],
            ".block ty .both false",
        ),
        (
            "complex_addsub",
            &[("BitWidth", "9"), ("add_latency", "3")],
            "⟨9, 3, 18, 18,",
        ),
        (
            "complex_convert",
            &[
                ("quantization", "Round  (unbiased: +/- Inf)"),
                ("latency", "5"),
            ],
            "⟨8, 8, 5, 7, 7, .roundAway, .wrap⟩",
        ),
        (
            "convert",
            &[("quantization", "Round  (unbiased: Odd Values)")],
            "width0 old extra",
        ),
        (
            "convert",
            &[("bin_pt_out", "7"), ("quantization", "Round  (biased: Up)")],
            "⟨7, 4, 7, .truncate",
        ),
        ("of1", &[("bit_num", "-2")], "resolveExact ⟨8, -2⟩"),
        ("power", &[("n_bits", "12")], "⟨12, 2, 3⟩"),
        ("power_dsp48e", &[("bitwidth", "14")], "⟨14, 28⟩"),
        (
            "spect_power",
            &[("mode", "behavioral"), ("mult_latency", "6")],
            "SyncContract (stage0 profile) 8",
        ),
        (
            "spect_power",
            &[("mode", "dsp48e"), ("add_latency", "-1")],
            "SyncContract (stage0 profile) 4",
        ),
        ("sync_gen", &[], "CoreConfig := ⟨8958⟩"),
        (
            "sync_gen",
            &[("scale", "1/2"), ("reorder_vec", "[2 3 4]")],
            "CoreConfig := ⟨5374⟩",
        ),
    ] {
        let lean = resolved(family, mask);
        assert!(lean.contains(expected), "{family} expected {expected}");
    }
}

#[test]
fn undefined_edits_never_fall_back_to_defaults() {
    for (family, key) in [
        ("casper_test", "stop_first_fail"),
        ("complex_addsub", "BitWidth"),
        ("complex_conj", "frac_width"),
        ("complex_convert", "bin_pt_out"),
        ("convert", "implementation"),
        ("convert_of", "binary_point_i"),
        ("freeze_cntr", "CounterBits"),
        ("negedge_delay", "pulse_len"),
        ("of1", "bit_num"),
        ("polynomial", "bits_in"),
        ("power", "add_latency"),
        ("power_dsp48e", "bitwidth"),
        ("pulse_ext", "pulse_len"),
        ("rcs", "user_val"),
        ("sample_and_hold", "period"),
        ("spect_power", "n_inputs"),
        ("sync_gen", "reorder_vec"),
        ("triggered_counter", "len"),
    ] {
        let out = translate(family, &[(key, "unknown_workspace_value")]);
        assert!(
            out.diagnostics
                .iter()
                .any(|s| s.contains("UnresolvedVar(unknown_workspace_value)")),
            "{family}"
        );
        assert!(!out.lean.contains("def stage0") && !out.lean.contains("def platform0"));
    }
}

#[test]
fn invalid_configs_do_not_emit_unprovable_stages() {
    for (family, key, value) in [
        ("complex_conj", "n_inputs", "513"),
        ("complex_conj", "bin_pt", "19"),
        ("complex_convert", "n_bits_in", "0"),
        ("convert", "bin_pt_out", "8"),
        ("convert_of", "bit_width_i", "1"),
        ("edge_detect", "edge", "bad_choice"),
        ("polynomial", "degree", "-1"),
        ("power_dsp48e", "bitwidth", "19"),
        ("sample_and_hold", "period", "0"),
        ("spect_power", "mode", "unknown"),
        ("sync_gen", "reorder_vec", "[1 0]"),
        ("sync_gen", "reorder_vec", "[2^64-1 7]"),
        ("sync_gen", "fft_simult_inputs", "0"),
        ("sync_gen", "scale", "1/3"),
    ] {
        let out = translate(family, &[(key, value)]);
        assert!(!out.diagnostics.is_empty(), "{family}");
        assert!(!out.lean.contains("def stage0"), "{family}");
    }
}
