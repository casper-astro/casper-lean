use casper_slx::{
    Translation,
    catalog::{self, CATALOG},
    emit_pipeline,
    slx::Model,
};
use std::{
    io::{Cursor, Write},
    process::Command,
};
use zip::{ZipWriter, write::SimpleFileOptions};

// Use actual library paths, SLX InstanceData, and the public reader and
// translator. Keep this inventory independent of the private module dispatcher.
fn families() -> Vec<&'static str> {
    let names: Vec<_> = CATALOG
        .iter()
        .filter(|e| e.library.starts_with("casper_library_ffts"))
        .map(|e| e.family)
        .collect();
    assert_eq!(names.len(), 21);
    names
}

fn translate(blocks: &[(&str, &[(&str, &str)])]) -> Translation {
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    zip.start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    write!(zip, "<ModelInformation><Model><System>").unwrap();
    for (i, (name, params)) in blocks.iter().enumerate() {
        let library = catalog::lookup(name).unwrap().library;
        write!(zip, r#"<Block BlockType="Reference" Name="{name}" SID="{i}"><P Name="SourceBlock">{library}/{name}</P><InstanceData>"#).unwrap();
        for (k, v) in *params {
            write!(zip, r#"<P Name="{k}">{v}</P>"#).unwrap();
        }
        write!(zip, "</InstanceData></Block>").unwrap();
    }
    write!(zip, "</System></Model></ModelInformation>").unwrap();
    let model = Model::read(zip.finish().unwrap(), "ffts").unwrap();
    emit_pipeline::translate(&model.select(None).unwrap())
}

fn check_stage(t: &Translation, i: usize, family: &str) {
    assert!(t.diagnostics.is_empty(), "{family}: {:?}", t.diagnostics);
    assert!(t.lean.contains("def unresolved : List String := []"));
    assert!(!t.lean.contains("sorry"));
    let ns = catalog::lookup(family).unwrap().simulink_ns;
    for (prefix, call) in [("def stage", "block"), ("theorem spec", "spec")] {
        let line = t
            .lean
            .lines()
            .find(|s| s.starts_with(&format!("{prefix}{i} ")))
            .unwrap();
        assert!(line.contains(&format!("{ns}.{call} ")), "{family}: {line}");
    }
    assert!(t.lean.contains(&format!("theorem shape{i} ")));
    let sync = matches!(
        family,
        "butterfly_direct"
            | "fft_direct"
            | "mirror_spectrum"
            | "twiddle_coeff_0"
            | "twiddle_coeff_1"
            | "twiddle_general"
            | "twiddle_pass_through"
            | "twiddle_stage_2"
    );
    assert_eq!(
        t.lean.contains(&format!("theorem sync{i} ")),
        sync,
        "{family}"
    );
    assert_eq!(t.lean.contains(&format!("{ns}.sync ")), sync, "{family}");
}

#[test]
fn all_21_defaults_resolve_individually() {
    for family in families() {
        check_stage(&translate(&[(family, &[])]), 0, family);
    }
}

#[test]
fn all_21_concrete_stages_share_a_namespace() {
    let names = families();
    let blocks: Vec<_> = names
        .iter()
        .map(|&family| {
            let params: &[(&str, &str)] = match family {
                "fft_direct" => &[("map_tail", "off"), ("shift_schedule", "[1 0]")],
                "fft_unscrambler" => &[("FFTSize", "2*3"), ("n_bits_in", "16")],
                "fft_stage_n" => &[("FFTSize", "4"), ("FFTStage", "4"), ("delays_bram", "off")],
                "fft_biplex_real_2x" => &[("bin_pt", "-1")],
                "hilbert" => &[("BitWidth", "12"), ("misc", "on")],
                "mirror_spectrum" => &[("input_bitwidth", "16"), ("negate_mode", "DSP48E")],
                "twiddle_coeff_0" => &[("mult_latency", "2+3"), ("bram_latency", "20")],
                "twiddle_coeff_1" => &[
                    ("n_inputs", "2"),
                    ("async", "on"),
                    ("add_latency", "3"),
                    ("bram_latency", "9"),
                ],
                "fft" | "fft_wideband_real" | "biplex_core" => &[("hardcode_shifts", "on")],
                "twiddle_stage_2" => &[("n_inputs", "2"), ("bin_pt_in", "[14 15]")],
                "twiddle_general" => &[("Coeffs", "[0:1]"), ("StepPeriod", "0")],
                "coeff_gen" => &[("Coeffs", "4"), ("quantization", "Truncate")],
                _ => &[("async", "on")],
            };
            (family, params)
        })
        .collect();
    let t = translate(&blocks);
    for (i, name) in names.iter().enumerate() {
        check_stage(&t, i, name);
    }
    assert!(!t.lean.contains("(ready : _)"));
    assert!(t.lean.contains("binaryPoint := 11"));
    assert!(t.lean.contains("binPtIn := 15"));
    assert!(t.lean.contains("binPts := [14, 15]"));
    assert!(t.lean.contains("coeffs := [0, 1]"));
    assert!(t.lean.contains("quantization := .truncate"));
    assert!(t.lean.contains("env.controlCompletion s 0 false t = false"));
    assert!(
        t.lean
            .contains(") 7 := CasperLean.MirrorSpectrumFull.Simulink.sync")
    );
    assert!(
        t.lean
            .contains(") 9 := Casper.Blocks.TwiddleCoeffZero.Simulink.sync")
    );
    assert!(
        t.lean
            .contains(") 8 := Casper.Blocks.TwiddleCoeffOne.Simulink.sync")
    );
    if let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") {
        let file =
            std::env::temp_dir().join(format!("casper_slx_ffts_{}.lean", std::process::id()));
        std::fs::write(&file, &t.lean).unwrap();
        let out = Command::new(checker).arg(&file).output().unwrap();
        std::fs::remove_file(file).unwrap();
        assert!(
            out.status.success(),
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn missing_workspace_variables_never_select_defaults() {
    for family in families() {
        let field = match family {
            "fft_direct" | "biplex_cplx_unscrambler" => "FFTSize",
            "coeff_gen" | "twiddle_general" | "butterfly_direct" => "Coeffs",
            "fft" | "fft_biplex" => "mult_spec",
            "fft_stage_n" => "FFTStage",
            "hilbert" => "BitWidth",
            "mirror_spectrum" => "negate_latency",
            "twiddle_stage_2" => "bin_pt_in",
            _ => "n_inputs",
        };
        let t = translate(&[(family, &[(field, "missing_fft_variable")])]);
        assert!(
            t.diagnostics
                .iter()
                .any(|d| d.contains("UnresolvedVar(missing_fft_variable)")),
            "{family}: {:?}",
            t.diagnostics
        );
        assert!(!t.lean.contains("def stage0"));
    }
}

#[test]
fn rejects_failed_drawings_and_retains_real_sync_hypotheses() {
    for (family, key, value) in [
        ("twiddle_coeff_1", "n_inputs", "-1"),
        ("fft_stage_n", "FFTStage", "6"),
        ("fft_unscrambler", "FFTSize", "4"),
        ("fft_biplex", "FFTSize", "-1"),
        ("twiddle_general", "Coeffs", "[]"),
        ("twiddle_stage_2", "bin_pt_in", "[1 2]"),
        ("coeff_gen", "quantization", "unknown_mode"),
        (
            "coeff_gen",
            "OpenFcn",
            "casper_library_ffts_twiddle_coeff_gen",
        ),
        ("fft_direct", "shift_schedule", "[1]"),
        ("fft_direct", "StartStage", "10"),
        ("biplex_core", "max_bits", "16"),
        ("mirror_spectrum", "bin_pt_in", "24"),
        ("fft_stage_n", "reg_retiming", "missing_option"),
    ] {
        let t = translate(&[(family, &[(key, value)])]);
        assert!(!t.diagnostics.is_empty(), "{family}");
        assert!(!t.lean.contains("def stage0"));
    }
    for name in ["twiddle_coeff_0", "twiddle_coeff_1", "twiddle_pass_through"] {
        let t = translate(&[(name, &[("n_inputs", "0")])]);
        assert!(t.diagnostics.is_empty());
        assert!(t.lean.contains("theorem spec0 "));
        assert!(t.lean.contains("theorem shape0 "));
        assert!(!t.lean.contains("theorem sync0"));
    }
}

#[test]
fn large_transforms_require_the_actual_resolver_to_succeed() {
    let t = translate(&[
        ("biplex_core", &[("FFTSize", "12")]),
        ("fft_unscrambler", &[]),
    ]);
    assert!(t.diagnostics.is_empty());
    assert!(
        t.lean
            .contains("def cfg0 (ready : result0.isSome = true) := result0.get ready")
    );
    assert!(t.lean.contains("Simulink.block (cfg0 ready) env"));
    assert!(t.lean.contains("Simulink.block (cfg1 ready).val initial"));
    assert!(t.lean.contains("true (cfg1 ready).property"));
}
