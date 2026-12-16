use casper_slx::{
    Translation,
    catalog::{self, CATALOG},
    emit_pipeline,
    slx::Model,
};
use std::io::{Cursor, Write};
use zip::{ZipWriter, write::SimpleFileOptions};

type Instance<'a> = (&'a str, &'a [(&'a str, &'a str)]);

fn families() -> impl Iterator<Item = &'static catalog::Entry> {
    CATALOG.iter().filter(|e| {
        matches!(
            e.library,
            "casper_library_downconverter" | "casper_library_multipliers"
        )
    })
}

fn fixture(instances: &[Instance]) -> Translation {
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    zip.start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    zip.write_all(br#"<Model><System><Block BlockType="SubSystem" Name="wrapper" SID="1">
        <Mask><Parameter Name="ticks" Value="3"/><Parameter Name="weights" Value="[1 -2 3 4 4 3 -2 1]"/></Mask>
        <System>"#).unwrap();
    for (i, &(family, params)) in instances.iter().enumerate() {
        let entry = catalog::lookup(family).unwrap();
        // The multiplier library saves conjugated variants with a trailing '*'.
        let source = family.replace("_conj", "*");
        write!(
            zip,
            r#"<Block BlockType="Reference" Name="dut{i}" SID="{}">
            <P Name="SourceBlock">{}/{source}</P><InstanceData>"#,
            i + 2,
            entry.library
        )
        .unwrap();
        for (name, value) in params {
            write!(zip, r#"<P Name="{name}">{value}</P>"#).unwrap();
        }
        zip.write_all(b"</InstanceData></Block>").unwrap();
    }
    zip.write_all(b"</System></Block></System></Model>")
        .unwrap();
    let model = Model::read(zip.finish().unwrap(), "downconv_mult").unwrap();
    let selection = model.select(Some("wrapper")).unwrap();
    assert_eq!(selection.system.blocks.len(), instances.len());
    for (block, (family, _)) in selection.system.blocks.iter().zip(instances) {
        assert_eq!(block.family, Some(*family));
    }
    emit_pipeline::translate(&selection)
}

fn translate(family: &str, params: &[(&str, &str)]) -> Translation {
    fixture(&[(family, params)])
}

fn resolved(family: &str, params: &[(&str, &str)], latency: Option<u64>) -> String {
    let output = translate(family, params);
    assert!(
        output.diagnostics.is_empty(),
        "{family}: {:?}",
        output.diagnostics
    );
    let lean = output.lean;
    let entry = catalog::lookup(family).unwrap();
    let ns = entry.simulink_ns;
    assert!(lean.contains("def unresolved : List String := []"));
    assert!(!lean.contains("sorry"));
    assert!(lean.contains(&format!("import {}\n", entry.lean_module)));
    assert!(lean.contains("def stage0 ") && lean.contains(&format!(":= {ns}.block ")));
    assert!(lean.contains(&format!(": statementOf ({ns}.spec ")));
    assert!(lean.contains("theorem spec0 ") && lean.contains("theorem shape0 "));
    assert_eq!(
        lean.contains("theorem sync0 "),
        latency.is_some(),
        "{family}"
    );
    if let Some(d) = latency {
        assert!(lean.contains(&format!("{ns}.sync ")));
        assert!(
            lean.lines()
                .any(|line| line.starts_with("theorem sync0 ")
                    && line.contains(&format!(") {d} :="))),
            "{family}: expected {d} clocks"
        );
    }
    lean
}

#[test]
fn every_downconv_mult_family_from_a_default_slx_mask() {
    let mut count = 0;
    for e in families() {
        let latency = match e.family {
            "lo_const" | "sincos" => None,
            "cosin" => Some(7),
            "dds" | "lo_osc" | "fir_tap" | "fir_tap_async" => Some(2),
            "dec_fir" | "dec_fir_async" | "cmult_dsp48e" => Some(4),
            "feedback_osc" => Some(11),
            "fir_col" | "fir_col_async" | "fir_dbl_tap" | "mixer" => Some(3),
            "fir_dbl_col" | "cmult" => Some(5),
            "rcmult" => Some(0),
            name if name.starts_with("cmult_4bit_") => Some(1),
            name => panic!("missing test case for {name}"),
        };
        resolved(e.family, &[], latency);
        count += 1;
    }
    assert_eq!(count, 26);
}

#[test]
fn combined_stages_and_alternate_proof_branches() {
    let mut cases: Vec<Instance> = families().map(|e| (e.family, &[][..])).collect();
    cases.extend_from_slice(&[
        ("dds", &[("freq", "0")]),
        ("mixer", &[("freq_div", "8"), ("bram_latency", "4")]),
        ("feedback_osc", &[("phase_steps_bits", "5")]),
        ("sincos", &[("depth_bits", "8"), ("handle_sync", "on")]),
        ("fir_col", &[("coeff", "[1 -2 3]"), ("n_inputs", "3")]),
        ("dec_fir", &[("coeff", "weights"), ("n_inputs", "2")]),
        ("dec_fir_async", &[("coeff", "weights"), ("n_inputs", "2")]),
        ("dec_fir_async", &[("async", "on")]),
        (
            "cmult",
            &[("floating_point", "on"), ("in_latency", "ticks")],
        ),
    ]);
    let out = fixture(&cases);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    assert!(!out.lean.contains("sorry"));
    for decl in ["def stage", "theorem spec", "theorem shape"] {
        assert_eq!(out.lean.matches(decl).count(), cases.len());
    }
    // Opt-in Lean typecheck via CASPER_SLX_LEAN_CHECK.
    if let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") {
        let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
        std::fs::create_dir_all(dir).unwrap();
        let file = dir.join("DownconvMult.lean");
        std::fs::write(&file, out.lean).unwrap();
        let result = std::process::Command::new(checker)
            .arg(file)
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

#[test]
fn conditional_sync_tracks_mask_and_initial_state() {
    for family in ["fir_tap_async", "fir_col_async", "dec_fir_async"] {
        resolved(family, &[("async", "on")], None);
    }
    resolved(
        "cmult",
        &[("async", "on"), ("pipelined_enable", "off")],
        None,
    );
    resolved("cosin", &[("table_bits", "0")], None);
    resolved(
        "sincos",
        &[("handle_sync", "on"), ("depth_bits", "0")],
        None,
    );
    resolved(
        "sincos",
        &[
            ("handle_sync", "on"),
            ("depth_bits", "6"),
            ("bram_latency", "ticks"),
        ],
        Some(3),
    );
    let constant = resolved("dds", &[("num_lo", "2"), ("freq", "2")], None);
    assert!(constant.contains("Casper.Dds.constantChildren"));
    let running = resolved(
        "dds",
        &[("num_lo", "2"), ("freq", "1"), ("latency", "ticks+1")],
        Some(4),
    );
    assert!(running.contains("Casper.Dds.oscillatorChildren"));
    let initial = resolved("dec_fir_async", &[], Some(4));
    for field in ["syncFirst", "syncTree", "syncConvert"] {
        assert!(initial.contains(&format!("s.{field} = (fun _ => false)")));
    }
}

#[test]
fn nondefault_masks_and_enclosing_expressions() {
    let fields = [
        ("coeff", "weights"),
        ("n_inputs", "2"),
        ("add_latency", "ticks"),
    ];
    let dec = resolved("dec_fir", &fields, Some(13));
    assert!(dec.contains("columns := 2, folded := true"));
    let asynchronous = resolved("dec_fir_async", &fields, Some(13));
    assert!(asynchronous.contains("⟨-2, 0⟩"));
    resolved(
        "fir_col",
        &[("coeff", "[0.125 -0.5 0.25]"), ("n_inputs", "3")],
        Some(7),
    );
    resolved(
        "fir_tap_async",
        &[("dbl", "on"), ("add_latency", "ticks")],
        Some(5),
    );
    resolved("fir_dbl_tap", &[("latency", "ticks")], Some(6));
    let mixer = resolved(
        "mixer",
        &[("freq_div", "16"), ("nstreams", "4"), ("bram_latency", "5")],
        Some(6),
    );
    assert!(mixer.contains("Casper.Mixer.oscillatorConfig"));
    let feedback = resolved("feedback_osc", &[("phase_steps_bits", "5")], Some(9));
    assert!(feedback.contains("Casper.FeedbackOsc.shortTiming"));
    let float = resolved(
        "cmult",
        &[
            ("async", "on"),
            ("pipelined_enable", "on"),
            ("floating_point", "on"),
            ("multiplier_implementation", "embedded multiplier core"),
            ("pipeline_cmult_en", "on"),
            ("pipeline_latency", "ticks+1"),
            ("in_latency", "1"),
        ],
        Some(9),
    );
    assert!(float.contains("embedded multiplier core"));
    let dsp = resolved(
        "cmult_dsp48e",
        &[("cast_latency", "ticks"), ("conjugated", "on")],
        Some(7),
    );
    assert!(dsp.contains("Casper.CmultDsp48e.Valid cfg0"));
}

#[test]
fn unresolved_expressions_cannot_fall_back_to_defaults() {
    for (family, key) in [
        ("cosin", "phase"),
        ("dds", "freq"),
        ("feedback_osc", "n_bits_rotation"),
        ("dec_fir", "coeff"),
        ("dec_fir_async", "input_bp"),
        ("fir_col", "first_stage_hdl"),
        ("fir_col_async", "dbl"),
        ("fir_dbl_col", "coeff"),
        ("fir_dbl_tap", "factor"),
        ("fir_tap", "csp_latency"),
        ("fir_tap_async", "coeff_bin_pt"),
        ("lo_const", "phase"),
        ("lo_osc", "counter_start"),
        ("mixer", "nstreams"),
        ("rcmult", "mult_latency"),
        ("sincos", "handle_sync"),
        ("cmult", "pipeline_latency"),
        ("cmult_dsp48e", "bin_pt_c"),
        ("cmult_4bit_br", "add_latency"),
        ("cmult_4bit_br_conj", "mult_latency"),
        ("cmult_4bit_em", "mult_latency"),
        ("cmult_4bit_em_conj", "add_latency"),
        ("cmult_4bit_hdl", "add_latency"),
        ("cmult_4bit_hdl_conj", "mult_latency"),
        ("cmult_4bit_sl", "mult_latency"),
        ("cmult_4bit_sl_conj", "add_latency"),
    ] {
        let out = translate(family, &[(key, "missing_workspace_value")]);
        assert!(
            out.diagnostics
                .iter()
                .any(|s| s.contains("UnresolvedVar(missing_workspace_value)")),
            "{family} {key}: {:?}",
            out.diagnostics
        );
        assert!(!out.lean.contains("def stage0 "), "{family}");
    }
}

#[test]
fn invalid_masks_do_not_emit_unprovable_stages() {
    for (family, key, value) in [
        ("cmult_dsp48e", "n_bits_b", "19"),
        ("cmult", "overflow", "unknown_policy"),
        ("fir_col", "n_inputs", "3"),
        ("fir_dbl_col", "n_inputs", "2"),
        ("feedback_osc", "phase_steps_bits", "4"),
        ("dds", "freq_div", "3"),
        ("lo_osc", "n_bits", "0"),
    ] {
        let out = translate(family, &[(key, value)]);
        assert!(!out.diagnostics.is_empty(), "{family}");
        assert!(!out.lean.contains("def stage0 "));
    }
}
