use casper_slx::{
    Translation,
    catalog::{self, CATALOG},
    emit_pipeline,
    slx::Model,
};
use std::{
    collections::BTreeSet,
    io::{Cursor, Write},
    process::Command,
};
use zip::{ZipWriter, write::SimpleFileOptions};

// Mask expressions and expected SyncContract latency. Choose the short,
// fixed modes where a module has a conditional sync theorem.
const CASES: &[(&str, &str, Option<u64>)] = &[
    (
        "datatype_conv_cos",
        "theta_binary_bits=16;fft_bits=19",
        Some(1),
    ),
    (
        "datatype_conv_sine",
        "theta_binary_bits=21;fft_bits=16",
        Some(1),
    ),
    (
        "delay_bram",
        "DelayLen=2^4;bram_latency=3;use_dsp48=on;async=off",
        Some(16),
    ),
    ("delay_bram_en_plus", "DelayLen=7;bram_latency=4", None),
    ("delay_bram_prog", "MaxDelay=9;bram_latency=2", None),
    (
        "delay_bram_prog_dp",
        "ram_bits=10;bram_latency=1;async=on",
        None,
    ),
    (
        "delay_complex",
        "delay=6;n_bits=18;bin_pt=-2;use_bram=1;bram_latency=3",
        Some(6),
    ),
    ("delay_slr", "DelayLen=7;async=off", Some(7)),
    ("delay_srl", "DelayLen=0;async=off", Some(0)),
    ("delay_tree", "fanout=5;bfac=2", Some(4)),
    (
        "delay_wideband_prog",
        "max_delay=33;n_inputs_bits=3;bram_latency=4;bram_type=Single Port;async=off",
        Some(8),
    ),
    (
        "fine_del_sub_blk",
        "fft_len=512;theta_bits=12;theta_binary_bits=9",
        None,
    ),
    (
        "finedelay_fstop_prog",
        "n_input=4;fft_len=512;fft_bits=16;theta_bits=14;sine_cos_bits=18;fft_cycle_bits=12",
        None,
    ),
    (
        "finedelay_fstop_prog_cordic",
        "n_input=2;fft_len=1024;fft_bits=18;theta_bits=20;theta_binary_bits=17;stages=9;fft_cycle_bits=17;sync_period=2^27",
        None,
    ),
    (
        "fringe_sub_blk",
        "fft_len=14;theta_bits=20;theta_binary_bits=-3;fft_cycle_bits=17;sync_period=27",
        None,
    ),
    ("partial_delay_prog", "n_inputs=3;mux_latency=2", Some(2)),
    ("pipeline", "csp_latency=1+2", Some(3)),
    ("sync_delay", "DelayLen=1", Some(1)),
    ("sync_delay_en", "DelayLen=0", Some(0)),
    ("sync_delay_prog", "MaxDelay=8", None),
    ("window_delay", "delay=3", Some(3)),
    ("barrel_switcher", "n_inputs=3;async=on", Some(3)),
    ("dbl_buffer", "depth=31;csp_latency=4", Some(6)),
    (
        "reorder",
        "map=[1 2 0 3];n_bits=65;n_inputs=2;map_latency=2;bram_latency=1;fanout_latency=0;double_buffer=0;bram_map=on;software_controlled=off",
        None,
    ),
    ("square_transposer", "n_inputs=3;async=off", Some(10)),
];

fn translate<'a>(blocks: impl IntoIterator<Item = (&'a str, &'a str)>) -> Translation {
    translate_wired(blocks, &[])
}

fn translate_wired<'a>(
    blocks: impl IntoIterator<Item = (&'a str, &'a str)>,
    edges: &[(usize, usize)],
) -> Translation {
    let mut xml = String::from("<ModelInformation><Model><System>");
    for (i, (family, fields)) in blocks.into_iter().enumerate() {
        let entry = catalog::lookup(family).unwrap();
        xml += &format!(
            r#"<Block Name="b{i}" SID="{i}" BlockType="Reference"><P Name="SourceBlock">{}/{family}</P><InstanceData>"#,
            entry.library
        );
        for field in fields.split(';').filter(|s| !s.is_empty()) {
            let (key, value) = field.split_once('=').unwrap();
            xml += &format!(r#"<P Name="{key}">{value}</P>"#);
        }
        xml += "</InstanceData></Block>";
    }
    for (src, dst) in edges {
        xml +=
            &format!(r#"<Line><P Name="Src">{src}#out:1</P><P Name="Dst">{dst}#in:1</P></Line>"#);
    }
    xml += "</System></Model></ModelInformation>";
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    zip.start_file("simulink/blockdiagram.xml", SimpleFileOptions::default())
        .unwrap();
    zip.write_all(xml.as_bytes()).unwrap();
    let model = Model::read(zip.finish().unwrap(), "delays_reorder").unwrap();
    emit_pipeline::translate(&model.select(None).unwrap())
}

fn clean(t: Translation) -> String {
    assert!(t.diagnostics.is_empty(), "{:?}", t.diagnostics);
    assert!(t.lean.contains("def unresolved : List String := []"));
    assert!(!t.lean.contains("sorry"));
    t.lean
}

fn lean_check(name: &str, lean: &str) {
    let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") else {
        return;
    };
    let file = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(&file, lean).unwrap();
    let r = Command::new(checker).arg(&file).output().unwrap();
    assert!(
        r.status.success(),
        "{}\n{}\n{}",
        file.display(),
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );
}

#[test]
fn all_25_native_stages() {
    let catalog: BTreeSet<_> = CATALOG
        .iter()
        .filter(|e| {
            matches!(
                e.library,
                "casper_library_delays" | "casper_library_reorder"
            )
        })
        .map(|e| e.family)
        .collect();
    assert_eq!(CASES.len(), 25);
    assert_eq!(CASES.iter().map(|c| c.0).collect::<BTreeSet<_>>(), catalog);
    let lean = clean(translate(CASES.iter().map(|&(f, p, _)| (f, p))));
    for (i, &(family, _, latency)) in CASES.iter().enumerate() {
        let e = catalog::lookup(family).unwrap();
        assert_eq!(e.kind, "stream");
        assert!(lean.contains(&format!("import {}\n", e.lean_module)));
        let declaration = |decl: &str| {
            let prefix = format!("{decl}{i} ");
            lean.lines()
                .find(|l| l.starts_with(&prefix))
                .unwrap_or_else(|| panic!("{family} missing {decl}{i}"))
        };
        let stage = declaration("def stage");
        if family == "window_delay" {
            assert!(stage.contains(&format!("window{i} false false")));
            assert!(
                declaration("def window")
                    .contains("Casper.WindowDelay.Simulink.block 2 riseInit fallInit")
            );
        } else {
            assert!(
                stage.contains(&format!("{}.block ", e.simulink_ns)),
                "{family}: {stage}"
            );
        }
        assert!(declaration("theorem spec").contains(&format!("{}.spec ", e.simulink_ns)));
        assert!(declaration("theorem shape").contains(&format!("Shape ((stage{i}")));
        let sync = lean
            .lines()
            .find(|l| l.starts_with(&format!("theorem sync{i} ")));
        assert_eq!(sync.is_some(), latency.is_some(), "{family}");
        if let (Some(line), Some(d)) = (sync, latency) {
            assert!(
                line.contains(&format!(") {d} := {}.sync ", e.simulink_ns)),
                "{family}: {line}"
            );
        }
    }
    for expected in [
        "⟨16, 3, true, false⟩",
        "⟨6, 18, -2, true, 3⟩",
        "⟨5, 2, 3⟩",
        "⟨3, 3, 4, true, false⟩",
        "⟨4, 512, 16, 14, 18, 12, fractionBP, rateBP, 127⟩",
        "List.ofFn (fun j : Fin 9",
        "⟨3, 6, 20, -3, 17, 5, 27⟩",
        "Casper.Blocks.SyncDelayProg.Simulink.block 8",
        "Casper.ReorderFamily.makeRawPlan raw23 3",
    ] {
        assert!(lean.contains(expected), "{expected}");
    }
    lean_check("DelaysReorder.lean", &lean);
}

#[test]
fn omitted_fields_and_conditional_sync() {
    let lean = clean(translate(CASES.iter().map(|&(f, _, _)| {
        // The stock four-cycle sync_delay has a deliberate retrigger diagnostic.
        (f, if f == "sync_delay" { "DelayLen=0" } else { "" })
    })));
    assert_eq!(lean.matches("theorem spec").count(), 25);
    for expected in [
        "CasperLean.DelayBramProgDp.Config := ⟨10, 2, false⟩",
        "Casper.DelayWidebandProg.RuntimeConfig := ⟨2, 8, 2, false, false⟩",
        "Casper.Fixed.Pipeline.Simulink.block 3 ty",
        "Casper.WindowDelay.Simulink.block 9 riseInit fallInit",
        "Casper.Fixed.SyncDelayEn.Simulink.block ⟨.floating, 4, false⟩",
    ] {
        assert!(lean.contains(expected), "{expected}");
    }
    lean_check("DelaysReorderDefaults.lean", &lean);
    let lean = clean(translate([
        ("delay_bram", "async=on"),
        ("delay_slr", "async=on"),
        ("delay_srl", "async=on"),
        ("sync_delay", "prog_delay=on;DelayLen=1"),
        ("sync_delay_en", "DelayLen=1"),
        ("window_delay", "delay=4"),
        ("square_transposer", "async=on;n_inputs=2"),
    ]));
    assert_eq!(lean.matches("theorem shape").count(), 7);
    assert!(!lean.contains("theorem sync"));
    lean_check("DelaysReorderGated.lean", &lean);
}

#[test]
fn every_mask_field_is_decoded() {
    for &(family, fields, _) in CASES {
        for field in fields.split(';') {
            let (key, _) = field.split_once('=').unwrap();
            let mask = fields.replace(field, &format!("{key}=missing_workspace_value"));
            let t = translate([(family, mask.as_str())]);
            assert!(!t.lean.contains("def stage0 "), "{family}.{key}");
            assert!(
                t.diagnostics
                    .iter()
                    .any(|s| s.contains("UnresolvedVar(missing_workspace_value)")),
                "{family}.{key}: {:?}",
                t.diagnostics
            );
        }
    }
}

#[test]
fn data_and_sync_paths_preserve_their_own_latency() {
    let lean = clean(translate_wired(
        [
            ("delay_slr", "DelayLen=5;async=off"),
            ("delay_srl", "DelayLen=2"),
            ("delay_bram", "DelayLen=8"),
            ("pipeline", "latency=3"),
            ("sync_delay", "DelayLen=1"),
            ("window_delay", "delay=3"),
        ],
        &[(0, 1), (1, 2), (2, 3), (4, 5)],
    ));
    assert!(lean.contains("SyncContract (chain3 ty).block 18"));
    assert!(lean.contains("SyncContract (chain5).block 4"));
    lean_check("DelaysReorderPaths.lean", &lean);
}

#[test]
fn invalid_or_empty_drawings_have_no_stage() {
    for (family, fields) in [
        ("delay_bram", "DelayLen=3;bram_latency=2"),
        ("delay_bram_en_plus", "DelayLen=0"),
        ("delay_bram_prog_dp", "ram_bits=0"),
        ("delay_complex", "delay=3;use_bram=1;bram_latency=2"),
        ("delay_slr", "DelayLen=0"),
        ("delay_srl", "DelayLen=-1"),
        ("delay_srl", "DelayLen=2^31"),
        ("delay_tree", "fanout=2;bfac=3"),
        ("delay_wideband_prog", "max_delay=0"),
        ("delay_wideband_prog", "async=on;bram_type=Single Port"),
        ("finedelay_fstop_prog", "fft_len=6"),
        ("finedelay_fstop_prog_cordic", "n_input=4"),
        ("fringe_sub_blk", "fft_len=13"),
        ("partial_delay_prog", "n_inputs=1"),
        ("window_delay", "delay=0"),
        ("barrel_switcher", "n_inputs=0"),
        ("dbl_buffer", "depth=0"),
        ("reorder", "map=[]"),
        ("reorder", "map=[1 1]"),
        ("reorder", "map=[0 2]"),
        ("reorder", "map=[0 1 2]"),
        ("reorder", "software_controlled=on;map_latency=4"),
        ("square_transposer", "n_inputs=0"),
    ] {
        let t = translate([(family, fields)]);
        assert!(!t.diagnostics.is_empty(), "{family} {fields}");
        assert!(!t.lean.contains("def stage0 "), "{family} {fields}");
    }
}

#[test]
fn reorder_modes_agree_with_the_lean_resolver() {
    let mut lean = clean(translate([
        ("reorder", "map=[0:7]"),
        ("reorder", "map=[1 0];n_bits=65"),
        ("reorder", "map=[1 2 0 4 3 5 6 7]"),
        ("reorder", "map=[0 0];double_buffer=1"),
        ("reorder", "map=[1 1];software_controlled=on"),
        ("reorder", ""),
    ]));
    lean += "\nopen SlxGenerated Casper.ReorderFamily\n";
    for (i, order) in [1, 2, 6, 2, 2, 4].into_iter().enumerate() {
        assert!(
            lean.contains(&format!("makeRawPlan raw{i} {order})")),
            "map {i}"
        );
        lean += &format!("example : resolve raw{i} = .ready cfg{i} := by decide\n");
    }
    lean_check("DelaysReorderReorder.lean", &lean);
}
