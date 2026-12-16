# CASPER Lean

Lean 4 models and proofs for 195 CASPER DSP and XPS blocks, plus a Rust `.slx`-to-Lean importer ([`tools/casper-slx/`](tools/casper-slx/)) that reads Simulink models without MATLAB.

Written against [`xzackli/mlib_devel-lean@m2025a-lean`](https://github.com/xzackli/mlib_devel-lean/tree/m2025a-lean) (a fork of `casper-astro/mlib_devel@m2025a` with bug fixes found during formalization). Proofs currently cover the Lean models of the `mlib_devel` blocks and SysGen primitives; we plan to eventually try to cover MATLAB/VMC runtime behavior and Vivado HDL synthesis as well.

## Usage

Requires Lean 4.35.0 ([`lean-toolchain`](lean-toolchain)) via [elan](https://github.com/leanprover/elan), and Rust for `casper-slx`.

```sh
# Build the Lean library and check axioms / clients
lake exe cache get && lake build
lake env lean Axioms.lean
lake env lean tests/SimulinkComposeClient.lean
lake env lean tests/DiagramTest.lean

# Translate a Simulink .slx model to Lean and typecheck it
(cd tools/casper-slx && cargo build --release --locked)
./tools/casper-slx/target/release/casper-slx pipeline path/to/model.slx -o Model.lean
lake env lean Model.lean
```

See [`tools/casper-slx/README.md`](tools/casper-slx/README.md) for `inspect`, `netlist`, `--subsystem`, and workspace parameter flags.

## Layout

- [`CasperLean/Blocks/`](CasperLean/Blocks/) & [`CasperLean/Fixed/`](CasperLean/Fixed/) — block models, contract proofs, and native `Simulink` port interfaces (all 195 blocks)
- [`CasperLean/Core/`](CasperLean/Core/) — wire types (`WireType`), shared port/wiring interface (`Ports`, `Diagram`, `NetlistPorts`, `SysgenExt`), netlist, fixed-point, and stream semantics
- [`CasperLean/Simulink/`](CasperLean/Simulink/) — composed multi-block pipelines (`Spectrometer`, `Capture`) wired directly from native block ports
- [`CasperLean/FFT/`](CasperLean/FFT/) & [`CasperLean/Reorder/`](CasperLean/Reorder/) — FFT and reorder proofs
- [`tools/casper-slx/`](tools/casper-slx/) — deterministic Rust `.slx`-to-Lean 4 importer (all 195 blocks)
- [`tests/`](tests/) — standalone Lean client checks and axiom audits (`NativePortsAudit`, `SimulinkComposeClient`, `DiagramTest`)

## Block Libraries

| Library | Description | Blocks |
| --- | --- | ---: |
| `casper_library_ffts` | Streaming, biplex, direct, and wideband real FFTs | 10 |
| `casper_library_ffts_internal` | Internal FFT unscramblers, Hilbert, and spectrum mirroring | 5 |
| `casper_library_ffts_twiddle` | FFT twiddle-factor multiplication stages | 5 |
| `casper_library_ffts_twiddle_coeff_gen` | Twiddle coefficient ROM generator | 1 |
| `casper_library_pfbs` | Polyphase filter bank FIRs, taps, and coefficient generators | 14 |
| `casper_library_correlator` | FX correlator X-engine, CMACs, taps, and descramblers | 9 |
| `casper_library_accumulators` | BRAM and DSP48E vector accumulators | 5 |
| `casper_library_bus` | Vectorized bus arithmetic, logic, muxes, and banked RAMs | 17 |
| `casper_library_delays` | BRAM/SRL/SLR delays, fine/fractional delays, and sync delays | 21 |
| `casper_library_downconverter` | DDC oscillators, mixers, and decimating FIR filters | 16 |
| `casper_library_multipliers` | Complex multipliers (full-width, 4-bit, and DSP48E) | 10 |
| `casper_library_reorder` | Data reordering, double buffering, barrel shift, and transpose | 4 |
| `casper_library_flow_control` | Bus packing/unpacking, bit munging, and P2S conversion | 5 |
| `casper_library_communications` | Ethernet framing, packet buffering, and SPEAD pack/unpack | 5 |
| `casper_library_scopes` | Data capture and bitfield snapshot scopes | 2 |
| `casper_library_sources` | Tone, noise, PRNG, and correlation test sources | 6 |
| `casper_library_misc` | Conversions, edge detectors, counters, triggers, and arithmetic | 31 |
| `xps_library` | FPGA platforms, ADCs/DACs, Ethernet/GPIO I/O, and memory | 29 |
| **Total** | **18 CASPER libraries** | **195** |

## Blocks by Library

<details>
<summary><strong>casper_library_ffts</strong> — Streaming, biplex, direct, and wideband real FFTs (10 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `biplex_core` | Pipelined radix-2 biplex FFT core | [`BiplexCoreFamilyContract.lean`](CasperLean/Blocks/BiplexCoreFamilyContract.lean) | `Casper.Blocks.BiplexCoreFamily.family_contract` |
| `butterfly_direct` | Direct-form radix-2 FFT butterfly | [`ButterflyDirectFamilyContract.lean`](CasperLean/Blocks/ButterflyDirectFamilyContract.lean) | `Casper.ButterflyDirectFamily.family_contract` |
| `fft` | Streaming complex FFT (biplex + direct) | [`FftFamilyContract.lean`](CasperLean/Blocks/FftFamilyContract.lean) | `Casper.FftFamily.full_contract` |
| `fft_biplex` | Biplex pipelined complex FFT | [`FftBiplexFamilyContract.lean`](CasperLean/Blocks/FftBiplexFamilyContract.lean) | `Casper.Blocks.FftBiplexFamily.family_contract` |
| `fft_biplex_real_2x` | 2x-throughput real-input biplex FFT | [`FftBiplexReal2xContract.lean`](CasperLean/Blocks/FftBiplexReal2xContract.lean) | `Casper.FftBiplexReal2x.family_contract` |
| `fft_biplex_real_4x` | 4x-throughput real-input biplex FFT | [`FftBiplexReal4xContract.lean`](CasperLean/Blocks/FftBiplexReal4xContract.lean) | `Casper.Blocks.FftBiplexReal4x.complete_contract` |
| `fft_direct` | Fully parallel direct-form FFT | [`FftDirectFamilyContract.lean`](CasperLean/Blocks/FftDirectFamilyContract.lean) | `Casper.FftDirectFamily.family_contract` |
| `fft_stage_n` | Single radix-2 biplex FFT stage | [`FftStageNFamilyContract.lean`](CasperLean/Blocks/FftStageNFamilyContract.lean) | `Casper.Blocks.FftStageNFamily.family_contract` |
| `fft_unscrambler` | Bit-reversed FFT output unscrambler | [`FftUnscramblerFamily.lean`](CasperLean/Blocks/FftUnscramblerFamily.lean) | `Casper.FftUnscrambler.resolved_family_complete` |
| `fft_wideband_real` | Wideband multi-stream real-input FFT | [`FftWidebandRealContract.lean`](CasperLean/Blocks/FftWidebandRealContract.lean) | `Casper.FftWidebandReal.family_contract` |

</details>

<details>
<summary><strong>casper_library_ffts_internal</strong> — Internal FFT unscramblers, Hilbert, and spectrum mirroring (5 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `bi_real_unscr_2x` | 2x real biplex output unscrambler | [`BiRealUnscr2xContract.lean`](CasperLean/Blocks/BiRealUnscr2xContract.lean) | `Casper.BiRealUnscr2x.family_contract` |
| `bi_real_unscr_4x` | 4x real biplex output unscrambler | [`BiRealUnscr4xContract.lean`](CasperLean/Blocks/BiRealUnscr4xContract.lean) | `Casper.BiRealUnscr4x.complete_contract` |
| `biplex_cplx_unscrambler` | Complex biplex FFT output unscrambler | [`BiplexCplxUnscramblerFamilyStorageFrontend.lean`](CasperLean/Blocks/BiplexCplxUnscramblerFamilyStorageFrontend.lean) | `Casper.BiplexCplxUnscrambler.full_contract_with_storage` |
| `hilbert` | Conjugate-symmetry separator for dual real FFTs | [`HilbertFamilyContract.lean`](CasperLean/Blocks/HilbertFamilyContract.lean) | `Casper.Blocks.HilbertFamily.family_fixed_contract` |
| `mirror_spectrum` | Hermitian-mirror spectrum separator | [`MirrorSpectrumFullDrawing.lean`](CasperLean/Blocks/MirrorSpectrumFullDrawing.lean) | `CasperLean.MirrorSpectrumFull.complete_contract` |

</details>

<details>
<summary><strong>casper_library_ffts_twiddle</strong> — FFT twiddle-factor multiplication stages (5 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `twiddle_coeff_0` | Unity (W^0) twiddle butterfly stage | [`TwiddleCoeffZeroComplete.lean`](CasperLean/Blocks/TwiddleCoeffZeroComplete.lean) | `Casper.Blocks.TwiddleCoeffZero.complete_contract` |
| `twiddle_coeff_1` | Quarter-turn (W^1) twiddle butterfly stage | [`TwiddleCoeffOneContract.lean`](CasperLean/Blocks/TwiddleCoeffOneContract.lean) | `Casper.Blocks.TwiddleCoeffOne.relational_complete_contract` |
| `twiddle_general` | General complex twiddle butterfly stage | [`TwiddleGeneralFamilyContract.lean`](CasperLean/Blocks/TwiddleGeneralFamilyContract.lean) | `Casper.TwiddleGeneralFamily.family_contract` |
| `twiddle_pass_through` | Pass-through twiddle stage without multiply | [`TwiddlePassThroughContract.lean`](CasperLean/Blocks/TwiddlePassThroughContract.lean) | `Casper.Blocks.TwiddlePassThrough.regeneration_contract` |
| `twiddle_stage_2` | Radix-2 stage-2 trivial twiddle butterfly | [`TwiddleStageTwoCompleteCircuit.lean`](CasperLean/Blocks/TwiddleStageTwoCompleteCircuit.lean) | `Casper.TwiddleStage2.complete_contract` |

</details>

<details>
<summary><strong>casper_library_ffts_twiddle_coeff_gen</strong> — Twiddle coefficient ROM generator (1 block)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `coeff_gen` | Periodic twiddle-factor ROM generator | [`CoeffGenFamilyContract.lean`](CasperLean/Blocks/CoeffGenFamilyContract.lean) | `Casper.CoeffGenFamily.family_contract` |

</details>

<details>
<summary><strong>casper_library_pfbs</strong> — Polyphase filter bank FIRs, taps, and coefficient generators (14 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `first_tap` | First complex PFB FIR tap | [`FirstTapModel.lean`](CasperLean/Blocks/FirstTapModel.lean) | `Casper.FirstTap.complete_contract` |
| `first_tap_real` | First real-input PFB FIR tap | [`FirstTapRealModel.lean`](CasperLean/Blocks/FirstTapRealModel.lean) | `Casper.FirstTapReal.complete_contract` |
| `last_tap` | Final complex PFB FIR tap with adder | [`LastTap.lean`](CasperLean/Blocks/LastTap.lean) | `CasperLean.LastTap.full_contract` |
| `last_tap_async` | Final asynchronous complex PFB FIR tap | [`LastTapAsync.lean`](CasperLean/Blocks/LastTapAsync.lean) | `Casper.Blocks.LastTapAsync.stream_contract` |
| `last_tap_real` | Final real-input PFB FIR tap | [`LastTapReal.lean`](CasperLean/Blocks/LastTapReal.lean) | `CasperLean.LastTapReal.state_contract` |
| `pfb_coeff_gen` | Windowed sinc PFB coefficient generator | [`PfbCoeffGenBridge.lean`](CasperLean/Blocks/PfbCoeffGenBridge.lean) | `Casper.PfbCoeffGen.Mask.actions_complete` |
| `pfb_fir` | Complex polyphase filter bank FIR | [`PfbFir.lean`](CasperLean/Blocks/PfbFir.lean) | `Casper.PfbFir.complete_contract` |
| `pfb_fir_coeff_gen` | PFB FIR coefficient ROM generator | [`PfbFirCoeffGenSource.lean`](CasperLean/Blocks/PfbFirCoeffGenSource.lean) | `Casper.PfbFirCoeffGen.source_netlist_complete` |
| `pfb_fir_generic` | Generic configurable polyphase FIR filter | [`PfbFirGenericContract.lean`](CasperLean/Blocks/PfbFirGenericContract.lean) | `Casper.PfbFirGeneric.complete_contract` |
| `pfb_fir_real` | Real-input polyphase filter bank FIR | [`PfbFirReal.lean`](CasperLean/Blocks/PfbFirReal.lean) | `Casper.PfbFirReal.complete_contract` |
| `pfb_fir_taps` | Configurable PFB FIR tap chain | [`PfbFirTapsContract.lean`](CasperLean/Blocks/PfbFirTapsContract.lean) | `Casper.PfbFirTaps.complete_contract` |
| `tap` | Intermediate complex PFB FIR tap | [`Tap.lean`](CasperLean/Blocks/Tap.lean) | `CasperLean.Tap.complete_contract` |
| `tap_async` | Intermediate asynchronous complex PFB FIR tap | [`TapAsync.lean`](CasperLean/Blocks/TapAsync.lean) | `CasperLean.TapAsync.complete_contract` |
| `tap_real` | Intermediate real-input PFB FIR tap | [`TapRealModel.lean`](CasperLean/Blocks/TapRealModel.lean) | `Casper.TapReal.complete_contract` |

</details>

<details>
<summary><strong>casper_library_correlator</strong> — FX correlator X-engine, CMACs, taps, and descramblers (9 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `auto_tap` | Autocorrelation stage tap for X-engine | [`AutoTapComplete.lean`](CasperLean/Blocks/AutoTapComplete.lean) | `Casper.AutoTap.family_contract` |
| `baseline_tap` | Cross-correlation baseline tap for X-engine | [`BaselineTapContract.lean`](CasperLean/Blocks/BaselineTapContract.lean) | `CasperLean.BaselineTap.complete_contract` |
| `cmac` | Single-polarization complex multiply-accumulate | [`CmacComplete.lean`](CasperLean/Blocks/CmacComplete.lean) | `Casper.Cmac.family_contract` |
| `cross_multiplier` | 4-input dual-pol complex cross-multiplier | [`CrossMultiplierContract.lean`](CasperLean/Blocks/CrossMultiplierContract.lean) | `Casper.Blocks.CrossMultiplier.complete_contract` |
| `dual_pol_cmac` | Dual-polarization complex multiply-accumulate | [`DualPolCmacComplete.lean`](CasperLean/Blocks/DualPolCmacComplete.lean) | `Casper.DualPolCmac.family_contract` |
| `xeng` | Pipelined multi-antenna FX correlator X-engine | [`XengContract.lean`](CasperLean/Blocks/XengContract.lean) | `Casper.Xeng.family_contract` |
| `xeng_descramble` | X-engine visibility output descrambler | [`XengDescrambleContract.lean`](CasperLean/Blocks/XengDescrambleContract.lean) | `CasperLean.Blocks.XengDescramble.full_contract` |
| `xeng_descramble_4ant` | 4-antenna X-engine output descrambler | [`XengDescramble4AntRead.lean`](CasperLean/Blocks/XengDescramble4AntRead.lean) | `Casper.Blocks.XengDescramble4Ant.read_schedule_complete` |
| `xeng_tvg` | X-engine test vector generator | [`XengTvgProofs.lean`](CasperLean/Blocks/XengTvgProofs.lean) | `Casper.Blocks.XengTvg.full_contract` |

</details>

<details>
<summary><strong>casper_library_accumulators</strong> — BRAM and DSP48E vector accumulators (5 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `addr_bram_vacc` | Addressable BRAM vector accumulator | [`AddrBramVaccContract.lean`](CasperLean/Blocks/AddrBramVaccContract.lean) | `Casper.AddrBramVacc.run_complete` |
| `dsp48e_bram_vacc` | DSP48E-backed BRAM vector accumulator | [`Dsp48eBramVaccContract.lean`](CasperLean/Blocks/Dsp48eBramVaccContract.lean) | `Casper.Dsp48eBramVacc.family_contract` |
| `simple_bram_vacc` | Simple BRAM vector accumulator | [`SimpleBramVaccContract.lean`](CasperLean/Blocks/SimpleBramVaccContract.lean) | `Casper.SimpleBramVacc.complete_contract` |
| `vacc_async` | Asynchronous-valid vector accumulator | [`VaccAsyncContract.lean`](CasperLean/Blocks/VaccAsyncContract.lean) | `Casper.VaccAsync.complete_contract` |
| `vacc_tvg` | Vector accumulator test vector generator | [`VaccTvgProofs.lean`](CasperLean/Blocks/VaccTvgProofs.lean) | `Casper.VaccTvg.full_contract` |

</details>

<details>
<summary><strong>casper_library_bus</strong> — Vectorized bus arithmetic, logic, muxes, and banked RAMs (17 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `bus_accumulator` | Parallel multi-lane bus accumulator | [`BusAccumulatorComplete.lean`](CasperLean/Blocks/BusAccumulatorComplete.lean) | `Casper.BusAccumulator.complete_contract` |
| `bus_adder_tree` | Parallel multi-lane bus adder tree | [`BusAdderTreeContract.lean`](CasperLean/Blocks/BusAdderTreeContract.lean) | `Casper.BusAdderTree.family_contract` |
| `bus_addsub` | Parallel multi-lane bus adder/subtractor | [`BusAddsubFamilyTheorems.lean`](CasperLean/Blocks/BusAddsubFamilyTheorems.lean) | `Casper.BusAddsubFamily.generated_circuit_contract` |
| `bus_constant` | Packed multi-lane bus constant source | [`BusConstantComplete.lean`](CasperLean/Blocks/BusConstantComplete.lean) | `Casper.Blocks.busConstant_complete` |
| `bus_convert` | Parallel multi-lane fixed-point converter | [`BusConvertContract.lean`](CasperLean/Blocks/BusConvertContract.lean) | `Casper.BusConvertFamily.family_contract` |
| `bus_delay` | Parallel multi-lane bus delay | [`Contract.lean`](CasperLean/Fixed/BusDelay/Contract.lean) | `Casper.Fixed.BusDelay.complete` |
| `bus_dual_port_ram` | Banked dual-port bus RAM | [`BusDualPortRamContract.lean`](CasperLean/Blocks/BusDualPortRamContract.lean) | `Casper.BusDualPortRam.complete_family_contract` |
| `bus_logical` | Parallel multi-lane bitwise logical operator | [`BusLogicalCircuit.lean`](CasperLean/Blocks/BusLogicalCircuit.lean) | `Casper.BusLogical.complete_contract` |
| `bus_maddsub` | Parallel multi-lane bus multiply-add/sub | [`BusMaddsubSemantics.lean`](CasperLean/Blocks/BusMaddsubSemantics.lean) | `Casper.BusMaddsub.family_contract` |
| `bus_mult` | Parallel multi-lane bus multiplier | [`BusMultFamilySemantics.lean`](CasperLean/Blocks/BusMultFamilySemantics.lean) | `Casper.BusMultFamily.family_contract` |
| `bus_mux` | Parallel multi-lane bus multiplexer | [`Contract.lean`](CasperLean/Fixed/BusMux/Contract.lean) | `Casper.Fixed.BusMux.complete` |
| `bus_negate` | Parallel multi-lane bus negation | [`BusNegateFullContract.lean`](CasperLean/Blocks/BusNegateFullContract.lean) | `Casper.BusNegateFull.complete_contract` |
| `bus_register` | Parallel multi-lane enabled/reset register | [`BusRegisterProperties.lean`](CasperLean/Blocks/BusRegisterProperties.lean) | `Casper.Blocks.BusRegister.resolved_contract` |
| `bus_relational` | Parallel multi-lane bus comparator | [`Contract.lean`](CasperLean/Fixed/BusRelational/Contract.lean) | `Casper.Fixed.BusRelational.complete` |
| `bus_replicate` | Single signal replicated across bus lanes | [`Contract.lean`](CasperLean/Blocks/BusReplicateResolved/Contract.lean) | `Casper.Blocks.BusReplicateResolved.initialize_complete` |
| `bus_scale` | Parallel multi-lane power-of-two scaler | [`Contract.lean`](CasperLean/Fixed/BusScale/Contract.lean) | `Casper.Fixed.BusScale.complete` |
| `bus_single_port_ram` | Banked single-port bus RAM | [`BusSinglePortRamFamilyLogicalSpec.lean`](CasperLean/Blocks/BusSinglePortRamFamilyLogicalSpec.lean) | `Casper.BusSinglePortRamFamily.complete_family_contract` |

</details>

<details>
<summary><strong>casper_library_delays</strong> — BRAM/SRL/SLR delays, fine/fractional delays, and sync delays (21 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `datatype_conv_cos` | Fixed-point cosine converter for fringe stopping | [`DatatypeConvCosContract.lean`](CasperLean/Blocks/DatatypeConvCosContract.lean) | `Casper.DatatypeConvCos.family_contract` |
| `datatype_conv_sine` | Fixed-point sine converter for fringe stopping | [`DatatypeConvSineProofs.lean`](CasperLean/Blocks/DatatypeConvSineProofs.lean) | `Casper.DatatypeConvSine.run_contract` |
| `delay_bram` | Fixed-length BRAM sample delay | [`DelayBramFamilyContract.lean`](CasperLean/Blocks/DelayBramFamilyContract.lean) | `Casper.DelayBram.complete_contract` |
| `delay_bram_en_plus` | Enabled BRAM delay with valid handshaking | [`DelayBramEnPlusCompleteRun.lean`](CasperLean/Blocks/DelayBramEnPlusCompleteRun.lean) | `Casper.Blocks.DelayBramEnPlusComplete.run_contract` |
| `delay_bram_prog` | Programmable-length BRAM delay | [`DelayBramProgWitnesses.lean`](CasperLean/Blocks/DelayBramProgWitnesses.lean) | `Casper.DelayBramProg.complete_contract` |
| `delay_bram_prog_dp` | Dual-port programmable BRAM delay | [`DelayBramProgDpProofs.lean`](CasperLean/Blocks/DelayBramProgDpProofs.lean) | `CasperLean.DelayBramProgDp.family_contract` |
| `delay_complex` | Complex-valued fixed sample delay | [`Contract.lean`](CasperLean/Fixed/DelayComplex/Contract.lean) | `Casper.Fixed.DelayComplex.complete` |
| `delay_slr` | Shift-register-LUT fixed sample delay (SLR) | [`DelaySlrStructure.lean`](CasperLean/Blocks/DelaySlrStructure.lean) | `Casper.Blocks.delaySlrFull_child_contract` |
| `delay_srl` | Shift-register-LUT fixed sample delay (SRL) | [`DelaySrlProperties.lean`](CasperLean/Blocks/DelaySrlProperties.lean) | `Casper.Blocks.DelaySrl.async_event_contract` |
| `delay_tree` | Balanced fan-out delay tree | [`DelayTreeResolvedFamily.lean`](CasperLean/Blocks/DelayTreeResolvedFamily.lean) | `Casper.Blocks.DelayTree.Resolved.family_contract` |
| `delay_wideband_prog` | Wideband multi-stream programmable delay | [`DelayWidebandProgProofs.lean`](CasperLean/Blocks/DelayWidebandProgProofs.lean) | `Casper.DelayWidebandProg.full_contract` |
| `fine_del_sub_blk` | Fine fractional-sample delay sub-block | [`FineDelSubBlkContract.lean`](CasperLean/Blocks/FineDelSubBlkContract.lean) | `Casper.Blocks.FineDelSubBlk.full_contract` |
| `finedelay_fstop_prog` | Programmable fine delay and fringe stopper | [`FineDelayFstopProgContract.lean`](CasperLean/Blocks/FineDelayFstopProgContract.lean) | `Casper.Blocks.FineDelayFstopProg.family_contract` |
| `finedelay_fstop_prog_cordic` | CORDIC-based fine delay and fringe stopper | [`FineDelayFstopProgCordicContract.lean`](CasperLean/Blocks/FineDelayFstopProgCordicContract.lean) | `Casper.Blocks.FineDelayFstopProgCordic.complete_contract` |
| `fringe_sub_blk` | Fringe-rotation phase multiplier sub-block | [`FringeSubBlkComplete.lean`](CasperLean/Blocks/FringeSubBlkComplete.lean) | `Casper.FringeSubBlk.complete_contract` |
| `partial_delay_prog` | Programmable fractional-sample FIR delay | [`PartialDelayProgProofs.lean`](CasperLean/Blocks/PartialDelayProgProofs.lean) | `CasperLean.PartialDelayProg.complete_contract` |
| `pipeline` | Configurable register pipeline delay | [`Timing.lean`](CasperLean/Fixed/Pipeline/Timing.lean) | `Casper.Fixed.Pipeline.complete_contract` |
| `sync_delay` | Synchronization pulse delay | [`History.lean`](CasperLean/Fixed/SyncDelay/History.lean) | `Casper.Fixed.SyncDelay.complete_contract` |
| `sync_delay_en` | Enabled synchronization pulse delay | [`Timing.lean`](CasperLean/Fixed/SyncDelayEn/Timing.lean) | `Casper.Fixed.SyncDelayEn.complete_contract` |
| `sync_delay_prog` | Programmable synchronization pulse delay | [`SyncDelayProgCompleteCore.lean`](CasperLean/Blocks/SyncDelayProgCompleteCore.lean) | `Casper.Blocks.syncDelayProg_out_complete` |
| `window_delay` | Fixed window alignment delay | [`WindowDelayContract.lean`](CasperLean/Blocks/WindowDelayContract.lean) | `Casper.WindowDelay.run_complete` |

</details>

<details>
<summary><strong>casper_library_downconverter</strong> — DDC oscillators, mixers, and decimating FIR filters (16 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `cosin` | ROM-based cosine/sine lookup oscillator | [`CosinFamilyResolved.lean`](CasperLean/Blocks/CosinFamilyResolved.lean) | `Casper.Blocks.CosinFamily.resolved_run_contract` |
| `dds` | Direct digital synthesizer (multi-stream LO) | [`DdsContract.lean`](CasperLean/Blocks/DdsContract.lean) | `Casper.Dds.complete_contract` |
| `dec_fir` | Decimating FIR low-pass filter | [`DecFirContract.lean`](CasperLean/Blocks/DecFirContract.lean) | `Casper.DecFir.callback_lifecycle` |
| `dec_fir_async` | Asynchronous decimating FIR filter | [`DecFirAsync.lean`](CasperLean/Blocks/DecFirAsync.lean) | `CasperLean.DecFirAsync.complete_family_contract` |
| `feedback_osc` | Recursive feedback quadrature oscillator | [`FeedbackOscFamily.lean`](CasperLean/Blocks/FeedbackOscFamily.lean) | `Casper.FeedbackOsc.resolved_family_complete` |
| `fir_col` | Parallel FIR filter tap column | [`FirColContract.lean`](CasperLean/Blocks/FirColContract.lean) | `Casper.FirCol.resolved_contract` |
| `fir_col_async` | Asynchronous FIR filter tap column | [`FirColAsyncProperties.lean`](CasperLean/Blocks/FirColAsyncProperties.lean) | `CasperLean.FirColAsync.family_contract` |
| `fir_dbl_col` | Symmetric dual-tap FIR filter column | [`FirDblColContract.lean`](CasperLean/Blocks/FirDblColContract.lean) | `Casper.FirDblCol.complete_contract` |
| `fir_dbl_tap` | Symmetric folded dual FIR tap | [`FirDblTap.lean`](CasperLean/Blocks/FirDblTap.lean) | `Casper.FirDblTap.complete_contract` |
| `fir_tap` | Single multiply-accumulate FIR tap | [`FirTapContract.lean`](CasperLean/Blocks/FirTapContract.lean) | `Casper.FirTap.resolved_contract` |
| `fir_tap_async` | Asynchronous FIR tap | [`FirTapAsyncProperties.lean`](CasperLean/Blocks/FirTapAsyncProperties.lean) | `CasperLean.FirTapAsync.runFamily_contract` |
| `lo_const` | Constant-phase local oscillator | [`LoConstContract.lean`](CasperLean/Blocks/LoConstContract.lean) | `Casper.LoConst.full_contract` |
| `lo_osc` | Lookup-table local oscillator | [`LoOscContract.lean`](CasperLean/Blocks/LoOscContract.lean) | `Casper.Blocks.LoOscFamily.complete_contract` |
| `mixer` | Multi-stream real-to-complex digital mixer | [`MixerContract.lean`](CasperLean/Blocks/MixerContract.lean) | `Casper.Mixer.complete_contract` |
| `rcmult` | Real-by-complex multiplier for downconversion | [`RcmultStructure.lean`](CasperLean/Blocks/RcmultStructure.lean) | `Casper.Rcmult.child_contract` |
| `sincos` | ROM-based sine/cosine generator | [`SincosContract.lean`](CasperLean/Blocks/SincosContract.lean) | `Casper.Blocks.SincosFamily.run_eq_specRun` |

</details>

<details>
<summary><strong>casper_library_multipliers</strong> — Complex multipliers (full-width, 4-bit, and DSP48E) (10 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `cmult` | General complex multiplier | [`CmultFamilyProperties.lean`](CasperLean/Blocks/CmultFamilyProperties.lean) | `Casper.CmultFamily.family_contract` |
| `cmult_4bit_br` | 4-bit BRAM-table complex multiplier | [`Cmult4bitBrContract.lean`](CasperLean/Blocks/Cmult4bitBrContract.lean) | `Casper.Cmult4bitBr.complete_contract` |
| `cmult_4bit_br_conj` | 4-bit BRAM-table conjugate complex multiplier | [`Cmult4bitBrConjContract.lean`](CasperLean/Blocks/Cmult4bitBrConjContract.lean) | `CasperLean.Cmult4bitBrConj.complete_contract` |
| `cmult_4bit_em` | 4-bit embedded-DSP complex multiplier | [`Cmult4BitEmModel.lean`](CasperLean/Blocks/Cmult4BitEmModel.lean) | `Casper.Blocks.Cmult4BitEm.complete_contract` |
| `cmult_4bit_em_conj` | 4-bit embedded-DSP conjugate complex multiplier | [`Cmult4bitEmConjContract.lean`](CasperLean/Blocks/Cmult4bitEmConjContract.lean) | `Casper.Cmult4bitEmConj.complete_contract` |
| `cmult_4bit_hdl` | 4-bit HDL complex multiplier | [`Cmult4BitHdlModel.lean`](CasperLean/Blocks/Cmult4BitHdlModel.lean) | `Casper.Blocks.Cmult4BitHdl.complete_contract` |
| `cmult_4bit_hdl_conj` | 4-bit HDL conjugate complex multiplier | [`Cmult4BitHdlConjModel.lean`](CasperLean/Blocks/Cmult4BitHdlConjModel.lean) | `Casper.Blocks.Cmult4BitHdlConj.complete_contract` |
| `cmult_4bit_sl` | 4-bit slice-LUT complex multiplier | [`Cmult4bitSlProofs.lean`](CasperLean/Blocks/Cmult4bitSlProofs.lean) | `Casper.Cmult4bitSl.execute_contract` |
| `cmult_4bit_sl_conj` | 4-bit slice-LUT conjugate complex multiplier | [`Cmult4bitSlConjProofs.lean`](CasperLean/Blocks/Cmult4bitSlConjProofs.lean) | `Casper.Cmult4bitSlConj.run_contract` |
| `cmult_dsp48e` | DSP48E complex multiplier | [`CmultDsp48eProofs.lean`](CasperLean/Blocks/CmultDsp48eProofs.lean) | `Casper.CmultDsp48e.run_contract` |

</details>

<details>
<summary><strong>casper_library_reorder</strong> — Data reordering, double buffering, barrel shift, and transpose (4 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `barrel_switcher` | Cyclic multi-port barrel shifter | [`BarrelSwitcherContract.lean`](CasperLean/Blocks/BarrelSwitcherContract.lean) | `Casper.Blocks.BarrelSwitcher.full_contract` |
| `dbl_buffer` | Ping-pong double-buffered memory | [`DblBufferComplete.lean`](CasperLean/Blocks/DblBufferComplete.lean) | `Casper.DblBuffer.resolved_family_complete` |
| `reorder` | Arbitrary-permutation streaming data reorder | [`ReorderFamilyContract.lean`](CasperLean/Blocks/ReorderFamilyContract.lean) | `Casper.ReorderFamily.circuit_refines_source` |
| `square_transposer` | Square matrix streaming transposer | [`SquareTransposerComplete.lean`](CasperLean/Blocks/SquareTransposerComplete.lean) | `Casper.Blocks.SquareTransposer.family_contract` |

</details>

<details>
<summary><strong>casper_library_flow_control</strong> — Bus packing/unpacking, bit munging, and P2S conversion (5 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `bus_create` | Concatenate scalar lanes into packed bus | [`Contract.lean`](CasperLean/Fixed/BusCreate/Contract.lean) | `Casper.Fixed.BusCreate.complete` |
| `bus_expand` | Split packed bus into scalar lanes | [`Contract.lean`](CasperLean/Fixed/BusExpand/Contract.lean) | `Casper.Fixed.BusExpand.complete` |
| `munge` | Bit-field slicing and reordering block | [`MungeProperties.lean`](CasperLean/Blocks/MungeProperties.lean) | `Casper.Munge.full_contract` |
| `parallel_to_serial_converter` | Parallel-to-serial stream converter | [`ParallelToSerialConverterStructure.lean`](CasperLean/Blocks/ParallelToSerialConverterStructure.lean) | `Casper.ParallelToSerial.generated_complete` |
| `shifter_unit` | Configurable word barrel/bit shifter | [`ShifterUnitRun.lean`](CasperLean/Blocks/ShifterUnitRun.lean) | `Casper.Blocks.ShifterUnit.run_eq_contract` |

</details>

<details>
<summary><strong>casper_library_communications</strong> — Ethernet framing, packet buffering, and SPEAD pack/unpack (5 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `frame_len_checker` | Packet frame-length validator | [`FrameLenCheckerComplete.lean`](CasperLean/Blocks/FrameLenCheckerComplete.lean) | `Casper.Blocks.FrameLenChecker.complete_contract` |
| `gbe_mux` | Ethernet packet-stream multiplexer | [`GbeMuxComplete.lean`](CasperLean/Blocks/GbeMuxComplete.lean) | `Casper.GbeMux.complete_contract` |
| `pkt_buf` | Packet frame buffer with drop/commit | [`PktBufDelivery.lean`](CasperLean/Blocks/PktBufDelivery.lean) | `Casper.PktBuf.Delivery.complete_contract` |
| `spead_pack` | SPEAD protocol packetizer | [`SpeadPackProofs.lean`](CasperLean/Blocks/SpeadPackProofs.lean) | `Casper.SpeadPack.full_contract` |
| `spead_unpack` | SPEAD protocol depacketizer | [`SpeadUnpackContract.lean`](CasperLean/Blocks/SpeadUnpackContract.lean) | `Casper.Blocks.SpeadUnpack.complete_contract` |

</details>

<details>
<summary><strong>casper_library_scopes</strong> — Data capture and bitfield snapshot scopes (2 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `bitfield_snapshot` | Bitfield-formatted BRAM capture snapshot | [`BitfieldSnapshotContract.lean`](CasperLean/Blocks/BitfieldSnapshotContract.lean) | `Casper.Blocks.BitfieldSnapshot.full_contract` |
| `snapshot` | Triggered BRAM/DRAM signal capture snapshot | [`SnapshotFamilyContract.lean`](CasperLean/Blocks/SnapshotFamilyContract.lean) | `Casper.Blocks.SnapshotFamily.full_contract` |

</details>

<details>
<summary><strong>casper_library_sources</strong> — Tone, noise, PRNG, and correlation test sources (6 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `correlation_control_block` | Correlated-noise mixing control block | [`CorrelationControlBlockContract.lean`](CasperLean/Blocks/CorrelationControlBlockContract.lean) | `CasperLean.CorrelationControlBlock.complete_contract` |
| `gaussian_random_number_generator` | Gaussian pseudo-random noise generator | [`GaussianRandomNumberGeneratorContract.lean`](CasperLean/Blocks/GaussianRandomNumberGeneratorContract.lean) | `Casper.GaussianRandomNumberGenerator.complete_contract` |
| `pure_tone_gen` | Phase-stepped pure-tone test generator | [`PureToneGen.lean`](CasperLean/Blocks/PureToneGen.lean) | `CasperLean.PureToneGen.source_sample_contract` |
| `tt800_uprng` | TT800 uniform pseudo-random number generator | [`Tt800UprngContract.lean`](CasperLean/Blocks/Tt800UprngContract.lean) | `Casper.Blocks.Tt800Uprng.complete_contract` |
| `u2n` | Uniform-to-normal distribution converter | [`U2nContract.lean`](CasperLean/Blocks/U2nContract.lean) | `Casper.U2n.complete_contract` |
| `white_gaussian_noise` | White Gaussian noise source | [`WhiteGaussianNoiseContract.lean`](CasperLean/Blocks/WhiteGaussianNoiseContract.lean) | `Casper.WhiteGaussianNoise.complete_contract` |

</details>

<details>
<summary><strong>casper_library_misc</strong> — Conversions, edge detectors, counters, triggers, and arithmetic (31 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `adder_tree` | Pipelined binary adder tree | [`AdderTreeFloat.lean`](CasperLean/Blocks/AdderTreeFloat.lean) | `Casper.Blocks.AdderTreeFamily.floating_full_family_contract` |
| `armed_trigger` | One-shot armable trigger | [`ArmedTriggerProofs.lean`](CasperLean/Blocks/ArmedTriggerProofs.lean) | `Casper.Blocks.ArmedTrigger.family_contract` |
| `bit_reverse` | Bit-order reversal block | [`BitReverseComplete.lean`](CasperLean/Blocks/BitReverseComplete.lean) | `Casper.Blocks.bitReverse_complete` |
| `c_to_ri` | Complex word to real/imaginary splitter | [`CToRiComplete.lean`](CasperLean/Blocks/CToRiComplete.lean) | `Casper.Blocks.cToRi_complete` |
| `caddsub_dsp48e` | DSP48E complex adder/subtractor | [`CaddsubDsp48eContract.lean`](CasperLean/Blocks/CaddsubDsp48eContract.lean) | `Casper.CaddsubDsp48e.resolved_contract` |
| `casper_test` | CASPER library test utility block | [`CasperTestContract.lean`](CasperLean/Blocks/CasperTestContract.lean) | `CasperLean.Blocks.CasperTest.family_contract` |
| `complex_addsub` | Complex adder/subtractor | [`ComplexAddSubHistory.lean`](CasperLean/Blocks/ComplexAddSubHistory.lean) | `Casper.ComplexAddSub.run_contract` |
| `complex_conj` | Complex conjugate | [`ComplexConjFullContract.lean`](CasperLean/Blocks/ComplexConjFullContract.lean) | `CasperLean.ComplexConjFull.complete_contract` |
| `complex_convert` | Complex fixed-point precision converter | [`ComplexConvertContract.lean`](CasperLean/Blocks/ComplexConvertContract.lean) | `Casper.ComplexConvert.family_contract` |
| `conv` | Scalar fixed-point quantization/overflow converter | [`ConvProofs.lean`](CasperLean/Blocks/ConvProofs.lean) | `Casper.Blocks.Conv.run_contract` |
| `convert` | Configurable fixed-point converter with rounding | [`ConvertFamilyProofs.lean`](CasperLean/Contracts/ConvertFamilyProofs.lean) | `Casper.Convert.Family.contract` |
| `convert_of` | Fixed-point converter with overflow flag | [`ConvertOfContract.lean`](CasperLean/Blocks/ConvertOfContract.lean) | `Casper.ConvertOfFamily.resolved_contract` |
| `edge` | Rising/falling edge detector | [`EdgeContract.lean`](CasperLean/Blocks/EdgeContract.lean) | `Casper.Blocks.edge_out_complete` |
| `edge_detect` | Configurable rising/falling/both edge detector | [`EdgeDetectComplete.lean`](CasperLean/Blocks/EdgeDetectComplete.lean) | `Casper.Blocks.edgeDetect_word_complete` |
| `freeze_cntr` | Saturating freeze counter | [`FreezeCounterEval.lean`](CasperLean/Blocks/FreezeCounterEval.lean) | `Casper.Blocks.FreezeCounter.resolve_complete` |
| `info_block` | Design metadata comment/info block | [`InfoBlockContract.lean`](CasperLean/Blocks/InfoBlockContract.lean) | `Casper.InfoBlock.editor_complete` |
| `negedge` | Falling-edge pulse detector | [`NegedgeComplete.lean`](CasperLean/Blocks/NegedgeComplete.lean) | `Casper.Blocks.Negedge.out_complete` |
| `negedge_delay` | Falling-edge pulse extender/delay | [`NegedgeDelayProofs.lean`](CasperLean/Blocks/NegedgeDelayProofs.lean) | `Casper.Blocks.NegedgeDelay.family_contract` |
| `of1` | Overflow detection wrapper block | [`Of1Contract.lean`](CasperLean/Blocks/Of1Contract.lean) | `CasperLean.Of1.runEvent_contract` |
| `polynomial` | Horner-scheme polynomial evaluator | [`PolynomialSemantics.lean`](CasperLean/Blocks/PolynomialSemantics.lean) | `Casper.Polynomial.run_contract` |
| `posedge` | Rising-edge pulse detector | [`PosedgeValues.lean`](CasperLean/Blocks/PosedgeValues.lean) | `Casper.Blocks.posedge_word_complete` |
| `power` | Complex magnitude-squared (I^2 + Q^2) | [`PowerFamilyOptional.lean`](CasperLean/Blocks/PowerFamilyOptional.lean) | `Casper.Blocks.PowerFamily.run_optional_contract` |
| `power_dsp48e` | DSP48E complex magnitude-squared block | [`PowerDsp48eContract.lean`](CasperLean/Blocks/PowerDsp48eContract.lean) | `Casper.PowerDsp48e.delivery` |
| `pulse_ext` | Minimum-width pulse extender | [`PulseExtComplete.lean`](CasperLean/Blocks/PulseExtComplete.lean) | `Casper.Blocks.pulseExt_complete` |
| `rcs` | Revision-control metadata register block | [`RcsContract.lean`](CasperLean/Blocks/RcsContract.lean) | `Casper.Rcs.complete_contract` |
| `ri_to_c` | Real/imaginary to packed complex combiner | [`RiToCComplete.lean`](CasperLean/Blocks/RiToCComplete.lean) | `Casper.Blocks.riToC_complete` |
| `sample_and_hold` | Triggered sample-and-hold register | [`SampleAndHoldEval.lean`](CasperLean/Blocks/SampleAndHoldEval.lean) | `Casper.SampleAndHold.family_contract` |
| `spect_power` | Dual-pol auto/cross spectral power calculator | [`SpectPower.lean`](CasperLean/Blocks/SpectPower.lean) | `Casper.SpectPower.resolved_family_complete` |
| `stopwatch` | Start/stop cycle counter stopwatch | [`StopwatchEval.lean`](CasperLean/Blocks/StopwatchEval.lean) | `Casper.Blocks.Stopwatch.family_contract` |
| `sync_gen` | Periodic synchronization pulse generator | [`SyncGenComplete.lean`](CasperLean/Blocks/SyncGenComplete.lean) | `Casper.Blocks.SyncGen.main_complete` |
| `triggered_counter` | Trigger-initiated bounded counter | [`TriggeredCounter.lean`](CasperLean/Blocks/TriggeredCounter.lean) | `Casper.Blocks.TriggeredCounter.run_contract` |

</details>

<details>
<summary><strong>xps_library</strong> — FPGA platforms, ADCs/DACs, Ethernet/GPIO I/O, and memory (29 blocks)</summary>

| Block | Description | Lean File | Principal Theorem |
| --- | --- | --- | --- |
| `adc_sim` | Simulated multi-stream ADC source | [`AdcSimContract.lean`](CasperLean/Blocks/AdcSimContract.lean) | `Casper.Blocks.AdcSim.family_contract` |
| `dcp` | Vivado design checkpoint (DCP) blackbox wrapper | [`DcpProofs.lean`](CasperLean/Blocks/DcpProofs.lean) | `Casper.Blocks.Dcp.family_contract` |
| `ddr4` | External DDR4 memory controller interface | [`Ddr4Contract.lean`](CasperLean/Blocks/Ddr4Contract.lean) | `Casper.Blocks.Ddr4.family_contract` |
| `exception_constraint` | Timing exception constraint marker | [`ExceptionConstraintProofs.lean`](CasperLean/Blocks/ExceptionConstraintProofs.lean) | `Casper.Blocks.ExceptionConstraint.complete_contract` |
| `forty_gbe` | 40 Gigabit Ethernet MAC/UDP interface | [`FortyGbeComplete.lean`](CasperLean/Blocks/FortyGbeComplete.lean) | `Casper.Blocks.FortyGbe.family_contract` |
| `generic_adc` | Generic parallel ADC yellow block | [`GenericAdcContract.lean`](CasperLean/Blocks/GenericAdcContract.lean) | `Casper.Blocks.GenericAdc.family_contract` |
| `gpio` | Unidirectional FPGA GPIO interface | [`GpioContract.lean`](CasperLean/Blocks/GpioContract.lean) | `Casper.Blocks.Gpio.family_contract` |
| `gpio_bidir` | Bidirectional FPGA GPIO interface | [`GpioBidirContract.lean`](CasperLean/Blocks/GpioBidirContract.lean) | `Casper.GpioBidir.run_contract` |
| `i2c_interface` | I2C peripheral bus interface | [`I2cInterfaceContract.lean`](CasperLean/Blocks/I2cInterfaceContract.lean) | `Casper.Blocks.I2cInterface.complete_contract` |
| `ip` | Vivado IP catalog core wrapper | [`IpProofs.lean`](CasperLean/Blocks/IpProofs.lean) | `Casper.Blocks.Ip.full_family_contract` |
| `of_detect_bus` | Multi-lane ADC overflow detector | [`OfDetectBusSource.lean`](CasperLean/Blocks/OfDetectBusSource.lean) | `CasperLean.OfDetectBus.supported_family_contract` |
| `one_gbe` | 1 Gigabit Ethernet MAC/UDP interface | [`OneGbeProofs.lean`](CasperLean/Blocks/OneGbeProofs.lean) | `Casper.OneGbe.full_contract` |
| `onehundred_gbe` | 100 Gigabit Ethernet MAC/UDP interface | [`OneHundredGbeDebug.lean`](CasperLean/Blocks/OneHundredGbeDebug.lean) | `Casper.OneHundredGbe.debugBuild_complete` |
| `raw_axi_register` | Raw AXI4-Lite memory-mapped register | [`RawAxiRegisterContract.lean`](CasperLean/Blocks/RawAxiRegisterContract.lean) | `Casper.Blocks.RawAxiRegister.configured_family_contract` |
| `red_pitaya_adc` | Red Pitaya dual-channel ADC interface | [`RedPitayaAdcProofs.lean`](CasperLean/Blocks/RedPitayaAdcProofs.lean) | `Casper.RedPitayaAdc.complete_contract` |
| `red_pitaya_dac` | Red Pitaya dual-channel DAC interface | [`RedPitayaDacContract.lean`](CasperLean/Blocks/RedPitayaDacContract.lean) | `CasperLean.RedPitayaDac.runStream_contract` |
| `rfdc` | Xilinx RFSoC RF Data Converter (RFDC) wrapper | [`RfdcPlanner.lean`](CasperLean/Blocks/RfdcPlanner.lean) | `Casper.Blocks.Rfdc.resolved_contract` |
| `shared_bram` | CPU/FPGA shared dual-port BRAM | [`SharedBram.lean`](CasperLean/Blocks/SharedBram.lean) | `Casper.SharedBram.complete_contract` |
| `snap_adc` | SNAP board HMCAD1511 ADC interface | [`SnapAdcChecked.lean`](CasperLean/Blocks/SnapAdcChecked.lean) | `Casper.Blocks.SnapAdc.fixed_scheduled_complete_contract` |
| `software_register` | CPU-accessible memory-mapped register | [`SoftwareRegisterContract.lean`](CasperLean/Blocks/SoftwareRegisterContract.lean) | `Casper.SoftwareRegister.complete_contract` |
| `ten_gbe` | 10 Gigabit Ethernet MAC/UDP interface | [`TenGbeContract.lean`](CasperLean/Blocks/TenGbeContract.lean) | `Casper.Blocks.TenGbe.family_contract` |
| `vla_dts` | VLA Digital Transmission System receiver | [`VlaDtsContract.lean`](CasperLean/Blocks/VlaDtsContract.lean) | `Casper.Blocks.VlaDts.family_contract` |
| `xaui` | 10 GbE XAUI link interface | [`XauiNames.lean`](CasperLean/Blocks/XauiNames.lean) | `CasperLean.Blocks.Xaui.callback_source_complete` |
| `xil_device` | Xilinx AXI/bus device interface | [`XilDeviceContract.lean`](CasperLean/Blocks/XilDeviceContract.lean) | `Casper.Blocks.XilDevice.family_contract` |
| `xps_adc_conv` | ADC sample fixed-point converter | [`XpsAdcConvContract.lean`](CasperLean/Blocks/XpsAdcConvContract.lean) | `CasperLean.XpsAdcConv.full_contract` |
| `xps_adc_of1` | ADC single-lane overflow detector | [`XpsAdcOf1Contract.lean`](CasperLean/Blocks/XpsAdcOf1Contract.lean) | `CasperLean.XpsAdcOf1.runEvent_contract` |
| `xps_red_pitaya` | Red Pitaya board platform block | [`XpsRedPitayaContract.lean`](CasperLean/Blocks/XpsRedPitayaContract.lean) | `CasperLean.XpsRedPitaya.complete_contract` |
| `xps_rfsoc` | RFSoC board platform block | [`XpsRfsocJasper.lean`](CasperLean/Blocks/XpsRfsocJasper.lean) | `Casper.Blocks.XpsRfsoc.Jasper.family_contract` |
| `xps_snap` | SNAP board platform block | [`XpsSnapContract.lean`](CasperLean/Blocks/XpsSnapContract.lean) | `Casper.Blocks.XpsSnap.complete_contract` |

</details>
