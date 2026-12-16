//! Registry transcribed from README.md and the corresponding Lean namespaces.
use serde::Serialize;

#[derive(Debug, Serialize)]
pub struct Entry {
    pub family: &'static str,
    pub library: &'static str,
    pub lean_module: &'static str,
    pub simulink_ns: &'static str,
    pub principal_theorem: &'static str,
    pub kind: &'static str,
}

macro_rules! entry {
    ($family:literal, $lib:literal, $module:literal, $ns:literal, $theorem:literal, $kind:literal) => {
        Entry {
            family: $family,
            library: $lib,
            lean_module: concat!("CasperLean.", $module),
            simulink_ns: concat!($ns, ".Simulink"),
            principal_theorem: $theorem,
            kind: $kind,
        }
    };
}

#[rustfmt::skip]
pub static CATALOG: &[Entry] = &[
    entry!("biplex_core", "casper_library_ffts", "Blocks.BiplexCoreFamilyContract", "Casper.Blocks.BiplexCoreFamily", "Casper.Blocks.BiplexCoreFamily.family_contract", "stream"),
    entry!("butterfly_direct", "casper_library_ffts", "Blocks.ButterflyDirectFamilyContract", "Casper.ButterflyDirectFamily", "Casper.ButterflyDirectFamily.family_contract", "stream"),
    entry!("fft", "casper_library_ffts", "Blocks.FftFamilyContract", "Casper.FftFamily", "Casper.FftFamily.full_contract", "stream"),
    entry!("fft_biplex", "casper_library_ffts", "Blocks.FftBiplexFamilyContract", "Casper.Blocks.FftBiplexFamily", "Casper.Blocks.FftBiplexFamily.family_contract", "stream"),
    entry!("fft_biplex_real_2x", "casper_library_ffts", "Blocks.FftBiplexReal2xContract", "Casper.FftBiplexReal2x", "Casper.FftBiplexReal2x.family_contract", "stream"),
    entry!("fft_biplex_real_4x", "casper_library_ffts", "Blocks.FftBiplexReal4xContract", "Casper.Blocks.FftBiplexReal4x", "Casper.Blocks.FftBiplexReal4x.complete_contract", "stream"),
    entry!("fft_direct", "casper_library_ffts", "Blocks.FftDirectFamilyContract", "Casper.FftDirectFamily", "Casper.FftDirectFamily.family_contract", "stream"),
    entry!("fft_stage_n", "casper_library_ffts", "Blocks.FftStageNFamilyContract", "Casper.Blocks.FftStageNFamily", "Casper.Blocks.FftStageNFamily.family_contract", "stream"),
    entry!("fft_unscrambler", "casper_library_ffts", "Blocks.FftUnscramblerFamily", "Casper.FftUnscrambler", "Casper.FftUnscrambler.resolved_family_complete", "stream"),
    entry!("fft_wideband_real", "casper_library_ffts", "Blocks.FftWidebandRealContract", "Casper.FftWidebandReal", "Casper.FftWidebandReal.family_contract", "stream"),
    entry!("bi_real_unscr_2x", "casper_library_ffts_internal", "Blocks.BiRealUnscr2xContract", "Casper.BiRealUnscr2x", "Casper.BiRealUnscr2x.family_contract", "stream"),
    entry!("bi_real_unscr_4x", "casper_library_ffts_internal", "Blocks.BiRealUnscr4xContract", "Casper.BiRealUnscr4x", "Casper.BiRealUnscr4x.complete_contract", "stream"),
    entry!("biplex_cplx_unscrambler", "casper_library_ffts_internal", "Blocks.BiplexCplxUnscramblerFamilyStorageFrontend", "Casper.BiplexCplxUnscrambler", "Casper.BiplexCplxUnscrambler.full_contract_with_storage", "stream"),
    entry!("hilbert", "casper_library_ffts_internal", "Blocks.HilbertFamilyContract", "Casper.Blocks.HilbertFamily", "Casper.Blocks.HilbertFamily.family_fixed_contract", "stream"),
    entry!("mirror_spectrum", "casper_library_ffts_internal", "Blocks.MirrorSpectrumFullDrawing", "CasperLean.MirrorSpectrumFull", "CasperLean.MirrorSpectrumFull.complete_contract", "stream"),
    entry!("twiddle_coeff_0", "casper_library_ffts_twiddle", "Blocks.TwiddleCoeffZeroComplete", "Casper.Blocks.TwiddleCoeffZero", "Casper.Blocks.TwiddleCoeffZero.complete_contract", "stream"),
    entry!("twiddle_coeff_1", "casper_library_ffts_twiddle", "Blocks.TwiddleCoeffOneContract", "Casper.Blocks.TwiddleCoeffOne", "Casper.Blocks.TwiddleCoeffOne.relational_complete_contract", "stream"),
    entry!("twiddle_general", "casper_library_ffts_twiddle", "Blocks.TwiddleGeneralFamilyContract", "Casper.TwiddleGeneralFamily", "Casper.TwiddleGeneralFamily.family_contract", "stream"),
    entry!("twiddle_pass_through", "casper_library_ffts_twiddle", "Blocks.TwiddlePassThroughContract", "Casper.Blocks.TwiddlePassThrough", "Casper.Blocks.TwiddlePassThrough.regeneration_contract", "stream"),
    entry!("twiddle_stage_2", "casper_library_ffts_twiddle", "Blocks.TwiddleStageTwoCompleteCircuit", "Casper.TwiddleStage2", "Casper.TwiddleStage2.complete_contract", "stream"),
    entry!("coeff_gen", "casper_library_ffts_twiddle_coeff_gen", "Blocks.CoeffGenFamilyContract", "Casper.CoeffGenFamily", "Casper.CoeffGenFamily.family_contract", "stream"),
    entry!("first_tap", "casper_library_pfbs", "Blocks.FirstTapModel", "Casper.FirstTap", "Casper.FirstTap.complete_contract", "stream"),
    entry!("first_tap_real", "casper_library_pfbs", "Blocks.FirstTapRealModel", "Casper.FirstTapReal", "Casper.FirstTapReal.complete_contract", "stream"),
    entry!("last_tap", "casper_library_pfbs", "Blocks.LastTap", "CasperLean.LastTap", "CasperLean.LastTap.full_contract", "stream"),
    entry!("last_tap_async", "casper_library_pfbs", "Blocks.LastTapAsync", "Casper.Blocks.LastTapAsync", "Casper.Blocks.LastTapAsync.stream_contract", "stream"),
    entry!("last_tap_real", "casper_library_pfbs", "Blocks.LastTapReal", "CasperLean.LastTapReal", "CasperLean.LastTapReal.state_contract", "stream"),
    entry!("pfb_coeff_gen", "casper_library_pfbs", "Blocks.PfbCoeffGenBridge", "Casper.PfbCoeffGen", "Casper.PfbCoeffGen.Mask.actions_complete", "stream"),
    entry!("pfb_fir", "casper_library_pfbs", "Blocks.PfbFir", "Casper.PfbFir", "Casper.PfbFir.complete_contract", "stream"),
    entry!("pfb_fir_coeff_gen", "casper_library_pfbs", "Blocks.PfbFirCoeffGenSource", "Casper.PfbFirCoeffGen", "Casper.PfbFirCoeffGen.source_netlist_complete", "stream"),
    entry!("pfb_fir_generic", "casper_library_pfbs", "Blocks.PfbFirGenericContract", "Casper.PfbFirGeneric", "Casper.PfbFirGeneric.complete_contract", "stream"),
    entry!("pfb_fir_real", "casper_library_pfbs", "Blocks.PfbFirReal", "Casper.PfbFirReal", "Casper.PfbFirReal.complete_contract", "stream"),
    entry!("pfb_fir_taps", "casper_library_pfbs", "Blocks.PfbFirTapsContract", "Casper.PfbFirTaps", "Casper.PfbFirTaps.complete_contract", "stream"),
    entry!("tap", "casper_library_pfbs", "Blocks.Tap", "CasperLean.Tap", "CasperLean.Tap.complete_contract", "stream"),
    entry!("tap_async", "casper_library_pfbs", "Blocks.TapAsync", "CasperLean.TapAsync", "CasperLean.TapAsync.complete_contract", "stream"),
    entry!("tap_real", "casper_library_pfbs", "Blocks.TapRealModel", "Casper.TapReal", "Casper.TapReal.complete_contract", "stream"),
    entry!("auto_tap", "casper_library_correlator", "Blocks.AutoTapComplete", "Casper.AutoTap", "Casper.AutoTap.family_contract", "stream"),
    entry!("baseline_tap", "casper_library_correlator", "Blocks.BaselineTapContract", "CasperLean.BaselineTap", "CasperLean.BaselineTap.complete_contract", "stream"),
    entry!("cmac", "casper_library_correlator", "Blocks.CmacComplete", "Casper.Cmac", "Casper.Cmac.family_contract", "stream"),
    entry!("cross_multiplier", "casper_library_correlator", "Blocks.CrossMultiplierContract", "Casper.Blocks.CrossMultiplier", "Casper.Blocks.CrossMultiplier.complete_contract", "stream"),
    entry!("dual_pol_cmac", "casper_library_correlator", "Blocks.DualPolCmacComplete", "Casper.DualPolCmac", "Casper.DualPolCmac.family_contract", "stream"),
    entry!("xeng", "casper_library_correlator", "Blocks.XengContract", "Casper.Xeng", "Casper.Xeng.family_contract", "stream"),
    entry!("xeng_descramble", "casper_library_correlator", "Blocks.XengDescrambleContract", "CasperLean.Blocks.XengDescramble", "CasperLean.Blocks.XengDescramble.full_contract", "stream"),
    entry!("xeng_descramble_4ant", "casper_library_correlator", "Blocks.XengDescramble4AntRead", "Casper.Blocks.XengDescramble4Ant", "Casper.Blocks.XengDescramble4Ant.read_schedule_complete", "stream"),
    entry!("xeng_tvg", "casper_library_correlator", "Blocks.XengTvgProofs", "Casper.Blocks.XengTvg", "Casper.Blocks.XengTvg.full_contract", "stream"),
    entry!("addr_bram_vacc", "casper_library_accumulators", "Blocks.AddrBramVaccContract", "Casper.AddrBramVacc", "Casper.AddrBramVacc.run_complete", "stream"),
    entry!("dsp48e_bram_vacc", "casper_library_accumulators", "Blocks.Dsp48eBramVaccContract", "Casper.Dsp48eBramVacc", "Casper.Dsp48eBramVacc.family_contract", "stream"),
    entry!("simple_bram_vacc", "casper_library_accumulators", "Blocks.SimpleBramVaccContract", "Casper.SimpleBramVacc", "Casper.SimpleBramVacc.complete_contract", "stream"),
    entry!("vacc_async", "casper_library_accumulators", "Blocks.VaccAsyncContract", "Casper.VaccAsync", "Casper.VaccAsync.complete_contract", "stream"),
    entry!("vacc_tvg", "casper_library_accumulators", "Blocks.VaccTvgProofs", "Casper.VaccTvg", "Casper.VaccTvg.full_contract", "stream"),
    entry!("bus_accumulator", "casper_library_bus", "Blocks.BusAccumulatorComplete", "Casper.BusAccumulator", "Casper.BusAccumulator.complete_contract", "stream"),
    entry!("bus_adder_tree", "casper_library_bus", "Blocks.BusAdderTreeContract", "Casper.BusAdderTree", "Casper.BusAdderTree.family_contract", "stream"),
    entry!("bus_addsub", "casper_library_bus", "Blocks.BusAddsubFamilyTheorems", "Casper.BusAddsubFamily", "Casper.BusAddsubFamily.generated_circuit_contract", "stream"),
    entry!("bus_constant", "casper_library_bus", "Blocks.BusConstantComplete", "Casper.Blocks.BusConstant", "Casper.Blocks.busConstant_complete", "stream"),
    entry!("bus_convert", "casper_library_bus", "Blocks.BusConvertContract", "Casper.BusConvertFamily", "Casper.BusConvertFamily.family_contract", "stream"),
    entry!("bus_delay", "casper_library_bus", "Fixed.BusDelay.Contract", "Casper.Fixed.BusDelay", "Casper.Fixed.BusDelay.complete", "stream"),
    entry!("bus_dual_port_ram", "casper_library_bus", "Blocks.BusDualPortRamContract", "Casper.BusDualPortRam", "Casper.BusDualPortRam.complete_family_contract", "stream"),
    entry!("bus_logical", "casper_library_bus", "Blocks.BusLogicalCircuit", "Casper.BusLogical", "Casper.BusLogical.complete_contract", "stream"),
    entry!("bus_maddsub", "casper_library_bus", "Blocks.BusMaddsubSemantics", "Casper.BusMaddsub", "Casper.BusMaddsub.family_contract", "stream"),
    entry!("bus_mult", "casper_library_bus", "Blocks.BusMultFamilySemantics", "Casper.BusMultFamily", "Casper.BusMultFamily.family_contract", "stream"),
    entry!("bus_mux", "casper_library_bus", "Fixed.BusMux.Contract", "Casper.Fixed.BusMux", "Casper.Fixed.BusMux.complete", "stream"),
    entry!("bus_negate", "casper_library_bus", "Blocks.BusNegateFullContract", "Casper.BusNegateFull", "Casper.BusNegateFull.complete_contract", "stream"),
    entry!("bus_register", "casper_library_bus", "Blocks.BusRegisterProperties", "Casper.Blocks.BusRegister", "Casper.Blocks.BusRegister.resolved_contract", "stream"),
    entry!("bus_relational", "casper_library_bus", "Fixed.BusRelational.Contract", "Casper.Fixed.BusRelational", "Casper.Fixed.BusRelational.complete", "stream"),
    entry!("bus_replicate", "casper_library_bus", "Blocks.BusReplicateResolved.Contract", "Casper.Blocks.BusReplicateResolved", "Casper.Blocks.BusReplicateResolved.initialize_complete", "stream"),
    entry!("bus_scale", "casper_library_bus", "Fixed.BusScale.Contract", "Casper.Fixed.BusScale", "Casper.Fixed.BusScale.complete", "stream"),
    entry!("bus_single_port_ram", "casper_library_bus", "Blocks.BusSinglePortRamFamilyLogicalSpec", "Casper.BusSinglePortRamFamily", "Casper.BusSinglePortRamFamily.complete_family_contract", "stream"),
    entry!("datatype_conv_cos", "casper_library_delays", "Blocks.DatatypeConvCosContract", "Casper.DatatypeConvCos", "Casper.DatatypeConvCos.family_contract", "stream"),
    entry!("datatype_conv_sine", "casper_library_delays", "Blocks.DatatypeConvSineProofs", "Casper.DatatypeConvSine", "Casper.DatatypeConvSine.run_contract", "stream"),
    entry!("delay_bram", "casper_library_delays", "Blocks.DelayBramFamilyContract", "Casper.DelayBram", "Casper.DelayBram.complete_contract", "stream"),
    entry!("delay_bram_en_plus", "casper_library_delays", "Blocks.DelayBramEnPlusCompleteRun", "Casper.Blocks.DelayBramEnPlusComplete", "Casper.Blocks.DelayBramEnPlusComplete.run_contract", "stream"),
    entry!("delay_bram_prog", "casper_library_delays", "Blocks.DelayBramProgWitnesses", "Casper.DelayBramProg", "Casper.DelayBramProg.complete_contract", "stream"),
    entry!("delay_bram_prog_dp", "casper_library_delays", "Blocks.DelayBramProgDpProofs", "CasperLean.DelayBramProgDp", "CasperLean.DelayBramProgDp.family_contract", "stream"),
    entry!("delay_complex", "casper_library_delays", "Fixed.DelayComplex.Contract", "Casper.Fixed.DelayComplex", "Casper.Fixed.DelayComplex.complete", "stream"),
    entry!("delay_slr", "casper_library_delays", "Blocks.DelaySlrStructure", "Casper.Blocks.DelaySlr", "Casper.Blocks.delaySlrFull_child_contract", "stream"),
    entry!("delay_srl", "casper_library_delays", "Blocks.DelaySrlProperties", "Casper.Blocks.DelaySrl", "Casper.Blocks.DelaySrl.async_event_contract", "stream"),
    entry!("delay_tree", "casper_library_delays", "Blocks.DelayTreeResolvedFamily", "Casper.Blocks.DelayTree.Resolved", "Casper.Blocks.DelayTree.Resolved.family_contract", "stream"),
    entry!("delay_wideband_prog", "casper_library_delays", "Blocks.DelayWidebandProgProofs", "Casper.DelayWidebandProg", "Casper.DelayWidebandProg.full_contract", "stream"),
    entry!("fine_del_sub_blk", "casper_library_delays", "Blocks.FineDelSubBlkContract", "Casper.Blocks.FineDelSubBlk", "Casper.Blocks.FineDelSubBlk.full_contract", "stream"),
    entry!("finedelay_fstop_prog", "casper_library_delays", "Blocks.FineDelayFstopProgContract", "Casper.Blocks.FineDelayFstopProg", "Casper.Blocks.FineDelayFstopProg.family_contract", "stream"),
    entry!("finedelay_fstop_prog_cordic", "casper_library_delays", "Blocks.FineDelayFstopProgCordicContract", "Casper.Blocks.FineDelayFstopProgCordic", "Casper.Blocks.FineDelayFstopProgCordic.complete_contract", "stream"),
    entry!("fringe_sub_blk", "casper_library_delays", "Blocks.FringeSubBlkComplete", "Casper.FringeSubBlk", "Casper.FringeSubBlk.complete_contract", "stream"),
    entry!("partial_delay_prog", "casper_library_delays", "Blocks.PartialDelayProgProofs", "CasperLean.PartialDelayProg", "CasperLean.PartialDelayProg.complete_contract", "stream"),
    entry!("pipeline", "casper_library_delays", "Fixed.Pipeline.Timing", "Casper.Fixed.Pipeline", "Casper.Fixed.Pipeline.complete_contract", "stream"),
    entry!("sync_delay", "casper_library_delays", "Fixed.SyncDelay.History", "Casper.Fixed.SyncDelay", "Casper.Fixed.SyncDelay.complete_contract", "stream"),
    entry!("sync_delay_en", "casper_library_delays", "Fixed.SyncDelayEn.Timing", "Casper.Fixed.SyncDelayEn", "Casper.Fixed.SyncDelayEn.complete_contract", "stream"),
    entry!("sync_delay_prog", "casper_library_delays", "Blocks.SyncDelayProgCompleteCore", "Casper.Blocks.SyncDelayProg", "Casper.Blocks.syncDelayProg_out_complete", "stream"),
    entry!("window_delay", "casper_library_delays", "Blocks.WindowDelayContract", "Casper.WindowDelay", "Casper.WindowDelay.run_complete", "stream"),
    entry!("cosin", "casper_library_downconverter", "Blocks.CosinFamilyResolved", "Casper.Blocks.CosinFamily", "Casper.Blocks.CosinFamily.resolved_run_contract", "stream"),
    entry!("dds", "casper_library_downconverter", "Blocks.DdsContract", "Casper.Dds", "Casper.Dds.complete_contract", "stream"),
    entry!("dec_fir", "casper_library_downconverter", "Blocks.DecFirContract", "Casper.DecFir", "Casper.DecFir.callback_lifecycle", "stream"),
    entry!("dec_fir_async", "casper_library_downconverter", "Blocks.DecFirAsync", "CasperLean.DecFirAsync", "CasperLean.DecFirAsync.complete_family_contract", "stream"),
    entry!("feedback_osc", "casper_library_downconverter", "Blocks.FeedbackOscFamily", "Casper.FeedbackOsc", "Casper.FeedbackOsc.resolved_family_complete", "stream"),
    entry!("fir_col", "casper_library_downconverter", "Blocks.FirColContract", "Casper.FirCol", "Casper.FirCol.resolved_contract", "stream"),
    entry!("fir_col_async", "casper_library_downconverter", "Blocks.FirColAsyncProperties", "CasperLean.FirColAsync", "CasperLean.FirColAsync.family_contract", "stream"),
    entry!("fir_dbl_col", "casper_library_downconverter", "Blocks.FirDblColContract", "Casper.FirDblCol", "Casper.FirDblCol.complete_contract", "stream"),
    entry!("fir_dbl_tap", "casper_library_downconverter", "Blocks.FirDblTap", "Casper.FirDblTap", "Casper.FirDblTap.complete_contract", "stream"),
    entry!("fir_tap", "casper_library_downconverter", "Blocks.FirTapContract", "Casper.FirTap", "Casper.FirTap.resolved_contract", "stream"),
    entry!("fir_tap_async", "casper_library_downconverter", "Blocks.FirTapAsyncProperties", "CasperLean.FirTapAsync", "CasperLean.FirTapAsync.runFamily_contract", "stream"),
    entry!("lo_const", "casper_library_downconverter", "Blocks.LoConstContract", "Casper.LoConst", "Casper.LoConst.full_contract", "stream"),
    entry!("lo_osc", "casper_library_downconverter", "Blocks.LoOscContract", "Casper.Blocks.LoOscFamily", "Casper.Blocks.LoOscFamily.complete_contract", "stream"),
    entry!("mixer", "casper_library_downconverter", "Blocks.MixerContract", "Casper.Mixer", "Casper.Mixer.complete_contract", "stream"),
    entry!("rcmult", "casper_library_downconverter", "Blocks.RcmultStructure", "Casper.Rcmult", "Casper.Rcmult.child_contract", "stream"),
    entry!("sincos", "casper_library_downconverter", "Blocks.SincosContract", "Casper.Blocks.SincosFamily", "Casper.Blocks.SincosFamily.run_eq_specRun", "stream"),
    entry!("cmult", "casper_library_multipliers", "Blocks.CmultFamilyProperties", "Casper.CmultFamily", "Casper.CmultFamily.family_contract", "stream"),
    entry!("cmult_4bit_br", "casper_library_multipliers", "Blocks.Cmult4bitBrContract", "Casper.Cmult4bitBr", "Casper.Cmult4bitBr.complete_contract", "stream"),
    entry!("cmult_4bit_br_conj", "casper_library_multipliers", "Blocks.Cmult4bitBrConjContract", "CasperLean.Cmult4bitBrConj", "CasperLean.Cmult4bitBrConj.complete_contract", "stream"),
    entry!("cmult_4bit_em", "casper_library_multipliers", "Blocks.Cmult4BitEmModel", "Casper.Blocks.Cmult4BitEm", "Casper.Blocks.Cmult4BitEm.complete_contract", "stream"),
    entry!("cmult_4bit_em_conj", "casper_library_multipliers", "Blocks.Cmult4bitEmConjContract", "Casper.Cmult4bitEmConj", "Casper.Cmult4bitEmConj.complete_contract", "stream"),
    entry!("cmult_4bit_hdl", "casper_library_multipliers", "Blocks.Cmult4BitHdlModel", "Casper.Blocks.Cmult4BitHdl", "Casper.Blocks.Cmult4BitHdl.complete_contract", "stream"),
    entry!("cmult_4bit_hdl_conj", "casper_library_multipliers", "Blocks.Cmult4BitHdlConjModel", "Casper.Blocks.Cmult4BitHdlConj", "Casper.Blocks.Cmult4BitHdlConj.complete_contract", "stream"),
    entry!("cmult_4bit_sl", "casper_library_multipliers", "Blocks.Cmult4bitSlProofs", "Casper.Cmult4bitSl", "Casper.Cmult4bitSl.execute_contract", "stream"),
    entry!("cmult_4bit_sl_conj", "casper_library_multipliers", "Blocks.Cmult4bitSlConjProofs", "Casper.Cmult4bitSlConj", "Casper.Cmult4bitSlConj.run_contract", "stream"),
    entry!("cmult_dsp48e", "casper_library_multipliers", "Blocks.CmultDsp48eProofs", "Casper.CmultDsp48e", "Casper.CmultDsp48e.run_contract", "stream"),
    entry!("barrel_switcher", "casper_library_reorder", "Blocks.BarrelSwitcherContract", "Casper.Blocks.BarrelSwitcher", "Casper.Blocks.BarrelSwitcher.full_contract", "stream"),
    entry!("dbl_buffer", "casper_library_reorder", "Blocks.DblBufferComplete", "Casper.DblBuffer", "Casper.DblBuffer.resolved_family_complete", "stream"),
    entry!("reorder", "casper_library_reorder", "Blocks.ReorderFamilyContract", "Casper.ReorderFamily", "Casper.ReorderFamily.circuit_refines_source", "stream"),
    entry!("square_transposer", "casper_library_reorder", "Blocks.SquareTransposerComplete", "Casper.Blocks.SquareTransposer", "Casper.Blocks.SquareTransposer.family_contract", "stream"),
    entry!("bus_create", "casper_library_flow_control", "Fixed.BusCreate.Contract", "Casper.Fixed.BusCreate", "Casper.Fixed.BusCreate.complete", "stream"),
    entry!("bus_expand", "casper_library_flow_control", "Fixed.BusExpand.Contract", "Casper.Fixed.BusExpand", "Casper.Fixed.BusExpand.complete", "stream"),
    entry!("munge", "casper_library_flow_control", "Blocks.MungeProperties", "Casper.Munge", "Casper.Munge.full_contract", "stream"),
    entry!("parallel_to_serial_converter", "casper_library_flow_control", "Blocks.ParallelToSerialConverterStructure", "Casper.ParallelToSerial", "Casper.ParallelToSerial.generated_complete", "stream"),
    entry!("shifter_unit", "casper_library_flow_control", "Blocks.ShifterUnitRun", "Casper.Blocks.ShifterUnit", "Casper.Blocks.ShifterUnit.run_eq_contract", "stream"),
    entry!("frame_len_checker", "casper_library_communications", "Blocks.FrameLenCheckerComplete", "Casper.Blocks.FrameLenChecker", "Casper.Blocks.FrameLenChecker.complete_contract", "stream"),
    entry!("gbe_mux", "casper_library_communications", "Blocks.GbeMuxComplete", "Casper.GbeMux", "Casper.GbeMux.complete_contract", "stream"),
    entry!("pkt_buf", "casper_library_communications", "Blocks.PktBufDelivery", "Casper.PktBuf.Delivery", "Casper.PktBuf.Delivery.complete_contract", "stream"),
    entry!("spead_pack", "casper_library_communications", "Blocks.SpeadPackProofs", "Casper.SpeadPack", "Casper.SpeadPack.full_contract", "stream"),
    entry!("spead_unpack", "casper_library_communications", "Blocks.SpeadUnpackContract", "Casper.Blocks.SpeadUnpack", "Casper.Blocks.SpeadUnpack.complete_contract", "stream"),
    entry!("bitfield_snapshot", "casper_library_scopes", "Blocks.BitfieldSnapshotContract", "Casper.Blocks.BitfieldSnapshot", "Casper.Blocks.BitfieldSnapshot.full_contract", "stream"),
    entry!("snapshot", "casper_library_scopes", "Blocks.SnapshotFamilyContract", "Casper.Blocks.SnapshotFamily", "Casper.Blocks.SnapshotFamily.full_contract", "stream"),
    entry!("correlation_control_block", "casper_library_sources", "Blocks.CorrelationControlBlockContract", "CasperLean.CorrelationControlBlock", "CasperLean.CorrelationControlBlock.complete_contract", "stream"),
    entry!("gaussian_random_number_generator", "casper_library_sources", "Blocks.GaussianRandomNumberGeneratorContract", "Casper.GaussianRandomNumberGenerator", "Casper.GaussianRandomNumberGenerator.complete_contract", "stream"),
    entry!("pure_tone_gen", "casper_library_sources", "Blocks.PureToneGen", "CasperLean.PureToneGen", "CasperLean.PureToneGen.source_sample_contract", "stream"),
    entry!("tt800_uprng", "casper_library_sources", "Blocks.Tt800UprngContract", "Casper.Blocks.Tt800Uprng", "Casper.Blocks.Tt800Uprng.complete_contract", "stream"),
    entry!("u2n", "casper_library_sources", "Blocks.U2nContract", "Casper.U2n", "Casper.U2n.complete_contract", "stream"),
    entry!("white_gaussian_noise", "casper_library_sources", "Blocks.WhiteGaussianNoiseContract", "Casper.WhiteGaussianNoise", "Casper.WhiteGaussianNoise.complete_contract", "stream"),
    entry!("adder_tree", "casper_library_misc", "Blocks.AdderTreeFloat", "Casper.Blocks.AdderTreeFamily", "Casper.Blocks.AdderTreeFamily.floating_full_family_contract", "stream"),
    entry!("armed_trigger", "casper_library_misc", "Blocks.ArmedTriggerProofs", "Casper.Blocks.ArmedTrigger", "Casper.Blocks.ArmedTrigger.family_contract", "stream"),
    entry!("bit_reverse", "casper_library_misc", "Blocks.BitReverseComplete", "Casper.Blocks.BitReverse", "Casper.Blocks.bitReverse_complete", "stream"),
    entry!("c_to_ri", "casper_library_misc", "Blocks.CToRiComplete", "Casper.Blocks.CToRi", "Casper.Blocks.cToRi_complete", "stream"),
    entry!("caddsub_dsp48e", "casper_library_misc", "Blocks.CaddsubDsp48eContract", "Casper.CaddsubDsp48e", "Casper.CaddsubDsp48e.resolved_contract", "stream"),
    entry!("casper_test", "casper_library_misc", "Blocks.CasperTestContract", "CasperLean.Blocks.CasperTest", "CasperLean.Blocks.CasperTest.family_contract", "platform"),
    entry!("complex_addsub", "casper_library_misc", "Blocks.ComplexAddSubHistory", "Casper.ComplexAddSub", "Casper.ComplexAddSub.run_contract", "stream"),
    entry!("complex_conj", "casper_library_misc", "Blocks.ComplexConjFullContract", "CasperLean.ComplexConjFull", "CasperLean.ComplexConjFull.complete_contract", "stream"),
    entry!("complex_convert", "casper_library_misc", "Blocks.ComplexConvertContract", "Casper.ComplexConvert", "Casper.ComplexConvert.family_contract", "stream"),
    entry!("conv", "casper_library_misc", "Blocks.ConvProofs", "Casper.Blocks.Conv", "Casper.Blocks.Conv.run_contract", "stream"),
    entry!("convert", "casper_library_misc", "Contracts.ConvertFamilyProofs", "Casper.Convert.Family", "Casper.Convert.Family.contract", "stream"),
    entry!("convert_of", "casper_library_misc", "Blocks.ConvertOfContract", "Casper.ConvertOfFamily", "Casper.ConvertOfFamily.resolved_contract", "stream"),
    entry!("edge", "casper_library_misc", "Blocks.EdgeContract", "Casper.Blocks.Edge", "Casper.Blocks.edge_out_complete", "stream"),
    entry!("edge_detect", "casper_library_misc", "Blocks.EdgeDetectComplete", "Casper.Blocks.EdgeDetect", "Casper.Blocks.edgeDetect_word_complete", "stream"),
    entry!("freeze_cntr", "casper_library_misc", "Blocks.FreezeCounterEval", "Casper.Blocks.FreezeCounter", "Casper.Blocks.FreezeCounter.resolve_complete", "stream"),
    entry!("info_block", "casper_library_misc", "Blocks.InfoBlockContract", "Casper.InfoBlock", "Casper.InfoBlock.editor_complete", "platform"),
    entry!("negedge", "casper_library_misc", "Blocks.NegedgeComplete", "Casper.Blocks.Negedge", "Casper.Blocks.Negedge.out_complete", "stream"),
    entry!("negedge_delay", "casper_library_misc", "Blocks.NegedgeDelayProofs", "Casper.Blocks.NegedgeDelay", "Casper.Blocks.NegedgeDelay.family_contract", "stream"),
    entry!("of1", "casper_library_misc", "Blocks.Of1Contract", "CasperLean.Of1", "CasperLean.Of1.runEvent_contract", "stream"),
    entry!("polynomial", "casper_library_misc", "Blocks.PolynomialSemantics", "Casper.Polynomial", "Casper.Polynomial.run_contract", "stream"),
    entry!("posedge", "casper_library_misc", "Blocks.PosedgeValues", "Casper.Blocks.Posedge", "Casper.Blocks.posedge_word_complete", "stream"),
    entry!("power", "casper_library_misc", "Blocks.PowerFamilyOptional", "Casper.Blocks.PowerFamily", "Casper.Blocks.PowerFamily.run_optional_contract", "stream"),
    entry!("power_dsp48e", "casper_library_misc", "Blocks.PowerDsp48eContract", "Casper.PowerDsp48e", "Casper.PowerDsp48e.delivery", "stream"),
    entry!("pulse_ext", "casper_library_misc", "Blocks.PulseExtComplete", "Casper.Blocks.PulseExt", "Casper.Blocks.pulseExt_complete", "stream"),
    entry!("rcs", "casper_library_misc", "Blocks.RcsContract", "Casper.Rcs", "Casper.Rcs.complete_contract", "platform"),
    entry!("ri_to_c", "casper_library_misc", "Blocks.RiToCComplete", "Casper.Blocks.RiToC", "Casper.Blocks.riToC_complete", "stream"),
    entry!("sample_and_hold", "casper_library_misc", "Blocks.SampleAndHoldEval", "Casper.SampleAndHold", "Casper.SampleAndHold.family_contract", "stream"),
    entry!("spect_power", "casper_library_misc", "Blocks.SpectPower", "Casper.SpectPower", "Casper.SpectPower.resolved_family_complete", "stream"),
    entry!("stopwatch", "casper_library_misc", "Blocks.StopwatchEval", "Casper.Blocks.Stopwatch", "Casper.Blocks.Stopwatch.family_contract", "stream"),
    entry!("sync_gen", "casper_library_misc", "Blocks.SyncGenComplete", "Casper.Blocks.SyncGen", "Casper.Blocks.SyncGen.main_complete", "stream"),
    entry!("triggered_counter", "casper_library_misc", "Blocks.TriggeredCounter", "Casper.Blocks.TriggeredCounter", "Casper.Blocks.TriggeredCounter.run_contract", "stream"),
    entry!("adc_sim", "xps_library", "Blocks.AdcSimContract", "Casper.Blocks.AdcSim", "Casper.Blocks.AdcSim.family_contract", "stream"),
    entry!("dcp", "xps_library", "Blocks.DcpProofs", "Casper.Blocks.Dcp", "Casper.Blocks.Dcp.family_contract", "platform"),
    entry!("ddr4", "xps_library", "Blocks.Ddr4Contract", "Casper.Blocks.Ddr4", "Casper.Blocks.Ddr4.family_contract", "stream"),
    entry!("exception_constraint", "xps_library", "Blocks.ExceptionConstraintProofs", "Casper.Blocks.ExceptionConstraint", "Casper.Blocks.ExceptionConstraint.complete_contract", "platform"),
    entry!("forty_gbe", "xps_library", "Blocks.FortyGbeComplete", "Casper.Blocks.FortyGbe", "Casper.Blocks.FortyGbe.family_contract", "stream"),
    entry!("generic_adc", "xps_library", "Blocks.GenericAdcContract", "Casper.Blocks.GenericAdc", "Casper.Blocks.GenericAdc.family_contract", "stream"),
    entry!("gpio", "xps_library", "Blocks.GpioContract", "Casper.Blocks.Gpio", "Casper.Blocks.Gpio.family_contract", "stream"),
    entry!("gpio_bidir", "xps_library", "Blocks.GpioBidirContract", "Casper.GpioBidir", "Casper.GpioBidir.run_contract", "stream"),
    entry!("i2c_interface", "xps_library", "Blocks.I2cInterfaceContract", "Casper.Blocks.I2cInterface", "Casper.Blocks.I2cInterface.complete_contract", "stream"),
    entry!("ip", "xps_library", "Blocks.IpProofs", "Casper.Blocks.Ip", "Casper.Blocks.Ip.full_family_contract", "platform"),
    entry!("of_detect_bus", "xps_library", "Blocks.OfDetectBusSource", "CasperLean.OfDetectBus", "CasperLean.OfDetectBus.supported_family_contract", "stream"),
    entry!("one_gbe", "xps_library", "Blocks.OneGbeProofs", "Casper.OneGbe", "Casper.OneGbe.full_contract", "stream"),
    entry!("onehundred_gbe", "xps_library", "Blocks.OneHundredGbeDebug", "Casper.OneHundredGbe", "Casper.OneHundredGbe.debugBuild_complete", "stream"),
    entry!("raw_axi_register", "xps_library", "Blocks.RawAxiRegisterContract", "Casper.Blocks.RawAxiRegister", "Casper.Blocks.RawAxiRegister.configured_family_contract", "stream"),
    entry!("red_pitaya_adc", "xps_library", "Blocks.RedPitayaAdcProofs", "Casper.RedPitayaAdc", "Casper.RedPitayaAdc.complete_contract", "stream"),
    entry!("red_pitaya_dac", "xps_library", "Blocks.RedPitayaDacContract", "CasperLean.RedPitayaDac", "CasperLean.RedPitayaDac.runStream_contract", "stream"),
    entry!("rfdc", "xps_library", "Blocks.RfdcPlanner", "Casper.Blocks.Rfdc", "Casper.Blocks.Rfdc.resolved_contract", "platform"),
    entry!("shared_bram", "xps_library", "Blocks.SharedBram", "Casper.SharedBram", "Casper.SharedBram.complete_contract", "stream"),
    entry!("snap_adc", "xps_library", "Blocks.SnapAdcChecked", "Casper.Blocks.SnapAdc", "Casper.Blocks.SnapAdc.fixed_scheduled_complete_contract", "stream"),
    entry!("software_register", "xps_library", "Blocks.SoftwareRegisterContract", "Casper.SoftwareRegister", "Casper.SoftwareRegister.complete_contract", "stream"),
    entry!("ten_gbe", "xps_library", "Blocks.TenGbeContract", "Casper.Blocks.TenGbe", "Casper.Blocks.TenGbe.family_contract", "stream"),
    entry!("vla_dts", "xps_library", "Blocks.VlaDtsContract", "Casper.Blocks.VlaDts", "Casper.Blocks.VlaDts.family_contract", "stream"),
    entry!("xaui", "xps_library", "Blocks.XauiNames", "CasperLean.Blocks.Xaui", "CasperLean.Blocks.Xaui.callback_source_complete", "stream"),
    entry!("xil_device", "xps_library", "Blocks.XilDeviceContract", "Casper.Blocks.XilDevice", "Casper.Blocks.XilDevice.family_contract", "platform"),
    entry!("xps_adc_conv", "xps_library", "Blocks.XpsAdcConvContract", "CasperLean.XpsAdcConv", "CasperLean.XpsAdcConv.full_contract", "stream"),
    entry!("xps_adc_of1", "xps_library", "Blocks.XpsAdcOf1Contract", "CasperLean.XpsAdcOf1", "CasperLean.XpsAdcOf1.runEvent_contract", "stream"),
    entry!("xps_red_pitaya", "xps_library", "Blocks.XpsRedPitayaContract", "CasperLean.XpsRedPitaya", "CasperLean.XpsRedPitaya.complete_contract", "platform"),
    entry!("xps_rfsoc", "xps_library", "Blocks.XpsRfsocJasper", "Casper.Blocks.XpsRfsoc.Jasper", "Casper.Blocks.XpsRfsoc.Jasper.family_contract", "platform"),
    entry!("xps_snap", "xps_library", "Blocks.XpsSnapContract", "Casper.Blocks.XpsSnap", "Casper.Blocks.XpsSnap.complete_contract", "platform"),
];

pub fn lookup(name: &str) -> Option<&'static Entry> {
    CATALOG.iter().find(|e| e.family.eq_ignore_ascii_case(name))
}

fn alias(name: &str, xps: bool) -> Option<&'static Entry> {
    let key = name
        .split_whitespace()
        .collect::<Vec<_>>()
        .join("_")
        .to_ascii_lowercase();
    lookup(match key.as_str() {
        "conv" if xps => "xps_adc_conv",
        "of1" if xps => "xps_adc_of1",
        "snap" => "xps_snap",
        "red_pitaya" => "xps_red_pitaya",
        "rfsoc" => "xps_rfsoc",
        "adc_snap" => "snap_adc",
        "sw_reg" | "swreg" => "software_register",
        "bram" => "shared_bram",
        "bitsnap" => "bitfield_snapshot",
        "info" => "info_block",
        "onegbe" => "one_gbe",
        "raxi" => "raw_axi_register",
        "exception_constr" => "exception_constraint",
        "xilinx_rf_data_converter" => "rfdc",
        "pfb_tap_real" => "tap_real",
        "cmult_4bit_hdl*" => "cmult_4bit_hdl_conj",
        "cmult_4bit_sl*" => "cmult_4bit_sl_conj",
        "cmult_4bit_em*" => "cmult_4bit_em_conj",
        "cmult_4bit_br*" => "cmult_4bit_br_conj",
        _ => &key,
    })
}

pub fn identify(
    source: &str,
    mask: &str,
    tag: &str,
    name: &str,
    library: &str,
) -> Option<&'static Entry> {
    let (root, path) = source.split_once('/').unwrap_or(("", source));
    let root = if root == "$bdroot" { library } else { root };
    let xps = root == "xps_library" || path.starts_with("ADCs/") || library == "xps_library";
    if (root.starts_with("casper_library")
        || root == "xps_library"
        || source.starts_with("$bdroot/"))
        && let Some(e) = alias(path.rsplit('/').next()?, xps)
        && (root != "xps_library" || e.library == root)
    {
        return Some(e);
    }
    // Some library definitions reuse a different family's mask (e.g. vacc_async).
    if source.is_empty()
        && let Some(e) = alias(name, xps)
        && e.library == library
    {
        return Some(e);
    }
    for hint in [tag, mask] {
        let (prefix, key) = hint.split_once(':').unwrap_or(("", hint));
        if let Some(e) = alias(key, xps || prefix == "xps")
            && (prefix != "xps" || e.library == "xps_library")
        {
            return Some(e);
        }
    }
    if !source.is_empty() {
        return None;
    }
    if library == "casper_library_misc" && name == "test" {
        return lookup("casper_test");
    }
    alias(name, xps)
}
