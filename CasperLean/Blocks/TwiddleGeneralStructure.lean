/- Exact source-generated general twiddle hierarchy before cleanup. -/
import CasperLean.Blocks.Twiddle
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

def twiddleGeneralCoeffParams (p : TwiddleP) : CoeffGenP := {
    FFTSize := p.FFTSize
    coeffs := p.coeffs
    coeffBitWidth := p.coeffBitWidth
    stepPeriod := p.stepPeriod
    async := p.async
    misc := true
    bramLatency := p.bramLatency
    multLatency := p.multLatency
    addLatency := p.addLatency
    convLatency := p.convLatency
    coeffsBitLimit := p.coeffsBitLimit
    coeffSharing := p.coeffSharing
    coeffDecimation := p.coeffDecimation
    coeffGeneration := p.coeffGeneration
    calBits := p.calBits }

def twiddleGeneralMultParams (p : TwiddleP) : BusMultP :=
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let cbw : ℤ := p.coeffBitWidth
  let bp := p.binPtIn
  let multImpl := if ¬ p.useHdl ∧ p.useEmbedded then "embedded multiplier core"
    else if ¬ p.useHdl ∧ ¬ p.useEmbedded then "standard core" else "behavioral HDL"
  {
    nBitsA := [cbw]
    binPtA := [cbw - 1]
    typeA := [1]
    cmplxA := true
    nBitsB := List.replicate n iw
    binPtB := [bp]
    typeB := [1]
    cmplxB := true
    nBitsOut := [iw + cbw + 1]
    binPtOut := [bp + cbw - 1]
    typeOut := [1]
    overflow := [0]
    quantization := [0]
    misc := true
    multLatency := p.multLatency
    addLatency := p.addLatency
    convLatency := 0
    maxFanout := p.maxFanout
    fanLatency := 0
    multiplierImplementation := multImpl
    floatingPoint := false }

def twiddleGeneralConvertParams (p : TwiddleP) (quant ofl : ℤ) : BusConvertP :=
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let cbw : ℤ := p.coeffBitWidth
  let bp := p.binPtIn
  ⟨List.replicate n (iw + cbw + 1), [bp + cbw - 1], [1], true, [iw + 1],
    [bp], [1], [ofl], [quant], p.convLatency, true, false⟩

/-- All original blocks, ports and masks with the three resolved child
semantics supplied explicitly. The initializer proof resolves these from actual
children; this definition makes no child correctness assumption. -/
def twiddleGeneralRaw (p : TwiddleP) (quant ofl : ℤ)
    (cgSem bmSem bcSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) : Netlist TW := Id.run do
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let cbw : ℤ := p.coeffBitWidth
  let bp := p.binPtIn
  let inputNum := if p.async then 4 else 3
  let oo := Prim.onOff
  let multImpl := if ¬ p.useHdl ∧ p.useEmbedded then "embedded multiplier core"
    else if ¬ p.useHdl ∧ ¬ p.useEmbedded then "standard core" else "behavioral HDL"
  -- coeff_gen
  let cgPorts := (if p.async then 3 else 2)
  let coeffGenP : Prim := .lib "casper_library_ffts_twiddle_coeff_gen/coeff_gen"
    [("FFTSize", toString p.FFTSize), ("Coeffs", mat2str p.coeffs),
     ("coeff_bit_width", toString cbw), ("StepPeriod", toString p.stepPeriod),
     ("async", oo p.async), ("misc", "on"), ("floating_point", "off"), ("float_type", "single"),
     ("exp_width", "8"), ("frac_width", "24"), ("bram_latency", toString p.bramLatency),
     ("mult_latency", toString p.multLatency), ("add_latency", toString p.addLatency),
     ("conv_latency", toString p.convLatency), ("coeffs_bit_limit", toString p.coeffsBitLimit),
     ("coeff_sharing", oo p.coeffSharing), ("coeff_decimation", oo p.coeffDecimation),
     ("coeff_generation", oo p.coeffGeneration), ("cal_bits", toString p.calBits),
     ("n_bits_rotation", toString p.nBitsRotation), ("quantization", p.quantization)]
    cgPorts cgPorts cgSem
  -- bus_expand before the multipliers: `b` | sync,`a`[,en]
  let dw : ℤ := n * iw * 2
  let ew : ℤ := (if p.async then 2 else 1) + dw
  let outputWidth := if p.async then "[n_inputs*input_bit_width*2, 2+(n_inputs*input_bit_width*2)]"
    else "[n_inputs*input_bit_width*2, 1+(n_inputs*input_bit_width*2)]"
  let busExpandP : Prim := .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"), ("outputNum", "2"), ("outputWidth", outputWidth),
     ("outputBinaryPt", "[0 0]"), ("outputArithmeticType", "[0 0]")] 1 2
    (Netlist.sem 64 (busExpand ⟨false, 0, [dw, ew], [0, 0], [0, 0]⟩))
  -- bus_mult: `w · b` exactly (the product of `cbw.(cbw-1)` by `iw.bp` summed in pairs fits
  -- `iw+cbw+1` bits at `bp+cbw-1`)
  let busMultP : Prim := .lib "casper_library_bus/bus_mult"
    [("n_bits_a", toString cbw), ("bin_pt_a", toString (cbw - 1)), ("type_a", "1"),
     ("cmplx_a", "on"), ("n_bits_b", mat2str (List.replicate n iw)), ("bin_pt_b", toString bp),
     ("type_b", "1"), ("cmplx_b", "on"), ("n_bits_out", toString (iw + cbw + 1)),
     ("bin_pt_out", "(bin_pt_in+coeff_bit_width-1)"), ("type_out", "1"), ("quantization", "0"),
     ("overflow", "0"), ("floating_point", "off"), ("float_type", "single"), ("exp_width", "8"),
     ("frac_width", "24"), ("multiplier_implementation", multImpl),
     ("mult_latency", toString p.multLatency), ("add_latency", toString p.addLatency),
     ("conv_latency", "0"), ("max_fanout", toString p.maxFanout), ("fan_latency", "0"),
     ("misc", "on")] 3 2 bmSem
  -- bus_convert: `quant`/`of` are undefined for other popup values (used only here)
  let busConvertP : Prim := .lib "casper_library_bus/bus_convert"
    [("n_bits_in", "repmat(input_bit_width+coeff_bit_width+1, 1, n_inputs)"),
     ("bin_pt_in", "(bin_pt_in+coeff_bit_width-1)"), ("cmplx", "on"),
     ("n_bits_out", toString (iw + 1)), ("bin_pt_out", toString bp),
     ("quantization", toString quant), ("overflow", toString ofl),
     ("csp_latency", toString p.convLatency), ("of", "off"), ("misc", "on")] 2 2 bcSem
  -- bus_expand1: sync | `a` [| dvalid]
  let ws : List ℤ := [1, dw] ++ (if p.async then [1] else [])
  let bps : List ℤ := List.replicate ws.length 0
  let ats : List ℤ := [2, 0] ++ (if p.async then [2] else [])
  let busExpand1P : Prim := .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"), ("outputNum", toString (inputNum - 1)),
     ("outputWidth", mat2str ws), ("outputBinaryPt", mat2str bps),
     ("outputArithmeticType", mat2str ats)] 1 (inputNum - 1)
    (Netlist.sem 64 (busExpand ⟨false, 0, ws, bps, ats⟩))
  let blocks : List (TW × Prim) := [(.syncIn, .inport 3), (.syncOut, .outport 3),
    (.ai, .inport 1), (.ao, .outport 1), (.bi, .inport 2), (.bwo, .outport 2)] ++
    (if p.async then [(.en, .inport 4), (.dvalid, .outport 4)] else []) ++
    [(.busCreate, .lib "casper_library_flow_control/bus_create"
      [("inputNum", toString inputNum)] inputNum 1 (Netlist.sem 64 (busCreate inputNum))),
     (.coeffGen, coeffGenP)] ++
    (if p.async then [(.terminator, .lib "Terminator" [] 1 0 fun _ _ => #[])] else []) ++
    [(.busExpand, busExpandP), (.busMult, busMultP), (.busConvert, busConvertP),
     (.busExpand1, busExpand1P)]
  let wires : List (Wire TW) := [⟨.bi, 1, .busCreate, 1⟩, ⟨.syncIn, 1, .busCreate, 2⟩,
    ⟨.ai, 1, .busCreate, 3⟩, ⟨.syncIn, 1, .coeffGen, 1⟩] ++
    (if p.async then [⟨.en, 1, .busCreate, 4⟩, ⟨.en, 1, .coeffGen, 2⟩, ⟨.busCreate, 1, .coeffGen, 3⟩,
      ⟨.coeffGen, 2, .terminator, 1⟩, ⟨.coeffGen, 3, .busExpand, 1⟩]
     else [⟨.busCreate, 1, .coeffGen, 2⟩, ⟨.coeffGen, 2, .busExpand, 1⟩]) ++
    [⟨.coeffGen, 1, .busMult, 1⟩, ⟨.busExpand, 2, .busMult, 3⟩, ⟨.busExpand, 1, .busMult, 2⟩,
     ⟨.busMult, 1, .busConvert, 1⟩, ⟨.busMult, 2, .busConvert, 2⟩, ⟨.busConvert, 1, .bwo, 1⟩,
     ⟨.busConvert, 2, .busExpand1, 1⟩, ⟨.busExpand1, 1, .syncOut, 1⟩, ⟨.busExpand1, 2, .ao, 1⟩] ++
    (if p.async then [⟨.busExpand1, 3, .dvalid, 1⟩] else [])
  return Netlist.mk blocks wires twName


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- No source block is removed by the actual cleanup pass. -/
theorem twiddleGeneralRaw_clean (p : TwiddleP) (q o : ℤ)
    (cg bm bc : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    (twiddleGeneralRaw p q o cg bm bc).clean = twiddleGeneralRaw p q o cg bm bc := by
  apply Netlist.clean_eq_self
  · intro b prim hb j hj
    cases b <;> cases ha : p.async <;> simp [twiddleGeneralRaw,ha] at hb
    all_goals subst prim
    all_goals simp [Prim.arity] at hj
    all_goals have hjb : j < 4 := by omega
    all_goals interval_cases j <;> simp [twiddleGeneralRaw,ha,Netlist.driver] at *
  · intro b prim hb
    cases b <;> cases ha : p.async <;> simp [twiddleGeneralRaw,ha] at hb
    all_goals simp [twiddleGeneralRaw,ha]

end Casper.Blocks
