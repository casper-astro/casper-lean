/-
  `casper_library_ffts/butterfly_direct` (`butterfly_direct_init.m`), fixed-point path.

    a, b ─ twiddle ─┬─ bus_add (a + bw) ─┐
                    └─ bus_sub (a - bw) ─┴─ Concat ─ [shift: ×1 or ×½ via bus_norm0 /
                       bus_scale + bus_norm1, selected by bus_mux] ─ bus_convert (of on)
                       ─ bus_expand ─ a+bw, a-bw
    bus_convert overflow bits ─ munge (pair the a±bw flags per input) ─ bus_relational (≠ 0) ─ of

  The twiddle is a library block chosen from `Coeffs` (`Blocks/Twiddle.lean`); its meaning is
  its own transcription. `twiddle_coeff_1` fails to draw (F6).
-/
import CasperLean.Blocks.Twiddle

namespace Casper.Blocks

open Casper.Fixed Casper.HW

structure ButterflyP where
  nInputs : ℕ := 1
  biplex : Bool := true
  FFTSize : ℕ := 6
  coeffs : List ℤ
  coeffsStr : String
  stepPeriod : ℤ := 1
  coeffBitWidth : ℕ := 18
  inputBitWidth : ℕ := 18
  binPtIn : ℤ := 17
  bitgrowth : Bool := false
  downshift : Bool := false
  async : Bool := false
  -- the library mask's values (the init script's own defaults differ: add_latency 1)
  addLatency : ℕ := 2
  multLatency : ℕ := 2
  bramLatency : ℕ := 2
  convLatency : ℕ := 1
  addPipeLatency : ℕ := 0
  multPipeLatency : ℕ := 0
  quantization : String := "Truncate"
  overflow : String := "Wrap"
  coeffsBitLimit : ℕ := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  coeffGeneration : Bool := true
  calBits : ℕ := 1
  nBitsRotation : ℕ := 25
  maxFanout : ℕ := 4
  useHdl : Bool := false
  useEmbedded : Bool := false
  hardcodeShifts : Bool := false
  dsp48Adders : Bool := false

inductive BF | a | b | syncIn | shift | apbw | ambw | of | syncOut | twiddle | busAdd | busSub
  | concat | busConvert | shiftReplicate | busNorm0 | busScale | busNorm1 | mux | terminator
  | busExpand | munge | constant | busRelational | delay0
  deriving DecidableEq, Repr

def ButterflyP.twiddleType (p : ButterflyP) : String :=
  match p.coeffs with
  | [0] => if p.biplex then "twiddle_pass_through" else "twiddle_coeff_0"
  | [1] => "twiddle_coeff_1"
  | [0, 1] => if p.stepPeriod = p.FFTSize - 2 then "twiddle_stage_2" else "twiddle_general"
  | _ => "twiddle_general"

/-- Mask parameters (as strings) to `ButterflyP`; absent ones take the library mask's values. -/
def ButterflyP.ofParams (get : String → Option String) : ButterflyP :=
  let d : ButterflyP := { coeffs := [], coeffsStr := "" }
  let vec (s : String) : Option (List ℤ) :=
    let s := (s.replace "[" " ").replace "]" " " |>.replace "," " "
    (s.splitOn " " |>.filter (· ≠ "")).mapM String.toInt?
  let int (k : String) (dflt : ℤ) : ℤ := ((get k).bind String.toInt?).getD dflt
  let nat (k : String) (dflt : ℕ) : ℕ := (int k dflt).toNat
  let onv (k : String) (dflt : Bool) : Bool := ((get k).map (· == "on")).getD dflt
  let cs := (get "Coeffs").getD "[0:3]"
  { d with
    nInputs := nat "n_inputs" d.nInputs, biplex := onv "biplex" d.biplex,
    FFTSize := nat "FFTSize" d.FFTSize, coeffs := (vec cs).getD [], coeffsStr := cs,
    stepPeriod := int "StepPeriod" d.stepPeriod, coeffBitWidth := nat "coeff_bit_width" d.coeffBitWidth,
    inputBitWidth := nat "input_bit_width" d.inputBitWidth, binPtIn := int "bin_pt_in" d.binPtIn,
    bitgrowth := onv "bitgrowth" d.bitgrowth, downshift := onv "downshift" d.downshift,
    async := onv "async" d.async, addLatency := nat "add_latency" d.addLatency,
    multLatency := nat "mult_latency" d.multLatency, bramLatency := nat "bram_latency" d.bramLatency,
    convLatency := nat "conv_latency" d.convLatency,
    quantization := (get "quantization").getD d.quantization,
    overflow := (get "overflow").getD d.overflow, maxFanout := nat "max_fanout" d.maxFanout,
    hardcodeShifts := onv "hardcode_shifts" d.hardcodeShifts,
    dsp48Adders := onv "dsp48_adders" d.dsp48Adders }

def butterfly (p : ButterflyP) : Except String (Netlist BF) := do
  if p.async then throw "async: not modelled"
  if p.nInputs = 0 ∨ p.FFTSize = 0 then throw "block emptied (not modelled)"
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let muxL : ℕ := if p.bitgrowth ∨ p.hardcodeShifts then 0 else 1
  let addL := if p.dsp48Adders then 2 else p.addLatency
  let tt := p.twiddleType
  let (bw, bd) : ℤ × ℤ :=
    if tt = "twiddle_general" then (iw + 3, p.binPtIn + 1) else (iw + 2, p.binPtIn + 1)
  let abw := bw - 2
  let abp := bd - 1
  let nAddOut := abw + 1
  let bpAddOut := abp
  let (cib, cip) : ℤ × ℤ :=
    if ¬ p.bitgrowth then
      if p.hardcodeShifts then
        if p.downshift then (nAddOut, bpAddOut + 1) else (nAddOut, bpAddOut)
      else (nAddOut + 1, bpAddOut + 1)
    else (nAddOut, bpAddOut)
  let oo (b : Bool) := Prim.onOff b
  let rep (x : ℤ) (k : ℕ) : List ℤ := List.replicate k x
  -- twiddle parameters, as the script assembles them
  let common := [("n_inputs", toString n), ("async", oo p.async)]
  let lats := [("add_latency", toString addL), ("mult_latency", toString p.multLatency),
    ("bram_latency", toString p.bramLatency), ("conv_latency", toString p.convLatency)]
  let flt := [("floating_point", "off"), ("float_type", "single"), ("exp_width", "8"),
    ("frac_width", "24")]
  let tparams := common ++ (if tt = "twiddle_pass_through" then [] else lats) ++
    (if tt = "twiddle_coeff_1" then
      [("input_bit_width", toString iw), ("bin_pt_in", toString p.binPtIn)] ++ flt
    else if tt = "twiddle_stage_2" then
      [("FFTSize", toString p.FFTSize), ("input_bit_width", toString iw),
       ("bin_pt_in", toString p.binPtIn)] ++ flt
    else if tt = "twiddle_general" then
      [("FFTSize", toString p.FFTSize), ("Coeffs", mat2str p.coeffs),
       ("StepPeriod", toString p.stepPeriod), ("coeff_bit_width", toString p.coeffBitWidth),
       ("input_bit_width", toString iw), ("bin_pt_in", toString p.binPtIn),
       ("coeffs_bit_limit", toString p.coeffsBitLimit), ("coeff_sharing", oo p.coeffSharing),
       ("coeff_decimation", oo p.coeffDecimation), ("coeff_generation", oo p.coeffGeneration),
       ("cal_bits", toString p.calBits), ("n_bits_rotation", toString p.nBitsRotation)] ++ flt ++
      [("add_pipe_latency", toString p.addPipeLatency),
       ("mult_pipe_latency", toString p.multPipeLatency), ("max_fanout", toString p.maxFanout),
       ("use_hdl", oo p.useHdl), ("use_embedded", oo p.useEmbedded),
       ("quantization", p.quantization), ("overflow", p.overflow)]
    else [])
  -- the twiddle: F6, then its own transcription (an init error there fails the butterfly too)
  if tt = "twiddle_coeff_1" then
    throw "twiddle_coeff_1 block (mask) does not have a parameter named 'floating_point'"
  let twp : TwiddleP := {
    nInputs := n
    FFTSize := p.FFTSize
    coeffs := p.coeffs
    stepPeriod := p.stepPeriod.toNat
    inputBitWidth := p.inputBitWidth
    binPtIn := p.binPtIn
    coeffBitWidth := p.coeffBitWidth
    addLatency := addL
    multLatency := p.multLatency
    convLatency := p.convLatency
    bramLatency := p.bramLatency
    addPipeLatency := p.addPipeLatency
    multPipeLatency := p.multPipeLatency
    coeffsBitLimit := p.coeffsBitLimit
    coeffSharing := p.coeffSharing
    coeffDecimation := p.coeffDecimation
    coeffGeneration := p.coeffGeneration
    calBits := p.calBits
    nBitsRotation := p.nBitsRotation
    maxFanout := p.maxFanout
    useHdl := p.useHdl
    useEmbedded := p.useEmbedded
    quantization := p.quantization
    overflow := p.overflow
    async := p.async }
  let twSem ← subSem (twiddle tt twp)
  let addsub (sub : Bool) : Prim :=
    .lib "casper_library_bus/bus_addsub"
      [("opmode", if sub then "1" else "0"), ("csp_latency", toString addL),
       ("n_bits_a", mat2str (rep iw n)), ("bin_pt_a", toString p.binPtIn), ("type_a", "1"),
       ("misc", "off"), ("n_bits_b", mat2str (rep abw n)), ("bin_pt_b", toString abp),
       ("type_b", "1"), ("n_bits_out", toString (abw + 1)), ("bin_pt_out", toString abp),
       ("type_out", "1"), ("quantization", "0"), ("overflow", "0")] 2 1
      (Netlist.sem 64 (busAddsub ⟨[if sub then 1 else 0], rep iw n, [p.binPtIn], [1],
        rep abw n, [abp], [1], [abw + 1], [abp], [1], [0], [0], addL, false, true, false, false,
        false⟩))
  let quant ← match p.quantization with
    | "Truncate" => pure (0 : ℤ) | "Round  (unbiased: +/- Inf)" => pure 1
    | "Round  (unbiased: Even Values)" => pure 2
    | _ => throw "Unrecognized function or variable 'quant'"
  let ofl ← match p.overflow with
    | "Wrap" => pure (0 : ℤ) | "Saturate" => pure 1 | "Flag as error" => pure 2
    | _ => throw "Unrecognized function or variable 'of'"
  let nOut : ℤ := if p.bitgrowth then iw + 1 else iw
  let conv (nbi bpi : ℤ) (nbo bpo q o : ℤ) (of : Bool) (lat : ℕ) (latStr : String) : Prim :=
    .lib "casper_library_bus/bus_convert"
      [("n_bits_in", mat2str (rep nbi (2 * n))), ("bin_pt_in", mat2str (rep bpi (2 * n))),
       ("cmplx", "on"), ("n_bits_out", toString nbo), ("bin_pt_out", toString bpo),
       ("quantization", toString q), ("overflow", toString o), ("misc", "off"),
       ("of", oo of), ("csp_latency", latStr)] (1) (if of then 2 else 1)
      (Netlist.sem 64 (busConvert ⟨rep nbi (2 * n), rep bpi (2 * n), [1], true, [nbo], [bpo], [1],
        [o], [q], lat, false, of⟩))
  let mut blocks : List (BF × Prim) := [(.a, .inport 1), (.b, .inport 2), (.syncIn, .inport 3),
    (.shift, .inport 4), (.apbw, .outport 1), (.ambw, .outport 2), (.of, .outport 3),
    (.syncOut, .outport 4),
    (.twiddle, .lib s!"casper_library_ffts_twiddle/{tt}" tparams 3 3 twSem),
    (.busAdd, addsub false), (.busSub, addsub true), (.concat, .concat 2),
    (.busConvert, conv cib cip nOut p.binPtIn quant ofl true p.convLatency (toString p.convLatency))]
  let mut wires : List (Wire BF) := [⟨.a, 1, .twiddle, 1⟩, ⟨.b, 1, .twiddle, 2⟩,
    ⟨.syncIn, 1, .twiddle, 3⟩, ⟨.twiddle, 1, .busAdd, 1⟩, ⟨.twiddle, 2, .busAdd, 2⟩,
    ⟨.twiddle, 1, .busSub, 1⟩, ⟨.twiddle, 2, .busSub, 2⟩, ⟨.busAdd, 1, .concat, 1⟩,
    ⟨.busSub, 1, .concat, 2⟩]
  let fanL : ℕ := max 1 (clog2 ((4 * n + p.maxFanout - 1) / p.maxFanout))
  let scaleP : Prim := .lib "casper_library_bus/bus_scale"
    [("n_bits_in", mat2str (rep (abw + 1) (2 * n))), ("bin_pt_in", toString abp),
     ("cmplx", "on"), ("scale_factor", "-1"), ("misc", "off")] 1 1
    (Netlist.sem 64 (busScale ⟨rep (abw + 1) (2 * n), [abp], [1], [-1], true, false⟩))
  if ¬ p.bitgrowth ∧ ¬ p.hardcodeShifts then
    blocks := blocks ++ [
      (.shiftReplicate, .lib "casper_library_bus/bus_replicate"
        [("replication", toString (4 * n)), ("csp_latency", toString fanL), ("misc", "off")] 1 1
        (Netlist.sem 64 (busReplicate ⟨4 * n, fanL, false, false⟩))),
      (.busNorm0, conv (abw + 1) abp (abw + 2) (abp + 1) 0 0 false 0 "0"),
      (.busScale, scaleP),
      (.busNorm1, conv (abw + 1) (abp + 1) (abw + 2) (abp + 1) 0 0 false 0 "0"),
      (.mux, .lib "casper_library_bus/bus_mux"
        [("n_inputs", "2"), ("n_bits", mat2str (rep cib (4 * n))), ("cmplx", "off"),
         ("misc", "off"), ("mux_latency", toString muxL)] 3 1
        (Netlist.sem 64 (busMux ⟨2, rep cib (4 * n), false, false, muxL⟩)))]
    wires := wires ++ [⟨.shift, 1, .shiftReplicate, 1⟩, ⟨.concat, 1, .busNorm0, 1⟩,
      ⟨.concat, 1, .busScale, 1⟩, ⟨.busScale, 1, .busNorm1, 1⟩, ⟨.shiftReplicate, 1, .mux, 1⟩,
      ⟨.busNorm0, 1, .mux, 2⟩, ⟨.busNorm1, 1, .mux, 3⟩, ⟨.mux, 1, .busConvert, 1⟩]
  else
    blocks := blocks ++ [(.terminator, .lib "Terminator" [] 1 0 fun _ _ => #[])]
    wires := wires ++ [⟨.shift, 1, .terminator, 1⟩]
    if ¬ p.bitgrowth ∧ p.downshift then
      blocks := blocks ++ [(.busScale, scaleP)]
      wires := wires ++ [⟨.concat, 1, .busScale, 1⟩, ⟨.busScale, 1, .busConvert, 1⟩]
    else
      wires := wires ++ [⟨.concat, 1, .busConvert, 1⟩]
  let ew := (n : ℤ) * nOut * 2
  let order := (List.range n).flatMap fun k => [(k : ℤ), (n + k : ℤ)]
  blocks := blocks ++ [
    (.busExpand, .lib "casper_library_flow_control/bus_expand"
      [("mode", "divisions of equal size"), ("outputNum", "2"), ("outputWidth", mat2str [ew, ew]),
       ("outputBinaryPt", "[0,0]"), ("outputArithmeticType", "[0,0]")] 1 2
      (Netlist.sem 64 (busExpand ⟨true, 2, [ew, ew], [0, 0], [0, 0]⟩))),
    (.munge, .lib "casper_library_flow_control/munge"
      [("divisions", toString (2 * n)), ("div_size", mat2str (rep 2 (2 * n))),
       ("order", mat2str order)] 1 1
      (Netlist.sem 64 (munge ⟨2 * n, rep 2 (2 * n), order, .unsigned, 0⟩))),
    (.constant, .constant { w := 4 } 0 "0"),
    (.busRelational, .lib "casper_library_bus/bus_relational"
      [("n_bits_a", "4"), ("bin_pt_a", "0"), ("type_a", "0"), ("n_bits_b", mat2str (rep 4 n)),
       ("bin_pt_b", "0"), ("type_b", "0"), ("mode", "a!=b"), ("misc", "off"), ("en", "off"),
       ("csp_latency", "1")] 2 1
      (Netlist.sem 64 (busRelational ⟨[4], [0], [0], rep 4 n, [0], [0], "a!=b", 1, false, false⟩))),
    (.delay0, .delay (addL + muxL + p.convLatency) true)]
  wires := wires ++ [⟨.busConvert, 1, .busExpand, 1⟩, ⟨.busExpand, 1, .apbw, 1⟩,
    ⟨.busExpand, 2, .ambw, 1⟩, ⟨.busConvert, 2, .munge, 1⟩, ⟨.constant, 1, .busRelational, 1⟩,
    ⟨.munge, 1, .busRelational, 2⟩, ⟨.busRelational, 1, .of, 1⟩, ⟨.twiddle, 3, .delay0, 1⟩,
    ⟨.delay0, 1, .syncOut, 1⟩]
  let name : BF → String
    | .a => "a" | .b => "b" | .syncIn => "sync_in" | .shift => "shift" | .apbw => "a+bw"
    | .ambw => "a-bw" | .of => "of" | .syncOut => "sync_out" | .twiddle => "twiddle"
    | .busAdd => "bus_add" | .busSub => "bus_sub" | .concat => "Concat"
    | .busConvert => "bus_convert" | .shiftReplicate => "shift_replicate"
    | .busNorm0 => "bus_norm0" | .busScale => "bus_scale" | .busNorm1 => "bus_norm1"
    | .mux => "mux" | .terminator => "Terminator" | .busExpand => "bus_expand"
    | .munge => "munge" | .constant => "constant" | .busRelational => "bus_relational"
    | .delay0 => "delay0"
  return (Netlist.mk blocks wires name).clean

end Casper.Blocks
