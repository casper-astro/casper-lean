/-
  The twiddle blocks of `casper_library_ffts_twiddle`, as `butterfly_direct_init.m` selects them:

  * `twiddle_pass_through` (`Coeffs = [0]`, biplex): wires.
  * `twiddle_coeff_0` (`Coeffs = [0]`, not biplex): three `Delay`s of `1+mult+add+conv`.
  * `twiddle_coeff_1` (`Coeffs = [1]`, i.e. `w = -j`): `bw = (im, -re)` through `munge` /
    `bus_expand` / `bus_negate` / `bus_create` / `munge`, `a` and sync delayed alike.
  * `twiddle_stage_2` (`Coeffs = [0 1]`, `StepPeriod = FFTSize-2`): a counter on the sync selects
    `b` (first half of the period) or `-j·b` (second half) with `Mux`es.
  * `twiddle_general`: `bus_create(b, sync, a[, en])` → `coeff_gen` (misc) → `bus_expand` →
    `bus_mult` (complex × complex, exact) → `bus_convert` (to `input_bit_width+1` bits at
    `bin_pt_in` with the FFT's rounding; misc carries sync and `a`) → `bus_expand1`. Fixed-point
    path only (`floating_point` raises "not modelled").

  Sources: `twiddle_*_init.m`, casper-astro/mlib_devel `m2021a` @ 0b8150e7e.
-/
import CasperLean.Blocks.CoeffGen
import CasperLean.Blocks.BusMult
import CasperLean.Blocks.BusConvert

namespace Casper.Blocks

open Casper.Fixed Casper.HW

/-- The union of the five masks; each variant reads the fields its script reads. Defaults are
the library masks' values (see `TwiddleP.ofParams`). -/
structure TwiddleP where
  nInputs : ℕ := 1
  FFTSize : ℕ := 4
  coeffs : List ℤ := [2]
  stepPeriod : ℕ := 0
  inputBitWidth : ℕ := 18
  binPtIn : ℤ := 17
  coeffBitWidth : ℕ := 18
  addLatency : ℕ := 1
  multLatency : ℕ := 2
  convLatency : ℕ := 2
  bramLatency : ℕ := 2
  addPipeLatency : ℕ := 0
  multPipeLatency : ℕ := 0
  coeffsBitLimit : ℕ := 9
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  coeffGeneration : Bool := true
  calBits : ℕ := 1
  nBitsRotation : ℕ := 25
  floatingPoint : Bool := false
  maxFanout : ℕ := 4
  useHdl : Bool := false
  useEmbedded : Bool := true
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Wrap"
  async : Bool := false
  deriving Repr

inductive TW | ai | bi | syncIn | ao | bwo | syncOut | dvi | dvo | en | dvalid
  | da | db | dsync | den | mungeIn | busExpand | negateReal | busCreate | mungeOut
  | delay (k : ℕ) | counter | slice | negate | mux0 | mux1
  | coeffGen | terminator | busMult | busConvert | busExpand1
  deriving DecidableEq, Repr

def twName : TW → String
  | .ai => "ai" | .bi => "bi" | .syncIn => "sync_in" | .ao => "ao" | .bwo => "bwo"
  | .syncOut => "sync_out" | .dvi => "dvi" | .dvo => "dvo" | .en => "en" | .dvalid => "dvalid"
  | .da => "da" | .db => "db" | .dsync => "dsync" | .den => "den" | .mungeIn => "munge_in"
  | .busExpand => "bus_expand" | .negateReal => "negate_real" | .busCreate => "bus_create"
  | .mungeOut => "munge_out" | .delay k => s!"delay{k}" | .counter => "counter"
  | .slice => "slice" | .negate => "negate" | .mux0 => "mux0" | .mux1 => "mux1"
  | .coeffGen => "coeff_gen" | .terminator => "Terminator" | .busMult => "bus_mult"
  | .busConvert => "bus_convert" | .busExpand1 => "bus_expand1"

/-- A sub-block's transcription as a `Prim.lib` meaning. A real init error propagates (MATLAB's
`reuse_block` would fail); a Lean-side "not modelled" limitation leaves the block opaque. -/
def subSem {ι : Type} [DecidableEq ι] (r : Except String (Netlist ι)) :
    Except String (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :=
  match r with
  | .ok nl => pure fun ins T => nl.run ins T
  | .error e => if (e.splitOn "not modelled").length > 1 then pure (fun _ _ => #[]) else throw e

/-! ### `twiddle_pass_through` -/

def twiddlePassThrough (p : TwiddleP) : Except String (Netlist TW) := do
  if p.nInputs = 0 then return Netlist.mk [] [] twName
  let blocks : List (TW × Prim) := [(.ai, .inport 1), (.bi, .inport 2), (.syncIn, .inport 3),
    (.ao, .outport 1), (.bwo, .outport 2), (.syncOut, .outport 3)] ++
    (if p.async then [(.dvi, .inport 4), (.dvo, .outport 4)] else [])
  let wires : List (Wire TW) := [⟨.ai, 1, .ao, 1⟩, ⟨.syncIn, 1, .syncOut, 1⟩, ⟨.bi, 1, .bwo, 1⟩] ++
    (if p.async then [⟨.dvi, 1, .dvo, 1⟩] else [])
  return (Netlist.mk blocks wires twName).clean

/-! ### `twiddle_coeff_0` -/

/-- `latency_s = 1+mult_latency+add_latency+conv_latency`: "must match twiddle_general with a
single coefficient" (the script's comment; `twiddle_general` has no such extra cycle, see
`twiddleGeneral`). -/
def TwiddleP.latencyS (p : TwiddleP) : ℕ := 1 + p.multLatency + p.addLatency + p.convLatency

def twiddleCoeff0 (p : TwiddleP) : Except String (Netlist TW) := do
  if p.nInputs = 0 then return Netlist.mk [] [] twName
  let L := p.latencyS
  let blocks : List (TW × Prim) := [(.ai, .inport 1), (.bi, .inport 2), (.syncIn, .inport 3),
    (.ao, .outport 1), (.bwo, .outport 2), (.syncOut, .outport 3),
    (.da, .delay L true), (.db, .delay L true), (.dsync, .delay L true)] ++
    (if p.async then [(.en, .inport 4), (.den, .delay L true), (.dvalid, .outport 4)] else [])
  let wires : List (Wire TW) := [⟨.ai, 1, .da, 1⟩, ⟨.da, 1, .ao, 1⟩, ⟨.bi, 1, .db, 1⟩,
    ⟨.db, 1, .bwo, 1⟩, ⟨.syncIn, 1, .dsync, 1⟩, ⟨.dsync, 1, .syncOut, 1⟩] ++
    (if p.async then [⟨.en, 1, .den, 1⟩, ⟨.den, 1, .dvalid, 1⟩] else [])
  return (Netlist.mk blocks wires twName).clean

/-! ### Shared pieces of `twiddle_coeff_1` and `twiddle_stage_2` -/

/-- `munge_in`: `re0 im0 re1 im1 …` → `re0 re1 … im0 im1 …`
(`order = [[0:2:(n_inputs-1)*2],[1:2:(n_inputs-1)*2+1]]`). -/
def twMungeIn (p : TwiddleP) : Prim :=
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let order : List ℤ := (List.range n).map (fun k => (2 * k : ℤ)) ++
    (List.range n).map (fun k => (2 * k + 1 : ℤ))
  .lib "casper_library_flow_control/munge"
    [("divisions", toString (2 * n)), ("div_size", "repmat(input_bit_width, 1, n_inputs*2)"),
     ("order", "[[0:2:(n_inputs-1)*2],[1:2:(n_inputs-1)*2+1]]")] 1 1
    (Netlist.sem 64 (munge ⟨2 * n, List.replicate (2 * n) iw, order, .unsigned, 0⟩))

/-- `munge_out`: the inverse interleave
(`order = reshape([[0:(n_inputs-1)];[n_inputs:(n_inputs*2)-1]], 1, n_inputs*2)`). -/
def twMungeOut (p : TwiddleP) : Prim :=
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let order : List ℤ := (List.range n).flatMap fun k => [(k : ℤ), (n + k : ℤ)]
  .lib "casper_library_flow_control/munge"
    [("divisions", toString (2 * n)), ("div_size", "repmat(input_bit_width, 1, n_inputs*2)"),
     ("order", "reshape([[0:(n_inputs-1)];[n_inputs:(n_inputs*2)-1]], 1, n_inputs*2)")] 1 1
    (Netlist.sem 64 (munge ⟨2 * n, List.replicate (2 * n) iw, order, .unsigned, 0⟩))

/-- `bus_expand` into the real half (port 1, MSBs) and the imaginary half (port 2). -/
def twHalves (p : TwiddleP) : Prim :=
  let w : ℤ := p.inputBitWidth * p.nInputs
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", "2"), ("outputWidth", toString w),
     ("outputBinaryPt", "0"), ("outputArithmeticType", "0")] 1 2
    (Netlist.sem 64 (busExpand ⟨true, 2, [w], [0], [0]⟩))

def twBusCreate2 : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", "2")] 2 1 (Netlist.sem 64 (busCreate 2))

/-! ### `twiddle_coeff_1` -/

/-- `w = -j`: `bw = (im, -re)` (saturating negate), `a` and sync delayed by `latency_s`.
The script passes `'latency'` to `bus_negate`, whose mask parameter is `csp_latency`; Simulink
takes `Latency` for a built-in property of the linked block and refuses: with `n_inputs ≥ 1` the
drawing fails at `negate_real` (candidate finding, FINDINGS.md). The intended drawing follows. -/
def twiddleCoeff1 (p : TwiddleP) : Except String (Netlist TW) := do
  if p.nInputs = 0 then return Netlist.mk [] [] twName
  let L := p.latencyS
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let negP : Prim := .lib "casper_library_bus/bus_negate"
    [("n_bits_in", "repmat(input_bit_width, 1, n_inputs)"), ("bin_pt_in", toString p.binPtIn),
     ("cmplx", "off"), ("misc", "off"), ("overflow", "1"), ("latency", toString L)] 1 1
    (Netlist.sem 64 (busNegate ⟨List.replicate n iw, [p.binPtIn], false, [1], false, L, false⟩))
  throw "Unable to change parameter 'Latency' of block 'negate_real' because it is a linked block."
  let blocks : List (TW × Prim) := [(.ai, .inport 1), (.bi, .inport 2), (.syncIn, .inport 3),
    (.ao, .outport 1), (.bwo, .outport 2), (.syncOut, .outport 3),
    (.dsync, .delay L true), (.da, .delay L true), (.mungeIn, twMungeIn p),
    (.busExpand, twHalves p), (.negateReal, negP), (.db, .delay L true),
    (.busCreate, twBusCreate2), (.mungeOut, twMungeOut p)] ++
    (if p.async then [(.en, .inport 4), (.den, .delay L true), (.dvalid, .outport 4)] else [])
  let wires : List (Wire TW) := [⟨.syncIn, 1, .dsync, 1⟩, ⟨.dsync, 1, .syncOut, 1⟩,
    ⟨.ai, 1, .da, 1⟩, ⟨.da, 1, .ao, 1⟩, ⟨.bi, 1, .mungeIn, 1⟩, ⟨.mungeIn, 1, .busExpand, 1⟩,
    ⟨.busExpand, 1, .negateReal, 1⟩, ⟨.busExpand, 2, .db, 1⟩, ⟨.db, 1, .busCreate, 1⟩,
    ⟨.negateReal, 1, .busCreate, 2⟩, ⟨.busCreate, 1, .mungeOut, 1⟩, ⟨.mungeOut, 1, .bwo, 1⟩] ++
    (if p.async then [⟨.en, 1, .den, 1⟩, ⟨.den, 1, .dvalid, 1⟩] else [])
  return (Netlist.mk blocks wires twName).clean

/-! ### `twiddle_stage_2` -/

/-- A `FFTSize-1`-bit counter restarted by the (BRAM-delayed) sync; its MSB selects `b` (low
half of the period) or `-j·b = (im, -re)` (high half). Data, `a` and sync all take
`bram + mult + conv + add` cycles. -/
def twiddleStage2 (p : TwiddleP) : Except String (Netlist TW) := do
  if p.nInputs = 0 then return Netlist.mk [] [] twName
  if p.floatingPoint then throw "floating point: not modelled"
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let br := p.bramLatency
  let mca := p.multLatency + p.convLatency + p.addLatency
  if mca = 0 ∨ br + p.multLatency + p.addLatency < 2 then
    throw "twiddle_stage_2_init.m: negative Delay latency (not modelled)"
  let negL := 1 + p.convLatency
  let negP : Prim := .lib "casper_library_bus/bus_negate"
    [("n_bits_in", "repmat(input_bit_width, 1, n_inputs)"), ("bin_pt_in", toString p.binPtIn),
     ("floating_point", "off"), ("float_type", "single"), ("exp_width", "8"),
     ("frac_width", "24"), ("cmplx", "off"), ("misc", "off"), ("overflow", "1"),
     ("csp_latency", toString negL)] 1 1
    (Netlist.sem 64 (busNegate ⟨List.replicate n iw, [p.binPtIn], false, [1], false, negL, false⟩))
  let blocks : List (TW × Prim) := [(.ai, .inport 1), (.bi, .inport 2), (.syncIn, .inport 3),
    (.mungeIn, twMungeIn p), (.busExpand, twHalves p),
    (.delay 5, .delay br true), (.delay 0, .delay (br + mca) true), (.delay 6, .delay br true),
    (.counter, .counter { w := p.FFTSize - 1, rst := true, en := p.async }),
    (.slice, .sliceU 1 0 false), (.delay 7, .delay br true), (.negate, negP),
    (.mux0, .mux 2 mca), (.delay 2, .delay (mca - 1) true), (.delay 3, .delay (mca - 1) true),
    (.delay 4, .delay (br + p.multLatency + p.addLatency - 2) true),
    (.delay 8, .delay mca true), (.mux1, .mux 2 1), (.busCreate, twBusCreate2),
    (.mungeOut, twMungeOut p), (.ao, .outport 1), (.bwo, .outport 2), (.syncOut, .outport 3)] ++
    (if p.async then [(.dvi, .inport 4), (.delay 1, .delay br true), (.delay 9, .delay mca true),
      (.dvo, .outport 4)] else [])
  let wires : List (Wire TW) := [⟨.syncIn, 1, .delay 7, 1⟩, ⟨.bi, 1, .mungeIn, 1⟩,
    ⟨.ai, 1, .delay 0, 1⟩, ⟨.mungeIn, 1, .busExpand, 1⟩, ⟨.busExpand, 2, .delay 6, 1⟩,
    ⟨.busExpand, 1, .delay 5, 1⟩, ⟨.busExpand, 1, .negate, 1⟩, ⟨.delay 5, 1, .mux0, 2⟩,
    ⟨.delay 0, 1, .ao, 1⟩, ⟨.delay 6, 1, .mux0, 3⟩, ⟨.delay 6, 1, .delay 3, 1⟩,
    ⟨.counter, 1, .slice, 1⟩, ⟨.slice, 1, .delay 2, 1⟩, ⟨.slice, 1, .mux0, 1⟩,
    ⟨.delay 7, 1, .counter, 1⟩, ⟨.delay 7, 1, .delay 8, 1⟩, ⟨.negate, 1, .delay 4, 1⟩,
    ⟨.mux0, 1, .busCreate, 1⟩, ⟨.delay 2, 1, .mux1, 1⟩, ⟨.delay 3, 1, .mux1, 2⟩,
    ⟨.delay 4, 1, .mux1, 3⟩, ⟨.delay 8, 1, .syncOut, 1⟩, ⟨.mux1, 1, .busCreate, 2⟩,
    ⟨.busCreate, 1, .mungeOut, 1⟩, ⟨.mungeOut, 1, .bwo, 1⟩] ++
    (if p.async then [⟨.dvi, 1, .delay 1, 1⟩, ⟨.delay 1, 1, .counter, 2⟩,
      ⟨.delay 1, 1, .delay 9, 1⟩, ⟨.delay 9, 1, .dvo, 1⟩] else [])
  return (Netlist.mk blocks wires twName).clean

/-! ### `twiddle_general` -/

/-- `cosinSem` overrides the meaning of `coeff_gen`'s `cosin` table (table-coefficient path);
default: the `cosin` transcription (`Blocks/Cosin.lean`). -/
def twiddleGeneral (p : TwiddleP)
    (cosinSem : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) := none) :
    Except String (Netlist TW) := do
  if p.nInputs = 0 ∨ p.FFTSize = 0 then return Netlist.mk [] [] twName
  -- `float_en` is always 'off' (`floating_point == 1` compares the chars of 'on'/'off' to 1);
  -- `if floating_point` then takes the float path for 'on'
  if p.floatingPoint then throw "floating point: not modelled"
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let cbw : ℤ := p.coeffBitWidth
  let bp := p.binPtIn
  let inputNum := if p.async then 4 else 3
  let oo := Prim.onOff
  let multImpl := if ¬ p.useHdl ∧ p.useEmbedded then "embedded multiplier core"
    else if ¬ p.useHdl ∧ ¬ p.useEmbedded then "standard core" else "behavioral HDL"
  -- coeff_gen
  let cgp : CoeffGenP := {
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
  let cgSem ← subSem (coeffGen cgp cosinSem)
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
  let bmp : BusMultP := {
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
  let bmSem ← subSem (busMult bmp)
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
  let quant ← match p.quantization with
    | "Truncate" => pure (0 : ℤ) | "Round  (unbiased: +/- Inf)" => pure 1
    | "Round  (unbiased: Even Values)" => pure 2
    | _ => throw "Unrecognized function or variable 'quant'"
  let ofl ← match p.overflow with
    | "Wrap" => pure (0 : ℤ) | "Saturate" => pure 1 | "Flag as error" => pure 2
    | _ => throw "Unrecognized function or variable 'of'"
  let bcp : BusConvertP := ⟨List.replicate n (iw + cbw + 1), [bp + cbw - 1], [1], true, [iw + 1],
    [bp], [1], [ofl], [quant], p.convLatency, true, false⟩
  let bcSem ← subSem (busConvert bcp)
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
  return (Netlist.mk blocks wires twName).clean

/-- The variant by library name. -/
def twiddle (variant : String) (p : TwiddleP)
    (cosinSem : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) := none) :
    Except String (Netlist TW) :=
  match variant with
  | "twiddle_pass_through" => twiddlePassThrough p
  | "twiddle_coeff_0" => twiddleCoeff0 p
  | "twiddle_coeff_1" => twiddleCoeff1 p
  | "twiddle_stage_2" => twiddleStage2 p
  | "twiddle_general" => twiddleGeneral p cosinSem
  | v => throw s!"unknown twiddle variant {v}"

/-- Mask parameters (as strings) to `TwiddleP`; absent ones take the library masks' values
(`twiddle_general`: `n_inputs` 1, `FFTSize` 4, `Coeffs` [2], `conv_latency` 2, `use_embedded`
on; the small variants are stored with `n_inputs` 0, `twiddle_stage_2` with `FFTSize` 5). -/
def TwiddleP.ofParams (variant : String) (get : String → Option String) : TwiddleP :=
  let d : TwiddleP := {}
  let small := variant ≠ "twiddle_general"
  let vec (s : String) : Option (List ℤ) :=
    let s := (s.replace "[" " ").replace "]" " " |>.replace "," " "
    (s.splitOn " " |>.filter (· ≠ "")).mapM String.toInt?
  let int (k : String) (dflt : ℤ) : ℤ := ((get k).bind String.toInt?).getD dflt
  let nat (k : String) (dflt : ℕ) : ℕ := (int k dflt).toNat
  let onv (k : String) (dflt : Bool) : Bool := ((get k).map (· == "on")).getD dflt
  let str (k : String) (dflt : String) : String := (get k).getD dflt
  { d with
    nInputs := nat "n_inputs" (if small then 0 else 1)
    FFTSize := nat "FFTSize" (if variant = "twiddle_stage_2" then 5 else d.FFTSize)
    coeffs := ((get "Coeffs").bind vec).getD d.coeffs
    stepPeriod := nat "StepPeriod" d.stepPeriod
    inputBitWidth := nat "input_bit_width" d.inputBitWidth
    binPtIn := int "bin_pt_in" d.binPtIn
    coeffBitWidth := nat "coeff_bit_width" d.coeffBitWidth
    addLatency := nat "add_latency" d.addLatency
    multLatency := nat "mult_latency" d.multLatency
    convLatency := nat "conv_latency" (if small then 2 else d.convLatency)
    bramLatency := nat "bram_latency" d.bramLatency
    addPipeLatency := nat "add_pipe_latency" d.addPipeLatency
    multPipeLatency := nat "mult_pipe_latency" d.multPipeLatency
    coeffsBitLimit := nat "coeffs_bit_limit" d.coeffsBitLimit
    coeffSharing := onv "coeff_sharing" d.coeffSharing
    coeffDecimation := onv "coeff_decimation" d.coeffDecimation
    coeffGeneration := onv "coeff_generation" d.coeffGeneration
    calBits := nat "cal_bits" d.calBits
    nBitsRotation := nat "n_bits_rotation" d.nBitsRotation
    floatingPoint := onv "floating_point" d.floatingPoint
    maxFanout := nat "max_fanout" d.maxFanout
    useHdl := onv "use_hdl" d.useHdl
    useEmbedded := onv "use_embedded" (if small then false else d.useEmbedded)
    quantization := str "quantization" d.quantization
    overflow := str "overflow" d.overflow
    async := onv "async" d.async }

end Casper.Blocks
