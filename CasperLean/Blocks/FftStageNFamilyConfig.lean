import CasperLean.Blocks.ButterflyDirectFamilyChildren

/-!
Resolved scalar mask requests for `casper_library_ffts/fft_stage_n`, SID20,
at xzackli/mlib_devel 6989d899. Inputs are evaluated scalar mask values.
Empty requests precede format validation. Arithmetic outside the exact drawing
domain is distinguished from a source error and from a concrete child result.
-/

namespace Casper.Blocks.FftStageNFamily

structure Parameters where
  nInputs : Int := 3
  fftSize : Int := 5
  fftStage : Int := 5
  inputBitWidth : Int := 18
  binPtIn : Int := 17
  coeffBitWidth : Int := 18
  floating : Bool := false
  floatSelection : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  bitgrowth : Bool := false
  downshift : Bool := false
  async : Bool := false
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 1
  convLatency : Int := 1
  addPipeLatency : Int := 0
  multPipeLatency : Int := 0
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Wrap"
  delaysBram : Bool := true
  coeffsBitLimit : Int := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  maxFanout : Int := 1
  useHdl : Bool := false
  useEmbedded : Bool := false
  hardcodeShifts : Bool := false
  dsp48Adders : Bool := false
  deriving DecidableEq

/-- Resolved-mask adapter to numeric fallback values. Literal MATLAB character
rows are not asserted equal to resolved Booleans/radio indices. -/
def initializerDefaults : Parameters := {}

def libraryDefaults : Parameters :=
  { nInputs := 0, fftSize := 4, fftStage := 4, bramLatency := 2,
    delaysBram := false, maxFanout := 4 }

def publicMaskParameters : List String :=
  ["n_inputs", "FFTSize", "FFTStage", "input_bit_width", "bin_pt_in",
   "coeff_bit_width", "async", "floating_point", "float_type", "exp_width",
   "frac_width", "add_latency", "mult_latency", "bram_latency", "conv_latency",
   "add_pipe_latency", "mult_pipe_latency", "quantization", "overflow",
   "delays_bram", "coeffs_bit_limit", "coeff_sharing", "coeff_decimation",
   "max_fanout", "use_hdl", "use_embedded", "bitgrowth", "hardcode_shifts",
   "downshift", "dsp48_adders"]

def maskQuantizationOptions : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def maskOverflowOptions : List String := ["Wrap", "Saturate", "Error"]

def exponentBits (p : Parameters) : Int := if p.floatSelection = 2 then p.expWidth else 8

def fractionBits (p : Parameters) : Int := if p.floatSelection = 2 then p.fracWidth else 24

def floatingComponentWidth (p : Parameters) : Int := exponentBits p + fractionBits p

def effectiveWidth (p : Parameters) : Int :=
  if p.floating then floatingComponentWidth p else p.inputBitWidth

def effectiveBinPt (p : Parameters) : Int :=
  if p.floating then 0 else if p.binPtIn = -1 then p.inputBitWidth - 1 else p.binPtIn

def stageGap (p : Parameters) : Int := p.fftSize - p.fftStage

/-- Only used as a source depth on the nonnegative-gap domain. -/
def delayDepth (p : Parameters) : Nat := 2 ^ (stageGap p).toNat

def dataPathWidth (p : Parameters) : Int := effectiveWidth p * p.nInputs * 2

def effectiveBram (p : Parameters) : Bool :=
  p.delaysBram && decide (delayDepth p ≠ 1 ∧ 1 ≤ p.bramLatency ∧
    p.bramLatency ≤ (delayDepth p : Int))

def bramComp (p : Parameters) : Nat :=
  if effectiveBram p then p.bramLatency.toNat else 0

def muxLatency (p : Parameters) : Nat := if dataPathWidth p ≤ 200 then 1 else 2

def minFanLatency (p : Parameters) : Nat := if p.maxFanout ≤ 1 then 1 else 0

/-- Source's initial BRAM width estimate, before child layout coarsening. -/
def initialBramWordWidth (p : Parameters) : Nat :=
  if 14 ≤ stageGap p then 1
  else if 13 ≤ stageGap p then 2
  else if 12 ≤ stageGap p then 4
  else if 11 ≤ stageGap p then 9
  else if 10 ≤ stageGap p then 18
  else 36

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

def initialBramCount (p : Parameters) : Nat :=
  ceilDiv (dataPathWidth p).toNat (initialBramWordWidth p)

/-- Child bus_single_port_ram's source height test and width escalation. -/
def ramLayoutFits (dataBits wordWidth : Nat) : Prop :=
  ceilDiv dataBits wordWidth * 40 ≤ 8192

instance ramLayoutFitsDecidable (dataBits wordWidth : Nat) :
    Decidable (ramLayoutFits dataBits wordWidth) := by
  unfold ramLayoutFits
  infer_instance

/-- The fixed speed-optimized search either finds a legal width or raises
the layout error at 36. At depth above 2^17 the wrapper instead delegates
to the banked dual core with equal A/B widths, A active and B idle. -/
def tileWidths : List Nat := [1, 2, 4, 9, 18, 36]

def shallowLayout (bits start : Nat) : Option Nat :=
  tileWidths.find? fun w => decide (start ≤ w ∧ ramLayoutFits bits w)

def bankFits (p : Parameters) (w : Nat) : Bool :=
  let tiles := ceilDiv (dataPathWidth p).toNat w
  let reps := ceilDiv tiles p.maxFanout.toNat
  let span := max tiles reps
  let ports := 2 * tiles + 6 * reps
  let spacing := min 10 (max 1 (4096 / ports))
  let height := 20 + max (400 + spacing * ports)
    (max (40 + 95 * min 128 span) (2 * (10 * tiles + 40)))
  let width := 560 + 220 * ((span - 1) / 128)
  decide (tiles * 55 ≤ 32768 ∧
    ceilDiv (delayDepth p) 131072 ≤ (24767 / height) * (32317 / width))

def selectedLayout (p : Parameters) : Option Nat :=
  if 131072 < delayDepth p then tileWidths.find? (bankFits p)
  else shallowLayout (dataPathWidth p).toNat (initialBramWordWidth p)

theorem oversized_bram_layout_exceeds_height (dataBits : Nat) (h : 7344 < dataBits) :
    ¬ ramLayoutFits dataBits 36 := by
  simp only [ramLayoutFits, ceilDiv]
  omega

theorem shallow_layout_complete (bits start : Nat) (hs : start ≤ 36) :
    shallowLayout bits start = none ↔ 7344 < bits := by
  rw [shallowLayout, List.find?_eq_none]
  constructor
  · intro h
    have hb := h 36 (by decide)
    simp [hs, ramLayoutFits, ceilDiv] at hb
    omega
  · intro hb w hw
    simp [tileWidths] at hw
    have hf : ¬ ramLayoutFits bits w := by
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [ramLayoutFits, ceilDiv] <;> omega
    simp [hf]

theorem oversized_bram_layout_rejected (p : Parameters) (hd : delayDepth p ≤ 131072)
    (h : 7344 < dataPathWidth p) : selectedLayout p = none := by
  have hs : initialBramWordWidth p ≤ 36 := by
    unfold initialBramWordWidth
    repeat
      first | split | decide
  rw [selectedLayout, ite_eq_right (by omega : ¬131072 < delayDepth p)]
  exact (shallow_layout_complete _ _ hs).mpr (by omega)

/-- Bounded executable least-power search. The effective base is at least two;
the target itself bounds the required exponent for positive integral targets.
This exact integer formulation does not assert IEEE/MATLAB log2 equivalence. -/
def powerCeilingAux (base target : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, power =>
      if target ≤ power then 0
      else 1 + powerCeilingAux base target fuel (power * base)

def ceilingLog (base target : Nat) : Nat :=
  powerCeilingAux (max 2 base) target (target + 1) 1

theorem powers_dominate_successors (base exponent : Nat) (hb : 2 ≤ base) :
    exponent + 1 ≤ base ^ exponent := by
  induction exponent with
  | zero => simp
  | succ exponent ih =>
      rw [Nat.pow_succ]
      have hm := Nat.mul_le_mul ih hb
      omega

theorem powerCeilingAux_reaches (base target fuel power : Nat)
    (h : target ≤ power * base ^ fuel) :
    target ≤ power * base ^ (powerCeilingAux base target fuel power) := by
  induction fuel generalizing power with
  | zero => simpa [powerCeilingAux] using h
  | succ fuel ih =>
      by_cases ht : target ≤ power
      · simp [powerCeilingAux, ht]
      · have hr : target ≤ (power * base) * base ^ fuel := by
          simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
        have result := ih (power * base) hr
        simpa [powerCeilingAux, ht, Nat.pow_add, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm] using result

theorem powerCeilingAux_minimal (base target fuel power k : Nat)
    (h : k < powerCeilingAux base target fuel power) : power * base ^ k < target := by
  induction fuel generalizing power k with
  | zero => simp [powerCeilingAux] at h
  | succ fuel ih =>
      by_cases ht : target ≤ power
      · simp [powerCeilingAux, ht] at h
      · simp only [powerCeilingAux, ite_eq_right ht] at h
        cases k with
        | zero => simpa using Nat.lt_of_not_ge ht
        | succ k =>
            have hk : k < powerCeilingAux base target fuel (power * base) := by omega
            have result := ih (power * base) k hk
            simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using result

/-- Independent least-exponent characterization of the integer fanout planner. -/
theorem ceilingLog_spec (base target : Nat) :
    target ≤ (max 2 base) ^ ceilingLog base target ∧
    ∀ k < ceilingLog base target, (max 2 base) ^ k < target := by
  constructor
  · have hp := powers_dominate_successors (max 2 base) (target + 1)
      (Nat.le_max_left 2 base)
    have bound : target ≤ 1 * (max 2 base) ^ (target + 1) := by omega
    simpa [ceilingLog] using powerCeilingAux_reaches (max 2 base) target (target + 1) 1 bound
  · intro k hk
    simpa [ceilingLog] using powerCeilingAux_minimal (max 2 base) target (target + 1) 1 k hk

def fanLoad (p : Parameters) : Nat :=
  if effectiveBram p then initialBramCount p else p.nInputs.toNat

def fanLatency (p : Parameters) : Nat :=
  max (minFanLatency p) (ceilingLog p.maxFanout.toNat (fanLoad p) - 1)

def coefficientIndices (p : Parameters) : List Int :=
  if p.fftStage = 1 then [0]
  else (List.range (2 ^ (p.fftStage - 1).toNat)).map Int.ofNat

/-- Every parameter supplied by fft_stage_n_init.m:485--514. The source fixes
biplex, coeff_generation, cal_bits, and n_bits_rotation. -/
def butterflyParameters (p : Parameters) : Casper.ButterflyDirectFamily.Parameters :=
  { nInputs := p.nInputs, biplex := true, fftSize := p.fftSize,
    coeffs := coefficientIndices p, stepPeriod := stageGap p,
    coeffBitWidth := p.coeffBitWidth, inputBitWidth := effectiveWidth p,
    binPtIn := effectiveBinPt p, bitgrowth := p.bitgrowth,
    downshift := p.downshift, floating := p.floating,
    floatSelection := if p.floatSelection = 2 then 2 else 1,
    expWidth := exponentBits p, fracWidth := fractionBits p, async := p.async,
    addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    addPipeLatency := p.addPipeLatency, multPipeLatency := p.multPipeLatency,
    quantization := p.quantization, overflow := p.overflow,
    coeffsBitLimit := p.coeffsBitLimit, coeffSharing := p.coeffSharing,
    coeffDecimation := p.coeffDecimation, coeffGeneration := false,
    calBits := 1, rotationBits := 25, maxFanout := p.maxFanout,
    useHdl := p.useHdl, useEmbedded := p.useEmbedded,
    hardcodeShifts := p.hardcodeShifts, dsp48Adders := p.dsp48Adders }

structure Port where
  number : Nat
  name : String
  deriving DecidableEq

def inputPorts (p : Parameters) : List Port :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else [⟨1, "in1"⟩, ⟨2, "in2"⟩, ⟨3, "of_in"⟩, ⟨4, "sync"⟩, ⟨5, "shift"⟩] ++
    if p.async then [⟨6, "en"⟩] else []

def outputPorts (p : Parameters) : List Port :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else [⟨1, "out1"⟩, ⟨2, "out2"⟩, ⟨3, "of"⟩, ⟨4, "sync_out"⟩] ++
    if p.async then [⟨5, "dvalid"⟩] else []

def commonSourceNodes : List String :=
  ["in1", "in2", "of_in", "sync", "shift", "din0", "dsync0", "counter",
   "slice1", "mux1", "mux0", "dmux0", "dsync1", "delay0", "delay1",
   "sync_delay", "slice0", "butterfly_direct", "logical1", "out1", "out2",
   "of", "sync_out"]

def commonSourceWires : List (String × String) :=
  [("in1/1", "din0/1"), ("sync/1", "dsync0/1"),
   ("counter/1", "slice1/1"), ("slice1/1", "mux1/1"),
   ("slice1/1", "mux0/1"), ("mux0/1", "dmux0/1"),
   ("delay0/1", "mux1/3"), ("delay0/1", "mux0/2"),
   ("dsync1/1", "sync_delay/1"), ("shift/1", "slice0/1"),
   ("slice0/1", "butterfly_direct/4"), ("delay1/1", "butterfly_direct/1"),
   ("dmux0/1", "butterfly_direct/2"), ("of_in/1", "logical1/2"),
   ("butterfly_direct/3", "logical1/1"), ("butterfly_direct/1", "out1/1"),
   ("butterfly_direct/2", "out2/1"), ("logical1/1", "of/1"),
   ("butterfly_direct/4", "sync_out/1")]

def storageSourceWires (p : Parameters) : List (String × String) :=
  if effectiveBram p then
    [("dsync0/1", "dsync2/1"), ("dsync2/1", "dsync1/1"),
     ("dsync2/1", "counter/1"), ("din0/1", "din1/1"),
     ("din1/1", "mux1/2"), ("din1/1", "mux0/3"),
     ("addr0/1", "delay0/1"), ("addr1/1", "delay1/1"),
     ("in2/1", "delay0/2"), ("mux1/1", "delay1/2")] ++
    if p.async then
      [("en/1", "addr0/1"), ("bus_expand1/4", "addr1/1"),
       ("en/1", "delay0/3"), ("bus_expand1/1", "delay1/3")]
    else [("we0/1", "delay0/3"), ("we1/1", "delay1/3")]
  else
    [("din0/1", "mux1/2"), ("din0/1", "mux0/3"),
     ("dsync0/1", "dsync1/1"), ("dsync0/1", "counter/1"),
     ("in2/1", "din2/1"), ("din2/1", "delay0/1"),
     ("mux1/1", "dmux1/1"), ("dmux1/1", "delay1/1")] ++
    if p.async then
      [("en/1", "den0/1"), ("den0/1", "delay0/2"),
       ("bus_expand1/1", "den1/1"), ("den1/1", "delay1/2")]
    else []

def controlSourceWires (p : Parameters) : List (String × String) :=
  if p.async then
    [("en/1", "en_replicate0/1"), ("en_replicate0/1", "bus_expand0/1"),
     ("bus_expand0/1", "counter/2"), ("bus_expand0/2", "en_replicate1/1"),
     ("en_replicate1/1", "bus_expand1/1"), ("sync_delay/1", "logical0/1"),
     ("bus_expand1/3", "logical0/2"), ("bus_expand1/3", "delay4/1"),
     ("bus_expand1/2", "sync_delay/2"), ("delay4/1", "butterfly_direct/5"),
     ("logical0/1", "butterfly_direct/3"), ("butterfly_direct/5", "dvalid/1")]
  else [("sync_delay/1", "butterfly_direct/3")]

def sourceWires (p : Parameters) : List (String × String) :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else commonSourceWires ++ storageSourceWires p ++ controlSourceWires p

def sourceNodes (p : Parameters) : List String :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else commonSourceNodes ++
    (if effectiveBram p then ["dsync2", "din1", "addr0", "addr1"] ++
      if p.async then [] else ["we0", "we1"]
     else ["din2", "dmux1"] ++ if p.async then ["den0", "den1"] else []) ++
    if p.async then ["en", "en_replicate0", "bus_expand0", "en_replicate1",
      "bus_expand1", "logical0", "delay4", "dvalid"] else []

def validFormat (p : Parameters) : Prop :=
  (p.floating = true ∧ p.floatSelection = 2) → 0 < p.expWidth ∧ 0 < p.fracWidth

instance validFormatDecidable (p : Parameters) : Decidable (validFormat p) := by
  unfold validFormat
  infer_instance

/-- Exact integer representation of the stage dimensions, products and
coefficient indices. MATLAB log rounding and string conversion are separate. -/
def ExactDrawing (p : Parameters) : Prop :=
  stageGap p ≤ 53 ∧ p.fftStage ≤ 54 ∧ p.maxFanout ≤ 2^53 ∧
  p.bramLatency.natAbs ≤ 2^53 ∧ dataPathWidth p ≤ 2^53 ∧
  (effectiveBinPt p).natAbs ≤ 2^53

instance exactDrawingDecidable (p : Parameters) : Decidable (ExactDrawing p) := by
  unfold ExactDrawing
  infer_instance

def Geometry (p : Parameters) : Prop :=
  0 < p.nInputs ∧ 0 < effectiveWidth p ∧ 1 ≤ p.fftStage ∧
    p.fftStage ≤ p.fftSize ∧ 0 ≤ p.maxFanout ∧ validFormat p ∧ ExactDrawing p

instance geometryDecidable (p : Parameters) : Decidable (Geometry p) := by
  unfold Geometry
  infer_instance

def MemoryLegal (p : Parameters) : Prop :=
  effectiveBram p = true →
    0 < p.bramLatency ∧ 0 < p.maxFanout ∧ 0 < stageGap p ∧
    dataPathWidth p < 2^53 ∧ (effectiveBinPt p).natAbs < 2^53 ∧
    (selectedLayout p).isSome = true

instance memoryLegalDecidable (p : Parameters) : Decidable (MemoryLegal p) := by
  unfold MemoryLegal
  infer_instance

structure ParentConfig where
  source : Parameters
  geometry : Geometry source
  memoryLegal : MemoryLegal source

structure Config extends ParentConfig where
  butterfly : Casper.ButterflyDirectFamily.Config
  bfReady : Casper.ButterflyDirectFamily.resolve (butterflyParameters source) = .ready butterfly

def Config.depth (c : Config) : Nat := delayDepth c.source
def Config.fan (c : Config) : Nat := fanLatency c.source
def Config.bram (c : Config) : Nat := bramComp c.source
def Config.mux (c : Config) : Nat := muxLatency c.source
def Config.lanes (c : Config) : Nat := c.source.nInputs.toNat
def Config.componentWidth (c : Config) : Nat := (effectiveWidth c.source).toNat
def Config.busWidth (c : Config) : Nat := (dataPathWidth c.source).toNat

inductive Boundary
  | nonpositiveLanes (value : Int)
  | nonpositiveInputWidth (value : Int)
  | stageOutsideResolvedRange (size stage : Int)
  | nonrealFanoutLogarithm (value : Int)
  | invalidCustomDimensions
  | inexactDrawing
  | zeroBramReplicationDivisor
  | unsupportedRamOffsets
  deriving DecidableEq

inductive Resolution
  | empty
  | modelBoundary (reason : Boundary)
  | ramLayoutError (dataBits : Int)
  | childResult (result : Casper.ButterflyDirectFamily.Resolution)
  | ready (config : Config)

/-- Diagnostic partition for geometry outside the resolved scalar constructor.
This is deliberately not described as MATLAB's order of thrown errors. -/
def geometryBoundary (p : Parameters) : Boundary :=
  if p.nInputs ≤ 0 then .nonpositiveLanes p.nInputs
  else if ¬validFormat p then .invalidCustomDimensions
  else if effectiveWidth p ≤ 0 then .nonpositiveInputWidth (effectiveWidth p)
  else if p.fftStage < 1 ∨ p.fftSize < p.fftStage then
    .stageOutsideResolvedRange p.fftSize p.fftStage
  else if p.maxFanout < 0 then .nonrealFanoutLogarithm p.maxFanout
  else .inexactDrawing

def resolveChild (parent : ParentConfig) : Resolution :=
  match hb : Casper.ButterflyDirectFamily.resolve (butterflyParameters parent.source) with
  | .ready child => .ready { toParentConfig := parent, butterfly := child, bfReady := hb }
  | other => .childResult other

/-- RAM0 is constructed before the butterfly. Parent memory obstructions are
therefore retained before dispatching to the concrete accepted child resolver. -/
def resolveMemory (p : Parameters) (hg : Geometry p) : Resolution :=
  if hm : MemoryLegal p then resolveChild { source := p, geometry := hg, memoryLegal := hm }
  else if p.maxFanout = 0 then .modelBoundary .zeroBramReplicationDivisor
  else if 2^53 ≤ dataPathWidth p ∨ 2^53 ≤ (effectiveBinPt p).natAbs then
    .modelBoundary .unsupportedRamOffsets
  else .ramLayoutError (dataPathWidth p)

def resolve (p : Parameters) : Resolution :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then .empty
  else if hg : Geometry p then resolveMemory p hg
  else .modelBoundary (geometryBoundary p)

theorem configurations_exhaustive (p : Parameters) :
    resolve p = .empty ∨
    (∃ reason, resolve p = .modelBoundary reason) ∨
    (∃ bits, resolve p = .ramLayoutError bits) ∨
    (∃ child, resolve p = .childResult child) ∨
    ∃ c, resolve p = .ready c := by
  cases h : resolve p with
  | empty => exact .inl rfl
  | modelBoundary reason => exact .inr (.inl ⟨reason, rfl⟩)
  | ramLayoutError bits => exact .inr (.inr (.inl ⟨bits, rfl⟩))
  | childResult child => exact .inr (.inr (.inr (.inl ⟨child, rfl⟩)))
  | ready c => exact .inr (.inr (.inr (.inr ⟨c, rfl⟩)))

theorem public_mask_inventory_complete : publicMaskParameters.length = 30 := by decide

theorem library_default_is_empty : resolve libraryDefaults = .empty := by rfl

theorem empty_has_no_ports (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    inputPorts p = [] ∧ outputPorts p = [] := by simp [inputPorts, outputPorts, h]

theorem empty_has_no_graph (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    sourceNodes p = [] ∧ sourceWires p = [] := by simp [sourceNodes, sourceWires, h]

theorem public_port_counts (p : Parameters) (h : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) :
    (inputPorts p).length = (if p.async then 6 else 5) ∧
    (outputPorts p).length = (if p.async then 5 else 4) := by
  cases ha : p.async <;> simp [inputPorts, outputPorts, h, ha]

theorem resolve_empty_priority (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    resolve p = .empty := by simp [resolve, h]

theorem initializer_library_default_differences :
    initializerDefaults.nInputs = 3 ∧ libraryDefaults.nInputs = 0 ∧
    initializerDefaults.fftSize = 5 ∧ libraryDefaults.fftSize = 4 ∧
    initializerDefaults.bramLatency = 1 ∧ libraryDefaults.bramLatency = 2 ∧
    initializerDefaults.delaysBram = true ∧ libraryDefaults.delaysBram = false ∧
    initializerDefaults.maxFanout = 1 ∧ libraryDefaults.maxFanout = 4 := by decide

theorem source_binary_point_repair (p : Parameters) :
    effectiveBinPt { p with binPtIn := -1 } = if p.floating then 0 else p.inputBitWidth - 1 := by
  simp [effectiveBinPt]

theorem butterfly_parameter_mapping (p : Parameters) :
    (butterflyParameters p).nInputs = p.nInputs ∧
    (butterflyParameters p).coeffs = coefficientIndices p ∧
    (butterflyParameters p).stepPeriod = stageGap p ∧
    (butterflyParameters p).binPtIn = effectiveBinPt p ∧
    (butterflyParameters p).biplex = true ∧
    (butterflyParameters p).coeffGeneration = false ∧
    (butterflyParameters p).calBits = 1 ∧
    (butterflyParameters p).rotationBits = 25 := by simp [butterflyParameters]

theorem first_stage_child (p : Parameters) :
    Casper.ButterflyDirectFamily.twiddleKind (butterflyParameters { p with fftStage := 1 }) = .passThrough := by
  simp [butterflyParameters, coefficientIndices, Casper.ButterflyDirectFamily.twiddleKind]

theorem second_stage_child (p : Parameters) :
    Casper.ButterflyDirectFamily.twiddleKind (butterflyParameters { p with fftStage := 2 }) = .stageTwo := by
  simp [butterflyParameters, coefficientIndices, Casper.ButterflyDirectFamily.twiddleKind,
    stageGap, List.range, List.range.loop]

theorem Config.positiveLanes (c : Config) : 0 < c.source.nInputs := c.geometry.1

theorem Config.positiveWidth (c : Config) : 0 < effectiveWidth c.source := c.geometry.2.1

theorem Config.stageRange (c : Config) :
    1 ≤ c.source.fftStage ∧ c.source.fftStage ≤ c.source.fftSize :=
  ⟨c.geometry.2.2.1, c.geometry.2.2.2.1⟩

theorem Config.nonnegativeFanout (c : Config) : 0 ≤ c.source.maxFanout :=
  c.geometry.2.2.2.2.1

theorem Config.nonnegativeGap (c : Config) : 0 ≤ stageGap c.source := by
  have h := c.stageRange
  simp only [stageGap]
  omega

theorem Config.positiveDepth (c : Config) : 0 < c.depth := by
  exact Nat.pow_pos (by decide)

theorem Config.memoryFinite (c : Config) (h : effectiveBram c.source = true) :
    ∃ w, selectedLayout c.source = some w :=
  Option.isSome_iff_exists.mp (c.memoryLegal h).2.2.2.2.2

theorem Config.shallowWidth (c : Config) (h : effectiveBram c.source = true)
    (hd : delayDepth c.source ≤ 131072) : dataPathWidth c.source ≤ 7344 := by
  obtain ⟨w, hw⟩ := c.memoryFinite h
  apply Int.le_of_not_gt
  intro hb
  rw [oversized_bram_layout_rejected _ hd hb] at hw
  contradiction

theorem Config.memoryAddressWidth (c : Config) (h : effectiveBram c.source = true) :
    0 < stageGap c.source := (c.memoryLegal h).2.2.1

theorem Config.nonnegativeBramLatency (c : Config) (h : effectiveBram c.source = true) :
    0 ≤ c.source.bramLatency := Int.le_of_lt (c.memoryLegal h).1

theorem Config.positiveRamFanout (c : Config) (h : effectiveBram c.source = true) :
    0 < c.source.maxFanout := (c.memoryLegal h).2.1

theorem ready_child_is_concrete (c : Config) :
    Casper.ButterflyDirectFamily.resolve (butterflyParameters c.source) = .ready c.butterfly := c.bfReady

theorem resolveChild_source (parent : ParentConfig) (c : Config)
    (h : resolveChild parent = .ready c) : c.source = parent.source := by
  unfold resolveChild at h
  split at h <;> cases h <;> rfl

theorem resolveMemory_source (p : Parameters) (hg : Geometry p) (c : Config)
    (h : resolveMemory p hg = .ready c) : c.source = p := by
  unfold resolveMemory at h
  split at h
  · exact resolveChild_source _ _ h
  · split at h
    · contradiction
    · split at h <;> contradiction

theorem resolve_source (p : Parameters) (c : Config) (h : resolve p = .ready c) :
    c.source = p := by
  unfold resolve at h
  split at h
  · contradiction
  · split at h
    · exact resolveMemory_source _ _ _ h
    · contradiction

theorem mux_latency_partition (p : Parameters) : muxLatency p = 1 ∨ muxLatency p = 2 := by
  unfold muxLatency
  split <;> simp

theorem floating_width_and_child (p : Parameters) (hf : p.floating = true) :
    dataPathWidth p = (exponentBits p + fractionBits p) * p.nInputs * 2 ∧
    (butterflyParameters p).inputBitWidth = exponentBits p + fractionBits p ∧
    (butterflyParameters p).expWidth = exponentBits p ∧
    (butterflyParameters p).fracWidth = fractionBits p ∧
    (butterflyParameters p).binPtIn = 0 := by
  simp [dataPathWidth, effectiveWidth, floatingComponentWidth, effectiveBinPt, butterflyParameters, hf]

theorem bram_selection_exact (p : Parameters) :
    effectiveBram p = true ↔ p.delaysBram = true ∧ delayDepth p ≠ 1 ∧
      1 ≤ p.bramLatency ∧ p.bramLatency ≤ (delayDepth p : Int) := by
  simp [effectiveBram]

theorem bram_address_positive (p : Parameters) (h : effectiveBram p = true) :
    0 < stageGap p ∧ 0 < p.bramLatency := by
  obtain ⟨_, hd, hl, _⟩ := (bram_selection_exact p).mp h
  constructor
  · apply Int.lt_of_not_ge
    intro hn
    exact hd (by simp [delayDepth, Int.toNat_of_nonpos hn])
  · omega

theorem one_word_uses_distributed (p : Parameters) (h : p.fftStage = p.fftSize) :
    effectiveBram p = false ∧ bramComp p = 0 := by
  simp [bramComp, effectiveBram, delayDepth, stageGap, h]

theorem bram_latency_boundaries :
    effectiveBram { initializerDefaults with fftStage := 4, bramLatency := 2 } = true ∧
    effectiveBram { initializerDefaults with fftStage := 4, bramLatency := 3 } = false ∧
    effectiveBram { initializerDefaults with fftStage := 4, bramLatency := 0 } = false := by decide

theorem mux_width_boundary :
    muxLatency { initializerDefaults with nInputs := 1, inputBitWidth := 100 } = 1 ∧
    muxLatency { initializerDefaults with nInputs := 1, inputBitWidth := 101 } = 2 := by decide

theorem floating_default_buffer_match :
    dataPathWidth { initializerDefaults with nInputs := 1, floating := true } = 64 ∧
    effectiveWidth { initializerDefaults with floating := true } = 32 := by decide

theorem popup_error_decodes : Casper.ButterflyDirectFamily.overflowCode "Error" = some 2 := by decide

theorem nonempty_negative_lane_is_boundary :
    resolve { initializerDefaults with nInputs := -1 } =
      .modelBoundary (.nonpositiveLanes (-1)) := by rfl

theorem zero_size_precedes_negative_lanes :
    resolve { initializerDefaults with nInputs := -1, fftSize := 0 } = .empty := by rfl

theorem wide_bram_constructor_rejects :
    resolve { initializerDefaults with
      nInputs := 205, fftSize := 4, fftStage := 1,
      inputBitWidth := 18, bramLatency := 1, maxFanout := 4 } =
      .ramLayoutError 7380 := by rfl

theorem depth_one_bram_fallback :
    effectiveBram initializerDefaults = false ∧ MemoryLegal initializerDefaults := by decide

inductive StageClass
  | first | second | later
  deriving DecidableEq

def stageNumber : StageClass → Int
  | .first => 1
  | .second => 2
  | .later => 3

def witnessParameters (stage : StageClass) (memory async : Bool) : Parameters :=
  { nInputs := 1, fftSize := 4, fftStage := stageNumber stage,
    inputBitWidth := 3, binPtIn := 0, coeffBitWidth := 3,
    bitgrowth := true, bramLatency := 1, maxFanout := 4,
    delaysBram := memory, async := async, quantization := "Truncate" }

def resolvedWitnessConfig (p : Parameters) : Option Config :=
  match resolve p with
  | .ready c => some c
  | _ => none

theorem resolvedWitnessConfig_exists (p : Parameters)
    (h : (resolvedWitnessConfig p).isSome = true) :
    ∃ c, resolve p = .ready c := by
  unfold resolvedWitnessConfig at h
  cases hr : resolve p <;> simp_all

/-- Symbolic positive-size parent construction domain; concrete child resolution
and useful numeric execution are separate witnesses/theorems. -/
theorem positive_size_parent_domain (lanes width : Nat) (hl : 0 < lanes) (hw : 0 < width) :
    let p := { witnessParameters .first false false with
      nInputs := (lanes : Int), inputBitWidth := (width : Int) }
    ExactDrawing p → Geometry p ∧ MemoryLegal p := by
  intro p he
  exact ⟨⟨by simpa [p, witnessParameters] using hl,
    by simpa [p, effectiveWidth, witnessParameters] using hw, by exact Int.le_refl 1, by exact (by decide : (1:Int) ≤ 4),
    by exact (by decide : (0:Int) ≤ 4), by simp [p, validFormat, witnessParameters], he⟩,
    by simp [p, MemoryLegal, effectiveBram, witnessParameters]⟩

theorem all_memory_async_stage_classes_resolve
    (stage : StageClass) (memory async : Bool) :
    ∃ c, resolve (witnessParameters stage memory async) = .ready c := by
  apply resolvedWitnessConfig_exists
  cases stage <;> cases memory <;> cases async <;> decide +kernel

theorem two_lane_memory_async_stage_classes_resolve
    (stage : StageClass) (memory async : Bool) :
    ∃ c, resolve { witnessParameters stage memory async with nInputs := 2 } = .ready c := by
  apply resolvedWitnessConfig_exists
  cases stage <;> cases memory <;> cases async <;> decide +kernel

def floatingWitness (stage : StageClass) (custom memory async : Bool) : Parameters :=
  { witnessParameters stage memory async with
    floating := true, inputBitWidth := if custom then 7 else 32,
    floatSelection := if custom then 2 else 1, expWidth := 3, fracWidth := 4 }

theorem floating_memory_async_stage_classes_resolve
    (stage : StageClass) (custom memory async : Bool) :
    ∃ c, resolve (floatingWitness stage custom memory async) = .ready c := by
  apply resolvedWitnessConfig_exists
  cases stage <;> cases custom <;> cases memory <;> cases async <;> decide +kernel

theorem stale_fixed_width_ignored :
    ∃ c, resolve { floatingWitness .first false false false with inputBitWidth := 18 } =
      .ready c := by exact ⟨_, rfl⟩

theorem distributed_zero_fanout_is_represented :
    ∃ c, resolve { witnessParameters .first false false with maxFanout := 0 } =
      .ready c := by exact ⟨_, rfl⟩

def usefulFirstConfig : Config :=
  (resolvedWitnessConfig (witnessParameters .first false true)).get (by decide)

theorem useful_first_config_is_resolved :
    resolve (witnessParameters .first false true) = .ready usefulFirstConfig := by rfl

end Casper.Blocks.FftStageNFamily
