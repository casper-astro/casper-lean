import CasperLean.Blocks.BiplexCoreFamilyContract
import CasperLean.Blocks.BiplexCplxUnscramblerFamilyConfig

/-!
Resolved scalar-integer frontend for the pinned fft_biplex initializer.
Source errors, cache/library returns, child outcomes and explicit representation
boundaries remain distinct. No constructor carries a runtime correctness premise.
The child fields omitted by the wrapper are effective inputs: fresh defaults are
recorded, while reuse_block preserves pre-existing omitted fields.
-/

namespace Casper.Blocks.FftBiplexFamily

structure ChildDefaults where
  floating : Bool := false
  floatSelection : Int := 2
  expWidth : Int := 8
  fracWidth : Int := 24
  addPipeLatency : Int := 0
  multPipeLatency : Int := 0
  deriving DecidableEq

/-- Effective omitted mask fields on each independently reused expander.
Prefix validity is the resolved MATLAB isvarname result. -/
structure SplitterSettings where
  workspace : Bool := false
  modelAsWell : Bool := true
  prefixValid : Bool := true
  deriving DecidableEq

def SplitterSettings.prefixOK (s : SplitterSettings) : Bool := !s.workspace || s.prefixValid

def SplitterSettings.hasPorts (s : SplitterSettings) : Bool := !s.workspace || s.modelAsWell

/-- The 24 public controls, followed by explicitly resolved child context. -/
structure Parameters where
  nStreams : Int := 1
  nInputs : Int := 1
  fftSize : Int := 2
  inputBitWidth : Int := 18
  binPtIn : Int := 17
  coeffBitWidth : Int := 18
  async : Bool := false
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 1
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Saturate"
  delaysBitLimit : Int := 8
  coeffsBitLimit : Int := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  maxFanout : Int := 4
  multSpec : List Int := [2]
  bitgrowth : Bool := false
  maxBits : Int := 18
  hardcodeShifts : Bool := false
  shiftSchedule : List Int := [1, 1]
  dsp48Adders : Bool := false
  childDefaults : ChildDefaults := {}
  storageBram : Bool := false
  syncEnableDefault : Bool := true
  evenSplitter : SplitterSettings := {}
  oddSplitter : SplitterSettings := {}
  deriving DecidableEq

def splitterPrefixesOK (p : Parameters) : Bool := p.evenSplitter.prefixOK && p.oddSplitter.prefixOK

def splitterPortsOK (p : Parameters) : Bool := p.evenSplitter.hasPorts && p.oddSplitter.hasPorts

def initializerDefaults : Parameters := {}

def libraryDefaults : Parameters :=
  { fftSize := -1, binPtIn := -1 }

def publicMaskParameters : List String :=
  ["n_streams", "n_inputs", "FFTSize", "input_bit_width", "bin_pt_in",
   "coeff_bit_width", "async", "add_latency", "mult_latency", "bram_latency",
   "conv_latency", "quantization", "overflow", "coeffs_bit_limit",
   "delays_bit_limit", "coeff_sharing", "coeff_decimation", "max_fanout",
   "mult_spec", "bitgrowth", "max_bits", "hardcode_shifts", "shift_schedule",
   "dsp48_adders"]

def busCountInt (p : Parameters) : Int := p.nInputs * p.nStreams

def busCount (p : Parameters) : Nat := (busCountInt p).toNat

def effectiveBinPt (p : Parameters) : Int :=
  if p.binPtIn = -1 then p.inputBitWidth - 1 else p.binPtIn

def outputBits (p : Parameters) : Int :=
  if p.bitgrowth then min (p.inputBitWidth + p.fftSize) p.maxBits
  else p.inputBitWidth

/-- Normalize before validating retained entries, as in multiplier_specification. -/
def normalizedMultSpec (p : Parameters) : List Int :=
  BiplexCoreFamily.normalizeMultiplierSpec p.fftSize.toNat p.multSpec

def firstInvalid (p : Parameters) : Option Nat :=
  BiplexCoreFamily.multiplierStopIndex (normalizedMultSpec p)

def coreParameters (p : Parameters) : BiplexCoreFamily.Parameters :=
  { nInputs := busCountInt p, fftSize := p.fftSize,
    inputBitWidth := p.inputBitWidth, binPtIn := effectiveBinPt p,
    coeffBitWidth := p.coeffBitWidth,
    floating := p.childDefaults.floating,
    floatSelection := p.childDefaults.floatSelection,
    expWidth := p.childDefaults.expWidth, fracWidth := p.childDefaults.fracWidth,
    async := p.async, addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    addPipeLatency := p.childDefaults.addPipeLatency,
    multPipeLatency := p.childDefaults.multPipeLatency,
    quantization := p.quantization, overflow := p.overflow,
    delaysBitLimit := p.delaysBitLimit, coeffsBitLimit := p.coeffsBitLimit,
    coeffSharing := p.coeffSharing, coeffDecimation := p.coeffDecimation,
    maxFanout := p.maxFanout, multSpec := normalizedMultSpec p,
    bitgrowth := p.bitgrowth, maxBits := p.maxBits,
    hardcodeShifts := p.hardcodeShifts, shiftSchedule := p.shiftSchedule,
    dsp48Adders := p.dsp48Adders }

def unscramblerRaw (p : Parameters) : Casper.BiplexCplxUnscrambler.RawParameters :=
  ⟨p.fftSize, p.bramLatency, p.coeffsBitLimit, if p.async then "on" else "off"⟩

def unscramblerParameters (p : Parameters) : BiplexCplxUnscramblerP :=
  Casper.BiplexCplxUnscrambler.normalized (unscramblerRaw p) p.syncEnableDefault

/-- The legacy decimal concatenation survives exactly for singleton classes. -/
def dataPortName (stem : String) (stream lane : Nat) : String :=
  stem ++ toString stream ++ toString lane

def collision (p : Parameters) (s n : Nat) : Prop :=
  ∃ (t : Fin (p.nStreams.toNat)) (m : Fin (2 * p.nInputs.toNat)),
    (s ≠ t.val ∨ n ≠ m.val) ∧ dataPortName "" s n = dataPortName "" t.val m.val

instance collisionDecidable (p : Parameters) (s n : Nat) : Decidable (collision p s n) := by
  unfold collision
  infer_instance

def portLabel (p : Parameters) (stem : String) (s n : Nat) : String :=
  if collision p s n then stem ++ toString s ++ "_" ++ toString n
  else dataPortName stem s n

theorem separated_digits (a b c d : List Char)
    (ha : '_' ∉ a) (hc : '_' ∉ c)
    (eq : a ++ ('_' :: b) = c ++ ('_' :: d)) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simpa using eq
    | cons x xs =>
      have hx : '_' ≠ x := by simp_all
      simp [hx] at eq
  | cons y ys ih =>
    cases c with
    | nil =>
      have hy : y ≠ '_' := fun e => ha (by rw [e]; simp)
      simp [hy] at eq
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, ht⟩ := eq
      obtain ⟨rfl, rfl⟩ := ih xs (fun h => ha (List.mem_cons_of_mem _ h)) (fun h => hc (List.mem_cons_of_mem _ h)) ht
      exact ⟨rfl, rfl⟩

theorem port_label_injective (p : Parameters) (stem : String)
    (s t : Fin (p.nStreams.toNat)) (n m : Fin (2 * p.nInputs.toNat))
    (eq : portLabel p stem s.val n.val = portLabel p stem t.val m.val) :
    s.val = t.val ∧ n.val = m.val := by
  unfold portLabel at eq
  split at eq <;> split at eq
  · have digits := congrArg String.toList eq
    simp only [String.toList_append, Nat.toString_eq_repr, Nat.toList_repr,
      List.append_assoc, show "_".toList = ['_'] by rfl, List.singleton_append] at digits
    obtain ⟨hs, hn⟩ := separated_digits _ _ _ _ Nat.underscore_not_in_toDigits
      Nat.underscore_not_in_toDigits (List.append_cancel_left digits)
    constructor
    · simpa only [Nat.ofDigitChars_ten_toDigits] using
        congrArg (fun z => Nat.ofDigitChars 10 z 0) hs
    · simpa only [Nat.ofDigitChars_ten_toDigits] using
        congrArg (fun z => Nat.ofDigitChars 10 z 0) hn
  · have digits := congrArg String.toList eq
    simp only [dataPortName, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr,
      List.append_assoc] at digits
    have hu := congrArg (fun z : List Char => '_' ∈ z) (List.append_cancel_left digits)
    simp [Nat.underscore_not_in_toDigits, show "_".toList = ['_'] by rfl] at hu
  · have digits := congrArg String.toList eq
    simp only [dataPortName, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr,
      List.append_assoc] at digits
    have hu := congrArg (fun z : List Char => '_' ∈ z) (List.append_cancel_left digits)
    simp [Nat.underscore_not_in_toDigits, show "_".toList = ['_'] by rfl] at hu
  · rename_i hs _
    by_cases h : s.val = t.val ∧ n.val = m.val
    · exact h
    · apply False.elim
      refine hs ⟨t, m, by omega, ?_⟩
      simp [dataPortName, String.append_assoc] at eq ⊢
      exact eq

def dataName (p : Parameters) (stream lane : Nat) (output : Bool) : String :=
  portLabel p "pol" stream lane ++ if output then "_out" else "_in"

theorem data_name_injective (p : Parameters) (out : Bool)
    (s t : Fin p.nStreams.toNat) (n m : Fin (2 * p.nInputs.toNat))
    (eq : dataName p s n out = dataName p t m out) :
    s.val = t.val ∧ n.val = m.val :=
  by
    apply port_label_injective p "pol" s t n m
    have h := congrArg String.toList eq
    simp only [dataName, String.toList_append] at h
    exact String.toList_injective (List.append_cancel_right h)

def dataNames (p : Parameters) : List String :=
  (List.range p.nStreams.toNat).flatMap fun s =>
    (List.range (2 * p.nInputs.toNat)).flatMap fun n =>
      [dataName p s n false, dataName p s n true]

def flatLane (p : Parameters) (stream lane : Nat) : Nat :=
  stream * (2 * p.nInputs.toNat) + lane

def dataInputPort (p : Parameters) (stream lane : Nat) : Nat :=
  3 + flatLane p stream lane

def dataOutputPort (p : Parameters) (stream lane : Nat) : Nat :=
  2 + flatLane p stream lane

def busLane (p : Parameters) (stream lane : Nat) : Nat :=
  flatLane p stream lane / 2

def sourceDataWires (p : Parameters) : List (String × String) :=
  (List.range p.nStreams.toNat).flatMap fun s =>
    (List.range (2 * p.nInputs.toNat)).flatMap fun n =>
      [(dataName p s n false ++ "/1",
        (if n % 2 = 0 then "even_bussify/" else "odd_bussify/") ++
          toString (busLane p s n + 1)),
       ("pol" ++ toString (flatLane p s n % 2) ++ "_debus/" ++
          toString (busLane p s n + 1), dataName p s n true ++ "/1")]

def sourceFixedWires (p : Parameters) : List (String × String) :=
  [("sync/1", "biplex_core/1"), ("shift/1", "biplex_core/2"),
   ("even_bussify/1", "biplex_core/3"), ("odd_bussify/1", "biplex_core/4"),
   ("biplex_core/1", "biplex_cplx_unscrambler/3"),
   ("biplex_core/2", "biplex_cplx_unscrambler/1"),
   ("biplex_core/3", "biplex_cplx_unscrambler/2"), ("biplex_core/4", "of/1")] ++
  (if p.async then
    [("en/1", "biplex_core/5"), ("biplex_core/5", "biplex_cplx_unscrambler/4"),
     ("biplex_cplx_unscrambler/4", "dvalid/1")] else []) ++
  [("biplex_cplx_unscrambler/3", "sync_out/1"),
   ("biplex_cplx_unscrambler/1", "pol0_debus/1"),
   ("biplex_cplx_unscrambler/2", "pol1_debus/1")]

/-- Conditions concern construction and typed interface only; no hypothesis
asserts any desired value, state, event, timing or child correctness. -/
structure Config where
  source : Parameters
  core : BiplexCoreFamily.Config
  core_source : core.source = coreParameters source
  streams_pos : 0 < source.nStreams
  inputs_pos : 0 < source.nInputs
  fft_pos : 0 < source.fftSize
  input_pos : 0 < source.inputBitWidth
  bram_nonneg : 0 ≤ source.bramLatency
  output_pos : 0 < outputBits source
  child_fits : Casper.BiplexCplxUnscrambler.childFits (unscramblerRaw source)
  selectors_valid : firstInvalid source = none
  splitter_prefixes : splitterPrefixesOK source = true
  splitter_ports : splitterPortsOK source = true

def Config.unscrambler (c : Config) : BiplexCplxUnscramblerP :=
  unscramblerParameters c.source

inductive Boundary
  | negativeMultiplierSize
  | invalidMultiplier (stage : Nat)
  | unscramblerRejected
  | nonpositiveInputWidth
  | nonpositivePortLoops
  | missingSplitterPorts
  deriving DecidableEq

inductive Resolution
  | boundary (reason : Boundary)
  | splitterError (message : String)
  | coreResult (result : BiplexCoreFamily.Resolution)
  | ready (config : Config)

private theorem enabled_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

private theorem stage_at_index {p : BiplexCoreFamily.Parameters} {indices stages}
    (plan : BiplexCoreFamily.Planned p indices stages) :
    ∀ i ∈ indices, ∃ stage, BiplexCoreFamily.ReadyAt p i stage := by
  induction plan with
  | nil => simp
  | cons first _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with h | h
    · subst i
      exact ⟨_, first⟩
    · exact ih i h

private theorem stage_two_bram_nonnegative (p : Casper.ButterflyDirectFamily.Parameters)
    (tw : Casper.ButterflyDirectFamily.TwiddleConfig)
    (ready : Casper.ButterflyDirectFamily.TwiddleReady p tw)
    (kind : Casper.ButterflyDirectFamily.twiddleKind p = .stageTwo) : 0 ≤ p.bramLatency := by
  cases tw with
  | passThrough => simp [Casper.ButterflyDirectFamily.TwiddleReady, kind] at ready
  | coeffZero d => simp [Casper.ButterflyDirectFamily.TwiddleReady, kind] at ready
  | coeffOne d => simp [Casper.ButterflyDirectFamily.TwiddleReady, kind] at ready
  | quarterTurn c => simp [Casper.ButterflyDirectFamily.TwiddleReady, kind] at ready
  | general c => simp [Casper.ButterflyDirectFamily.TwiddleReady, kind] at ready
  | stageTwo c =>
    have src := Casper.ButterflyDirectFamily.stage_resolve_source _ _ ready.2
    have valid := c.legal.2.2.2.1
    rw [src] at valid
    exact valid

/-- Stage two already validates the read latency. Floating cores can override
the raw width, so the wrapper separately enforces its packing domain. -/
theorem ready_core_dimensions (c : BiplexCoreFamily.Config) :
    0 ≤ c.source.bramLatency := by
  have bound := c.sizeLowerBound
  · obtain ⟨second, bram, down, _, _, hr⟩ :=
      stage_at_index c.planning 1 (List.mem_range.mpr (by omega))
    let s := BiplexCoreFamily.stageParameters c.source 1 bram down
    have src : second.source = s := FftStageNFamily.resolve_source _ _ hr
    have bf : second.butterfly.source = FftStageNFamily.butterflyParameters s :=
      (Casper.ButterflyDirectFamily.resolve_source _ _ second.bfReady).trans
        (congrArg FftStageNFamily.butterflyParameters src)
    have kind : Casper.ButterflyDirectFamily.twiddleKind second.butterfly.source = .stageTwo :=
      (congrArg Casper.ButterflyDirectFamily.twiddleKind bf).trans
        (FftStageNFamily.second_stage_child s)
    have valid := stage_two_bram_nonnegative _ _ second.butterfly.twiddleReady kind
    rw [bf] at valid
    exact valid

/-- This classifier distinguishes an explicit source child error from a
representation boundary. Negative sizes are not relabeled as wrapper guards.
The latter are modeled separately by runInitializer's explicit argument probes. -/
def resolve (p : Parameters) : Resolution :=
  if p.fftSize < 0 then .boundary .negativeMultiplierSize
  else if hm : firstInvalid p = none then
    if busCountInt p ≤ 0 then .splitterError "Need one or more outputs!"
    else if ho : outputBits p ≤ 0 then .splitterError "Need non-zero output width!"
    else if hv : splitterPrefixesOK p = false then .splitterError "That is not a valid variable name!"
    else if hs : p.nStreams ≤ 0 then .boundary .nonpositivePortLoops
    else if hi : p.nInputs ≤ 0 then .boundary .nonpositivePortLoops
    else if hp : splitterPortsOK p = false then .boundary .missingSplitterPorts
    else if hn : 0 < p.inputBitWidth then
      match hc : BiplexCoreFamily.resolve (coreParameters p) with
      | .ready child =>
          have hsrc := BiplexCoreFamily.resolve_source (coreParameters p) child hc
          have dims : 0 ≤ p.bramLatency := by
            simpa only [hsrc, coreParameters] using ready_core_dimensions child
          have size : (2 : Int) ≤ p.fftSize := by simpa only [hsrc, coreParameters] using child.sizeLowerBound
          have hf : 0 < p.fftSize := by omega
          if fit : Casper.BiplexCplxUnscrambler.childFits (unscramblerRaw p) then
            .ready ⟨p, child, hsrc, by omega, by omega, hf, hn, dims,
              by omega, fit, hm, enabled_of_ne_false hv, enabled_of_ne_false hp⟩
          else .boundary .unscramblerRejected
      | .empty => .coreResult .empty
      | .fftTooSmall n => .coreResult (.fftTooSmall n)
      | .sourceFailure i reason => .coreResult (.sourceFailure i reason)
      | .childResult i result => .coreResult (.childResult i result)
    else .boundary .nonpositiveInputWidth
  else .boundary (.invalidMultiplier ((firstInvalid p).getD 0 + 1))

/-- None means omitted from varargin: get_var with no defaults returns NaN,
so it does not trigger the explicit-zero checks at source lines 56 and 62. -/
structure InitContext where
  library : Bool := false
  explicitFftSize : Option Int := none
  explicitInputs : Option Int := none
  hasStreamsMask : Bool := true
  emptyValueError : Bool := false
  cached : Bool := false
  correctMask : Bool := true
  deriving DecidableEq

inductive Initialization
  | libraryReturn
  | fftZeroError
  | inputsZeroError
  | oldBlockError
  | emptyValueError
  | cachedReturn
  | wrongMask
  | redraw (result : Resolution)

/-- The early probes and later defaulted lookups read the same two keys. -/
def effectiveParameters (context : InitContext) (p : Parameters) : Parameters :=
  { p with
    fftSize := context.explicitFftSize.getD initializerDefaults.fftSize
    nInputs := context.explicitInputs.getD initializerDefaults.nInputs }

def runInitializer (context : InitContext) (p : Parameters) : Initialization :=
  if context.library then .libraryReturn
  else if context.explicitFftSize = some 0 then .fftZeroError
  else if context.explicitInputs = some 0 then .inputsZeroError
  else if !context.hasStreamsMask then .oldBlockError
  else if context.emptyValueError then .emptyValueError
  else if context.cached then .cachedReturn
  else if context.correctMask then .redraw (resolve (effectiveParameters context p))
  else .wrongMask

theorem public_mask_inventory_complete : publicMaskParameters.length = 24 := by decide

theorem defaults_are_distinct :
    initializerDefaults.fftSize = 2 ∧ libraryDefaults.fftSize = -1 ∧
    initializerDefaults.binPtIn = 17 ∧ libraryDefaults.binPtIn = -1 := by decide

theorem inherited_core_fields (p : Parameters) :
    (coreParameters p).floating = p.childDefaults.floating ∧
    (coreParameters p).floatSelection = p.childDefaults.floatSelection ∧
    (coreParameters p).expWidth = p.childDefaults.expWidth ∧
    (coreParameters p).fracWidth = p.childDefaults.fracWidth ∧
    (coreParameters p).addPipeLatency = p.childDefaults.addPipeLatency ∧
    (coreParameters p).multPipeLatency = p.childDefaults.multPipeLatency :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_binary_point_repair (p : Parameters) :
    effectiveBinPt { p with binPtIn := -1 } = p.inputBitWidth - 1 := by
  simp [effectiveBinPt]

theorem width_growth_source_equation (p : Parameters) :
    outputBits { p with bitgrowth := true } = min (p.inputBitWidth + p.fftSize) p.maxBits ∧
    outputBits { p with bitgrowth := false } = p.inputBitWidth := ⟨rfl, rfl⟩

theorem core_public_parameter_mapping (p : Parameters) :
    (coreParameters p).nInputs = p.nInputs * p.nStreams ∧
    (coreParameters p).fftSize = p.fftSize ∧
    (coreParameters p).binPtIn = effectiveBinPt p ∧
    (coreParameters p).async = p.async ∧
    (coreParameters p).multSpec = normalizedMultSpec p := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem overflow_direct_source_wire (p : Parameters) :
    ("biplex_core/4", "of/1") ∈ sourceFixedWires p := by
  simp [sourceFixedWires]

theorem data_port_numbering (p : Parameters) (s n : Nat) :
    dataInputPort p s n = 3 + s * (2 * p.nInputs.toNat) + n ∧
    dataOutputPort p s n = 2 + s * (2 * p.nInputs.toNat) + n := by
  simp [dataInputPort, dataOutputPort, flatLane, Nat.add_assoc]

theorem data_parity_preserved (p : Parameters) (s n : Nat) :
    flatLane p s n % 2 = n % 2 := by
  unfold flatLane
  rw [show s * (2 * p.nInputs.toNat) = (s * p.nInputs.toNat) * 2 by
    rw [Nat.mul_comm 2, Nat.mul_assoc]]
  omega

def manyPorts : Parameters := { initializerDefaults with nStreams := 12, nInputs := 6 }

theorem distinct_source_names :
    dataName manyPorts 1 10 false ≠ dataName manyPorts 11 0 false ∧
    dataName manyPorts 1 10 true ≠ dataName manyPorts 11 0 true ∧
    dataInputPort { initializerDefaults with nStreams := 12, nInputs := 6 } 1 10 = 25 ∧
    dataInputPort { initializerDefaults with nStreams := 12, nInputs := 6 } 11 0 = 135 ∧
    dataOutputPort { initializerDefaults with nStreams := 12, nInputs := 6 } 1 10 = 24 ∧
    dataOutputPort { initializerDefaults with nStreams := 12, nInputs := 6 } 11 0 = 134 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  all_goals
    intro h
    have := data_name_injective manyPorts _ ⟨1, by decide⟩ ⟨11, by decide⟩
      ⟨10, by decide⟩ ⟨0, by decide⟩ h
    exact (by decide : (1 : Nat) ≠ 11) this.1

theorem library_precedes_explicit_zero (p : Parameters) :
    runInitializer
      { library := true, explicitFftSize := some 0, explicitInputs := some 0,
        hasStreamsMask := false } p = .libraryReturn := rfl

theorem explicit_fft_zero_precedes_other_checks (p : Parameters) :
    runInitializer
      { explicitFftSize := some 0, explicitInputs := some 0,
        hasStreamsMask := false, cached := true, correctMask := false } p = .fftZeroError := rfl

theorem explicit_inputs_zero_precedes_old_block (p : Parameters) :
    runInitializer { explicitInputs := some 0, hasStreamsMask := false } p = .inputsZeroError := rfl

theorem explicit_fft_zero_error (context : InitContext) (p : Parameters)
    (hl : context.library = false) (hf : context.explicitFftSize = some 0) :
    runInitializer context p = .fftZeroError := by
  simp [runInitializer, hl, hf]

theorem explicit_inputs_zero_error (context : InitContext) (p : Parameters)
    (hl : context.library = false) (hf : context.explicitFftSize ≠ some 0)
    (hi : context.explicitInputs = some 0) : runInitializer context p = .inputsZeroError := by
  simp [runInitializer, hl, hf, hi]

theorem old_block_precedes_cache (p : Parameters) :
    runInitializer { hasStreamsMask := false, cached := true } p = .oldBlockError := rfl

theorem cache_precedes_mask (p : Parameters) :
    runInitializer { cached := true, correctMask := false } p = .cachedReturn := rfl

theorem omitted_arguments_reach_resolved_redraw (p : Parameters) :
    runInitializer {} p = .redraw (resolve (effectiveParameters {} p)) := rfl

theorem omitted_probe_defaults (p : Parameters) :
    (effectiveParameters {} p).fftSize = 2 ∧ (effectiveParameters {} p).nInputs = 1 :=
  ⟨rfl, rfl⟩

theorem effective_probe_values (context : InitContext) (p : Parameters) :
    (effectiveParameters context p).fftSize = context.explicitFftSize.getD 2 ∧
    (effectiveParameters context p).nInputs = context.explicitInputs.getD 1 := ⟨rfl, rfl⟩

theorem omitted_fft_uses_fallback (context : InitContext) (p : Parameters)
    (h : context.explicitFftSize = none) : (effectiveParameters context p).fftSize = 2 := by
  rw [(effective_probe_values context p).1, h] <;> rfl

theorem resolved_zero_streams_reaches_splitter :
    resolve { initializerDefaults with nStreams := 0 } =
      .splitterError "Need one or more outputs!" := by rfl

theorem negative_mask_size_is_not_explicit_zero :
    runInitializer { explicitFftSize := some (-1), explicitInputs := some 1 } libraryDefaults =
      .redraw (.boundary .negativeMultiplierSize) := rfl

/-- The hypothetical direct call also distinguishes the mask sentinel from zero. -/
theorem negative_mask_core_if_called :
    BiplexCoreFamily.resolve (coreParameters libraryDefaults) = .fftTooSmall (-1) := by
  have hn : ¬ ((coreParameters libraryDefaults).nInputs = 0 ∨
      (coreParameters libraryDefaults).fftSize = 0) := by decide
  have hs : (coreParameters libraryDefaults).fftSize < 2 := by decide
  simp only [BiplexCoreFamily.resolve, dif_neg hn, dif_pos hs]
  rfl

theorem Config.busCount_positive (c : Config) : 0 < busCount c.source := by
  have hp : 0 < c.source.nInputs * c.source.nStreams :=
    Int.mul_pos c.inputs_pos c.streams_pos
  unfold busCount busCountInt
  omega

theorem Config.unscrambler_positive (c : Config) : 0 < c.unscrambler.FFTSize := by
  change 0 < c.source.fftSize.toNat
  have hp := c.fft_pos
  omega

/-- The count error precedes the width error, including mixed signs. Two
negative loop bounds can give a positive bus count but generate no ports. -/
theorem signed_count_error (p : Parameters) (hf : 0 ≤ p.fftSize) (hm : firstInvalid p = none)
    (hc : busCountInt p ≤ 0) :
    resolve p = .splitterError "Need one or more outputs!" := by
  simp [resolve, Int.not_lt.mpr hf, hm, hc]

theorem signed_width_error (p : Parameters) (hf : 0 ≤ p.fftSize) (hm : firstInvalid p = none)
    (hc : 0 < busCountInt p) (hw : outputBits p ≤ 0) :
    resolve p = .splitterError "Need non-zero output width!" := by
  simp [resolve, Int.not_lt.mpr hf, hm, Int.not_le.mpr hc, hw]

theorem negative_loops_positive_bus (p : Parameters) (hf : 0 ≤ p.fftSize) (hm : firstInvalid p = none)
    (hs : p.nStreams < 0) (hi : p.nInputs < 0) (hw : 0 < outputBits p)
    (hv : splitterPrefixesOK p = true) :
    resolve p = .boundary .nonpositivePortLoops := by
  have hc : 0 < busCountInt p := mul_pos_of_neg_of_neg hi hs
  simp [resolve, Int.not_lt.mpr hf, hm, Int.not_le.mpr hc, Int.not_le.mpr hw, hv, Int.le_of_lt hs]

theorem inherited_splitter_outcomes :
    resolve { initializerDefaults with oddSplitter := { workspace := true, prefixValid := false } } =
      .splitterError "That is not a valid variable name!" ∧
    resolve { initializerDefaults with evenSplitter := { workspace := true, modelAsWell := false } } =
      .boundary .missingSplitterPorts ∧
    splitterPortsOK { initializerDefaults with oddSplitter := { workspace := true } } = true :=
  ⟨rfl, rfl, rfl⟩

theorem ready_unscrambler_resolution (c : Config) :
    Casper.BiplexCplxUnscrambler.resolve (unscramblerRaw c.source) c.source.syncEnableDefault =
      .active (unscramblerParameters c.source) :=
  Casper.BiplexCplxUnscrambler.positive_resolves (unscramblerRaw c.source) _ c.fft_pos c.bram_nonneg c.child_fits

theorem exact_signed_map_choice (p : Parameters) :
    Casper.BiplexCplxUnscrambler.signedStorageThreshold p.fftSize.toNat p.coeffsBitLimit =
      bcuBramMap (unscramblerParameters p) :=
  Casper.BiplexCplxUnscrambler.signed_threshold_normalized (unscramblerRaw p) p.syncEnableDefault

theorem resolve_source (p : Parameters) (c : Config) (h : resolve p = .ready c) :
    c.source = p := by
  unfold resolve at h
  repeat' split at h
  all_goals try contradiction
  cases h
  rfl

/-- Ordered source guards for a redraw, including the identity of the core
returned by the child resolver. This predicate does not call the wrapper resolver. -/
def RedrawCase (p : Parameters) (r : Resolution) : Prop :=
  if p.fftSize < 0 then r = .boundary .negativeMultiplierSize
  else if firstInvalid p ≠ none then r = .boundary (.invalidMultiplier ((firstInvalid p).getD 0 + 1))
  else if busCountInt p ≤ 0 then r = .splitterError "Need one or more outputs!"
  else if outputBits p ≤ 0 then r = .splitterError "Need non-zero output width!"
  else if splitterPrefixesOK p = false then r = .splitterError "That is not a valid variable name!"
  else if p.nStreams ≤ 0 then r = .boundary .nonpositivePortLoops
  else if p.nInputs ≤ 0 then r = .boundary .nonpositivePortLoops
  else if splitterPortsOK p = false then r = .boundary .missingSplitterPorts
  else if 0 < p.inputBitWidth then
    match BiplexCoreFamily.resolve (coreParameters p) with
    | .ready child =>
      if Casper.BiplexCplxUnscrambler.childFits (unscramblerRaw p) then
        ∃ c, r = .ready c ∧ c.source = p ∧ c.core = child
      else r = .boundary .unscramblerRejected
    | other => r = .coreResult other
  else r = .boundary .nonpositiveInputWidth

theorem redraw_cases_exhaustive (p : Parameters) : RedrawCase p (resolve p) := by
  unfold RedrawCase
  by_cases size : p.fftSize < 0
  · rw [if_pos size, resolve, if_pos size]
  rw [if_neg size]
  by_cases hm : firstInvalid p = none
  case neg => rw [if_pos hm, resolve, if_neg size, dif_neg hm]
  rw [if_neg (not_not.mpr hm)]
  by_cases count : busCountInt p ≤ 0
  · rw [if_pos count, resolve, if_neg size, dif_pos hm, if_pos count]
  rw [if_neg count]
  by_cases width : outputBits p ≤ 0
  · rw [if_pos width, resolve, if_neg size, dif_pos hm, if_neg count, dif_pos width]
  rw [if_neg width]
  by_cases prefixes : splitterPrefixesOK p = false
  · rw [if_pos prefixes, resolve, if_neg size, dif_pos hm, if_neg count, dif_neg width, dif_pos prefixes]
  rw [if_neg prefixes]
  by_cases streams : p.nStreams ≤ 0
  · rw [if_pos streams, resolve, if_neg size, dif_pos hm, if_neg count, dif_neg width, dif_neg prefixes,
      dif_pos streams]
  rw [if_neg streams]
  by_cases inputs : p.nInputs ≤ 0
  · rw [if_pos inputs, resolve, if_neg size, dif_pos hm, if_neg count, dif_neg width, dif_neg prefixes,
      dif_neg streams, dif_pos inputs]
  rw [if_neg inputs]
  by_cases ports : splitterPortsOK p = false
  · rw [if_pos ports, resolve, if_neg size, dif_pos hm, if_neg count, dif_neg width, dif_neg prefixes,
      dif_neg streams, dif_neg inputs, dif_pos ports]
  rw [if_neg ports]
  by_cases names : 0 < p.inputBitWidth
  · rw [if_pos names]
    generalize hout : resolve p = result
    cases hcore : BiplexCoreFamily.resolve (coreParameters p)
    all_goals
      simp only [resolve, if_neg size, dif_pos hm, if_neg count, dif_neg width, dif_neg prefixes,
        dif_neg streams, dif_neg inputs, dif_neg ports, dif_pos names] at hout
    case ready core =>
      split at hout <;> first
        | rename_i child eqn
          have same : child = core := BiplexCoreFamily.Resolution.ready.inj (eqn.symm.trans hcore)
          subst child
          split at hout
          · rw [if_pos (by assumption)]
            exact ⟨_, hout.symm, rfl, rfl⟩
          · rw [if_neg (by assumption)]
            exact hout.symm
        | grind
    all_goals split at hout <;> grind
  · rw [if_neg names, resolve, if_neg size, dif_pos hm, if_neg count, dif_neg width, dif_neg prefixes,
      dif_neg streams, dif_neg inputs, dif_neg ports, dif_neg names]

/-- The validation flag is the resolved outcome of same_state's evaluated-empty
parameter loop. That loop runs before the saved-state hash comparison. -/
def InitializerCase (context : InitContext) (p : Parameters) (outcome : Initialization) : Prop :=
  if context.library then outcome = .libraryReturn
  else if context.explicitFftSize = some 0 then outcome = .fftZeroError
  else if context.explicitInputs = some 0 then outcome = .inputsZeroError
  else if !context.hasStreamsMask then outcome = .oldBlockError
  else if context.emptyValueError then outcome = .emptyValueError
  else if context.cached then outcome = .cachedReturn
  else if context.correctMask then
    ∃ r, outcome = .redraw r ∧ RedrawCase (effectiveParameters context p) r
  else outcome = .wrongMask

theorem initializer_configurations_exhaustive (context : InitContext) (p : Parameters) :
    InitializerCase context p (runInitializer context p) := by
  unfold InitializerCase runInitializer
  by_cases library : context.library = true
  · simp only [if_pos library]
  simp only [if_neg library]
  by_cases fft : context.explicitFftSize = some 0
  · simp only [if_pos fft]
  simp only [if_neg fft]
  by_cases inputs : context.explicitInputs = some 0
  · simp only [if_pos inputs]
  simp only [if_neg inputs]
  by_cases old : (!context.hasStreamsMask) = true
  · simp only [if_pos old]
  simp only [if_neg old]
  by_cases empty : context.emptyValueError = true
  · simp only [if_pos empty]
  simp only [if_neg empty]
  by_cases cached : context.cached = true
  · simp only [if_pos cached]
  simp only [if_neg cached]
  by_cases mask : context.correctMask = true
  · simp only [if_pos mask]
    exact ⟨_, rfl, redraw_cases_exhaustive _⟩
  · simp only [if_neg mask]

/-- Every redraw uses two nonzero dimensions, including when a probe was omitted. -/
theorem redraw_excludes_zero_probes (context : InitContext) (p : Parameters) (r : Resolution)
    (h : runInitializer context p = .redraw r) :
    (effectiveParameters context p).fftSize ≠ 0 ∧ (effectiveParameters context p).nInputs ≠ 0 := by
  unfold runInitializer at h
  by_cases library : context.library = true
  · rw [if_pos library] at h
    cases h
  rw [if_neg library] at h
  by_cases fft : context.explicitFftSize = some 0
  · rw [if_pos fft] at h
    cases h
  rw [if_neg fft] at h
  by_cases inputs : context.explicitInputs = some 0
  · rw [if_pos inputs] at h
    cases h
  have nonzero (probe : Option Int) (fallback : Int) (hp : probe ≠ some 0) (hd : fallback ≠ 0) :
      probe.getD fallback ≠ 0 := by
    cases probe with
    | none => exact hd
    | some value => exact fun hz => hp (congrArg some hz)
  exact ⟨nonzero _ 2 fft (by decide), nonzero _ 1 inputs (by decide)⟩

theorem configurations_exhaustive (p : Parameters) :
    (∃ reason, resolve p = .boundary reason) ∨
    (∃ message, resolve p = .splitterError message) ∨
    (∃ child, resolve p = .coreResult child) ∨
    ∃ c, resolve p = .ready c := by
  cases h : resolve p with
  | boundary reason => exact .inl ⟨reason, rfl⟩
  | splitterError message => exact .inr (.inl ⟨message, rfl⟩)
  | coreResult child => exact .inr (.inr (.inl ⟨child, rfl⟩))
  | ready c => exact .inr (.inr (.inr ⟨c, rfl⟩))

/-- Guard index agrees with MATLAB find(..., 1) after reshape/truncate. -/
theorem retained_multiplier_validation (p : Parameters)
    (v : List BiplexCoreFamily.Selector)
    (raw : p.multSpec = v.map BiplexCoreFamily.Selector.code) :
    firstInvalid p = none ↔
    ∀ x ∈ BiplexCoreFamily.normalizedSelectors p.fftSize.toNat v,
      x = .integral 0 ∨ x = .integral 1 ∨ x = .integral 2 := by
  unfold firstInvalid normalizedMultSpec
  rw [raw, BiplexCoreFamily.normalized_membership]

theorem multiplier_stops_before_ports (p : Parameters) (hf : 0 ≤ p.fftSize) (i : Nat)
    (h : firstInvalid p = some i) :
    resolve p = .boundary (.invalidMultiplier (i + 1)) := by
  simp [resolve, Int.not_lt.mpr hf, h]

/-- A key includes both the versioned snapshot and the pair represented by
the two mat2str(...,17) calls. Resolve numeric text externally, preserving
the exact decoded vector as a separate comparison from the hash. -/
structure Snapshot where
  snapshotVersion : Nat
  drawVersion : Nat
  args : Parameters
  selectors : List Int × List Int
  deriving DecidableEq

def saved (p : Parameters) : Snapshot := ⟨3, 2, p, (p.multSpec, p.shiftSchedule)⟩

def probe (p : Parameters) (prior : Option Snapshot) (hashHit : Bool) : Bool :=
  hashHit && decide (prior = some (saved p))

theorem selector_cache (p : Parameters) (s : Snapshot) (hit : Bool)
    (h : s.selectors ≠ (p.multSpec, p.shiftSchedule) ∨ s.drawVersion ≠ 2 ∨ s.snapshotVersion ≠ 3) :
    probe p (some s) hit = false := by
  have ne : s ≠ saved p := by
    intro e
    subst s
    simp [saved] at h
  simp [probe, ne]

def initializeWithCache (ctx : InitContext) (p : Parameters)
    (prior : Option Snapshot) (hashHit : Bool) : Initialization :=
  runInitializer {ctx with cached := probe (effectiveParameters ctx p) prior hashHit} p

theorem default_redraw_on_stale (p : Parameters) (s : Snapshot)
    (h : s.selectors ≠ (p.multSpec, p.shiftSchedule)) :
    initializeWithCache {} p (some s) true = .redraw (resolve (effectiveParameters {} p)) := by
  unfold initializeWithCache
  rw [selector_cache (effectiveParameters {} p) s true (.inl h)]
  rfl

/-- The full redraw includes built-ins and all repeated data terminals. -/
def sourceNodes (p : Parameters) : List String :=
  ["even_bussify", "odd_bussify", "pol0_debus", "pol1_debus", "sync", "shift", "sync_out", "of"] ++
    (if p.async then ["en", "dvalid"] else []) ++ dataNames p ++
    ["biplex_core", "biplex_cplx_unscrambler"]

def requiredNodes (p : Parameters) : List String :=
  ["even_bussify", "odd_bussify"] ++ [0, 1].map (fun i : Nat => "pol" ++ toString i ++ "_debus") ++
    ["sync", "shift", "sync_out", "of"] ++
    (if p.async then ["en", "dvalid"] else []) ++
    ((List.range p.nStreams.toNat).flatMap fun s =>
      (List.range (2 * p.nInputs.toNat)).flatMap fun n =>
        [portLabel p "pol" s n ++ "_in", portLabel p "pol" s n ++ "_out"]) ++
    ["biplex_core", "biplex_cplx_unscrambler"]

theorem complete_nodes (p : Parameters) : sourceNodes p = requiredNodes p := by rfl

def terminal (block : String) (number : Nat) := block ++ "/" ++ toString number

def link (driver : String) (port : Nat) (target : String) (socket : Nat) :=
  (terminal driver port, terminal target socket)

def fixedLinks (async : Bool) : List (String × String) :=
  let a := "biplex_core"
  let b := "biplex_cplx_unscrambler"
  [link "sync" 1 a 1, link "shift" 1 a 2, link "even_bussify" 1 a 3, link "odd_bussify" 1 a 4,
   link a 1 b 3, link a 2 b 1, link a 3 b 2, link a 4 "of" 1] ++
  (if async then [link "en" 1 a 5, link a 5 b 4, link b 4 "dvalid" 1] else []) ++
  [link b 3 "sync_out" 1, link b 1 "pol0_debus" 1, link b 2 "pol1_debus" 1]

theorem complete_fixed (p : Parameters) : sourceFixedWires p = fixedLinks p.async := by
  unfold sourceFixedWires
  cases p.async <;> rfl

def laneLinks (p : Parameters) (s n : Nat) : List (String × String) :=
  let k := (dataInputPort p s n - 3) / 2 + 1
  let side := (dataOutputPort p s n - 2) % 2
  [link (dataName p s n false) 1 (if side = 0 then "even_bussify" else "odd_bussify") k,
   link ("pol" ++ toString (n%2) ++ "_debus") k (dataName p s n true) 1]

theorem complete_data (p : Parameters) :
    sourceDataWires p = (List.range p.nStreams.toNat).flatMap (fun s =>
      (List.range (2*p.nInputs.toNat)).flatMap (laneLinks p s)) := by
  unfold sourceDataWires
  apply congrArg (fun f => (List.range p.nStreams.toNat).flatMap f)
  funext s
  apply congrArg (fun f => (List.range (2*p.nInputs.toNat)).flatMap f)
  funext n
  simp only [laneLinks, dataInputPort, dataOutputPort, Nat.add_sub_cancel_left,
    data_parity_preserved, busLane, link, terminal]
  split <;>
    rw [@String.append_assoc (dataName p s n false) "/" (toString (1:Nat)), @String.append_assoc (dataName p s n true) "/" (toString (1:Nat)),
        @String.append_assoc ("pol" ++ toString (n%2)) "_debus" "/"] <;> rfl

end Casper.Blocks.FftBiplexFamily
