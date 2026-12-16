import CasperLean.Blocks.BiplexCoreFamilyConfig
import CasperLean.Blocks.BiRealUnscr4xConfig
import Init.Data.Rat

/-!
Resolved parent generator for `casper_library_ffts/fft_biplex_real_4x`, SID18,
at `6989d899ee09873333fdad1b6c182869bcfa027f` (`xzackli/mlib_devel`).

The integer fields retain negative inputs. Boolean fields are the resolved
on/off mask choices; floatingPoint and floatSelection retain the evaluated
numeric checkbox/radiobutton values tested by the initializer. Raw MATLAB
expression evaluation, nonintegral/nonfinite inputs, GUI callback scheduling,
and inherited vendor defaults are external correspondence boundaries.

The source owns the cache/mask/empty priority. The following numeric admission
checks classify the resolved model domain; they are not invented MATLAB error
checks or a claim about child-construction exception order. All source child
outcomes are retained. No desired behavior or child-correctness proposition is
stored in a configuration.
-/
namespace Casper.Blocks.FftBiplexReal4x

structure Parameters where
  nInputs : Int := 0
  fftSize : Int := 2
  inputBitWidth : Int := 18
  binPtIn : Int := -1
  coeffBitWidth : Int := 18
  floatingPoint : Int := 0
  floatSelection : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  async : Bool := false
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 1
  addPipeLatency : Int := 0
  multPipeLatency : Int := 0
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Saturate"
  delaysBitLimit : Int := 8
  coeffsBitLimit : Int := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  maxFanout : Int := 4
  multSpec : List Int := [2]
  bitgrowth : Bool := false
  maxBits : Int := 19
  hardcodeShifts : Bool := false
  shiftSchedule : List Int := [1, 1]
  dsp48Adders : Bool := false
  cached : Bool := false
  maskMatches : Bool := true
  deriving DecidableEq

def maskDefaults : Parameters := {}

/-- Numeric representatives of fallback strings off/single. The raw string
fallback is not asserted equal to evaluated numeric mask variables. -/
def initializerDefaults : Parameters := { nInputs := 1, binPtIn := 17 }

def sourcePin : String := "6989d899ee09873333fdad1b6c182869bcfa027f"
def catalogEntry : String := "casper_library_ffts/fft_biplex_real_4x"

def publicMaskParameters : List String :=
  ["n_inputs", "FFTSize", "input_bit_width", "bin_pt_in", "coeff_bit_width",
   "floating_point", "float_type", "exp_width", "frac_width", "async",
   "add_latency", "mult_latency", "bram_latency", "conv_latency",
   "add_pipe_latency", "mult_pipe_latency", "quantization", "overflow",
   "delays_bit_limit", "coeffs_bit_limit", "coeff_sharing", "coeff_decimation",
   "max_fanout", "mult_spec", "bitgrowth", "max_bits", "hardcode_shifts",
   "shift_schedule", "dsp48_adders"]

def floating (p : Parameters) : Bool := decide (p.floatingPoint = 1)
def selectedFloatType (p : Parameters) : Int := if p.floatSelection = 2 then 2 else 1
def selectedExponent (p : Parameters) : Int := if p.floatSelection = 2 then p.expWidth else 8
def selectedFraction (p : Parameters) : Int := if p.floatSelection = 2 then p.fracWidth else 24
def effectiveBinPt (p : Parameters) : Int :=
  if floating p then 0 else if p.binPtIn = -1 then p.inputBitWidth - 1 else p.binPtIn

/-- Resolved input-wire policy: one component has the selected floating format
in floating mode, or the declared fixed width otherwise. The source ri_to_c
inherits wire types; this policy does not prove vendor type inference. -/
def inputComponentWidth (p : Parameters) : Int :=
  if floating p then selectedExponent p + selectedFraction p else p.inputBitWidth

def effectiveGrowth (p : Parameters) : Bool := !floating p && p.bitgrowth

def outputComponentWidth (p : Parameters) : Int :=
  if effectiveGrowth p then min (inputComponentWidth p + p.fftSize) p.maxBits
  else inputComponentWidth p

def halfSize (p : Parameters) : Nat := 2 ^ (p.fftSize - 1).toNat

/-- Exact integer comparison with a dyadic threshold, including negative
threshold exponents. For integer quantities every negative exponent tests positivity. -/
def meetsPow2Threshold (quantity exponent : Int) : Bool :=
  decide (((2 ^ exponent.toNat : Nat) : Int) ≤
    quantity * ((2 ^ (-exponent).toNat : Nat) : Int))

/-- Exact-integer planner. Exact binary64 evaluation of the source operands,
powers, products and latency bound suffices for agreement. At FFTSize 3, width
134217727 and count 134217729 the product is eight below 2^57, but binary64
rounds it up to the threshold. -/
def addressCount (p : Parameters) : Nat :=
  if 1 ≤ p.bramLatency ∧ p.bramLatency + 2 ≤ (halfSize p : Int) then
    (halfSize p : Int).toNat - p.bramLatency.toNat else 0

def bramDelays (p : Parameters) : Bool :=
  meetsPow2Threshold ((halfSize p : Int) * 2 * inputComponentWidth p * p.nInputs)
    p.delaysBitLimit && decide (0 < addressCount p)

/-- The map comparison has the same binary64 representability boundary. -/
def bramMap (p : Parameters) : Bool :=
  meetsPow2Threshold ((halfSize p : Int) * (p.fftSize - 1))
    p.coeffsBitLimit && decide (p.bramLatency ≤ (halfSize p : Int))

def boolToken (value : Bool) : String := if value then "on" else "off"

def normalizedMultipliers (p : Parameters) : List Int :=
  BiplexCoreFamily.normalizeMultiplierSpec p.fftSize.toNat p.multSpec

/-- All 29 operational arguments of the parent core call, with legacy binary
point, helper normalization, and the parent's single-format reset applied. -/
def coreParameters (p : Parameters) : BiplexCoreFamily.Parameters :=
  { nInputs := p.nInputs, fftSize := p.fftSize,
    inputBitWidth := inputComponentWidth p, binPtIn := effectiveBinPt p,
    coeffBitWidth := p.coeffBitWidth, floating := floating p,
    floatSelection := selectedFloatType p, expWidth := selectedExponent p,
    fracWidth := selectedFraction p, async := p.async,
    addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    addPipeLatency := p.addPipeLatency, multPipeLatency := p.multPipeLatency,
    quantization := p.quantization, overflow := p.overflow,
    delaysBitLimit := p.delaysBitLimit, coeffsBitLimit := p.coeffsBitLimit,
    coeffSharing := p.coeffSharing, coeffDecimation := p.coeffDecimation,
    maxFanout := p.maxFanout, multSpec := normalizedMultipliers p,
    bitgrowth := effectiveGrowth p, maxBits := p.maxBits,
    hardcodeShifts := p.hardcodeShifts, shiftSchedule := p.shiftSchedule,
    dsp48Adders := p.dsp48Adders }

/-- The first delay must carry every input component, including in floating mode. -/
def firstDelayWidthFits (p : Parameters) : Prop :=
  2 * inputComponentWidth p ≤ 2 * BiplexCoreFamily.stageWidth (coreParameters p) 0

theorem first_delay_bus_width (p : Parameters) (stage : FftStageNFamily.Config)
    (ready : BiplexCoreFamily.ReadyAt (coreParameters p) 0 stage) :
    stage.busWidth = (BiplexCoreFamily.stageWidth (coreParameters p) 0 * p.nInputs * 2).toNat := by
  obtain ⟨bram, downshift, _, _, hr⟩ := ready
  unfold FftStageNFamily.Config.busWidth FftStageNFamily.dataPathWidth
  rw [FftStageNFamily.resolve_source _ stage hr]
  by_cases h : p.floatSelection = 2 <;> cases hf : floating p <;>
    simp [BiplexCoreFamily.stageParameters, FftStageNFamily.effectiveWidth,
      FftStageNFamily.floatingComponentWidth, FftStageNFamily.exponentBits,
      FftStageNFamily.fractionBits, BiplexCoreFamily.stageWidth, BiplexCoreFamily.inputWidth,
      BiplexCoreFamily.exponentWidth, BiplexCoreFamily.fractionWidth, coreParameters,
      selectedFloatType, selectedExponent, selectedFraction, inputComponentWidth, h, hf]

theorem core_effective_width (p : Parameters) :
    BiplexCoreFamily.inputWidth (coreParameters p) = inputComponentWidth p := by
  by_cases h : p.floatSelection = 2 <;> cases hf : floating p <;>
    simp [BiplexCoreFamily.inputWidth, coreParameters, selectedFloatType, hf, h,
      BiplexCoreFamily.exponentWidth, BiplexCoreFamily.fractionWidth, selectedExponent,
      selectedFraction, inputComponentWidth]

theorem first_delay_width_iff (p : Parameters) :
    firstDelayWidthFits p ↔ floating p = true ∨ p.bitgrowth = false ∨
      p.inputBitWidth ≤ p.maxBits := by
  unfold firstDelayWidthFits BiplexCoreFamily.stageWidth
  rw [core_effective_width]
  cases hf : floating p <;> cases hg : p.bitgrowth <;>
    simp [coreParameters, effectiveGrowth, inputComponentWidth, hg, hf]

theorem fixed_first_delay_width_iff (p : Parameters) (fixed : floating p = false) :
    firstDelayWidthFits p ↔ p.bitgrowth = false ∨ p.inputBitWidth ≤ p.maxBits :=
  by simp [first_delay_width_iff, fixed]

/-- All three latency arguments are numeric values on this redraw. -/
def unscrParameters (p : Parameters) : Casper.BiRealUnscr4x.RawConfig :=
  { nInputs := p.nInputs, fftSize := p.fftSize,
    nBits := outputComponentWidth p, binPt := effectiveBinPt p,
    floatingPoint := if floating p then 1 else 0,
    floatType := selectedFloatType p,
    expWidth := selectedExponent p, fracWidth := selectedFraction p,
    addLatency := p.addLatency, convLatency := p.convLatency,
    bramLatency := p.bramLatency, bramMap := boolToken (bramMap p),
    bramDelays := boolToken (bramDelays p),
    dsp48Adders := boolToken p.dsp48Adders, async := boolToken p.async }

def validFormat (p : Parameters) : Prop :=
  (floating p = true ∧ p.floatSelection = 2) → 0 < p.expWidth ∧ 0 < p.fracWidth

instance (p : Parameters) : Decidable (validFormat p) := by unfold validFormat; infer_instance

def ParentDomain (p : Parameters) : Prop :=
  0 < p.fftSize ∧ 0 < p.nInputs ∧ 0 < inputComponentWidth p ∧
  0 < outputComponentWidth p ∧ 0 ≤ p.bramLatency ∧ validFormat p ∧
  BiplexCoreFamily.multiplierStopIndex (normalizedMultipliers p) = none ∧
  p.nInputs * (2 * outputComponentWidth p) ≤ 9007199254740992

instance (p : Parameters) : Decidable (ParentDomain p) := by unfold ParentDomain; infer_instance

/-- Source validation failures and the domain of the resolved bus model. -/
inductive ModelBoundary
  | negativeFFT | negativeLatency | invalidFormat | multiplier (oneBased : Nat)
  | negativeLanes | nonpositiveInputWidth | nonpositiveOutputWidth | inexactSliceOffsets
  deriving DecidableEq

private theorem compiled_children_source (r : Casper.BiRealUnscr4x.RawConfig)
    (hd : Casper.BiRealUnscr4x.ParentDomain r) (c : Casper.BiRealUnscr4x.Config)
    (h : Casper.BiRealUnscr4x.compileChildren r hd = .live c) : c.raw = r := by
  unfold Casper.BiRealUnscr4x.compileChildren Casper.BiRealUnscr4x.compileOdd
    Casper.BiRealUnscr4x.compileHilbert Casper.BiRealUnscr4x.compileMirror
    Casper.BiRealUnscr4x.compileOutput at h
  repeat' (split at h)
  all_goals cases h
  all_goals rfl

private theorem if_cases {α : Type} (Q : α → Prop) (condition : Prop)
    [Decidable condition] (a b : α) (ha : Q a) (hb : Q b) :
    Q (if condition then a else b) := by split <;> assumption

private theorem dite_cases {α : Type} (Q : α → Prop) (condition : Prop)
    [Decidable condition] (a : condition → α) (b : ¬condition → α)
    (ha : ∀ h, Q (a h)) (hb : ∀ h, Q (b h)) :
    Q (dite condition a b) := by split <;> solve_by_elim

private def Matches (r : Casper.BiRealUnscr4x.RawConfig) (c : Casper.BiRealUnscr4x.Config)
    (x : Casper.BiRealUnscr4x.Compilation) : Prop := x = .live c → c.raw = r

private theorem frontend_source (r : Casper.BiRealUnscr4x.RawConfig)
    (s : Casper.BiRealUnscr4x.FrontendState) (c : Casper.BiRealUnscr4x.Config) :
    Matches r c (Casper.BiRealUnscr4x.compileWithState r s) := by
  unfold Casper.BiRealUnscr4x.compileWithState
  repeat' first | apply if_cases (Matches r c) | apply dite_cases (Matches r c) <;> intro
  all_goals first | exact compiled_children_source r _ c | intro h; cases h

theorem unscr_compile_source (r : Casper.BiRealUnscr4x.RawConfig)
    (c : Casper.BiRealUnscr4x.Config)
    (h : Casper.BiRealUnscr4x.compile r = .live c) : c.raw = r :=
  frontend_source r {} c h

structure Config where
  source : Parameters
  domain : ParentDomain source
  core : BiplexCoreFamily.Config
  unscr : Casper.BiRealUnscr4x.Config
  coreResolved : BiplexCoreFamily.resolve (coreParameters source) = .ready core
  unscrCompiled : Casper.BiRealUnscr4x.compile (unscrParameters source) = .live unscr
  unscrSource : unscr.raw = unscrParameters source

def Config.lanes (c : Config) : Nat := c.source.nInputs.toNat
def Config.inputWidth (c : Config) : Nat := (inputComponentWidth c.source).toNat
def Config.outputWidth (c : Config) : Nat := (outputComponentWidth c.source).toNat

inductive Compilation
  | unchanged | maskError | empty
  | outside (reason : ModelBoundary)
  | coreResult (outcome : BiplexCoreFamily.Resolution)
  | unscrResult (outcome : Casper.BiRealUnscr4x.Compilation)
  | live (config : Config)

def compileUnscr (p : Parameters) (hd : ParentDomain p)
    (core : BiplexCoreFamily.Config)
    (hc : BiplexCoreFamily.resolve (coreParameters p) = .ready core) : Compilation :=
  match hu : Casper.BiRealUnscr4x.compile (unscrParameters p) with
  | .live unscr => .live ⟨p, hd, core, unscr, hc, hu, unscr_compile_source _ _ hu⟩
  | result => .unscrResult result

def compileCore (p : Parameters) (hd : ParentDomain p) : Compilation :=
  match hc : BiplexCoreFamily.resolve (coreParameters p) with
  | .ready core => compileUnscr p hd core hc
  | result => .coreResult result

def boundaryReason (p : Parameters) : ModelBoundary :=
  if p.fftSize < 0 then .negativeFFT
  else if p.bramLatency < 0 then .negativeLatency
  else if ¬ validFormat p then .invalidFormat
  else if let some i := BiplexCoreFamily.multiplierStopIndex (normalizedMultipliers p) then
    .multiplier (i+1)
  else if p.nInputs < 0 then .negativeLanes
  else if inputComponentWidth p ≤ 0 then .nonpositiveInputWidth
  else if outputComponentWidth p ≤ 0 then .nonpositiveOutputWidth
  else .inexactSliceOffsets

/-- Empty draws skip delay validation. Otherwise it precedes reuse, while
custom float widths and the multiplier list are checked on a miss only. -/
def reuseDrawing (p : Parameters) : Bool :=
  p.cached && decide (p.nInputs = 0 ∨ p.fftSize = 0 ∨ (0 < p.fftSize ∧ 0 ≤ p.bramLatency))

def compile (p : Parameters) : Compilation :=
  if !p.maskMatches then .maskError
  else if reuseDrawing p then .unchanged
  else if p.nInputs = 0 ∨ p.fftSize = 0 then .empty
  else if hd : ParentDomain p then compileCore p hd
  else .outside (boundaryReason p)

theorem configuration_partition (p : Parameters) :
    compile p = .unchanged ∨ compile p = .maskError ∨ compile p = .empty ∨
    (∃ b, compile p = .outside b) ∨
    (∃ result, compile p = .coreResult result) ∨
    (∃ result, compile p = .unscrResult result) ∨
    (∃ c, compile p = .live c) := by
  cases h : compile p with
  | unchanged => exact Or.inl rfl
  | maskError => exact Or.inr (Or.inl rfl)
  | empty => exact Or.inr (Or.inr (Or.inl rfl))
  | outside b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))
  | coreResult result => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨result, rfl⟩))))
  | unscrResult result => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨result, rfl⟩)))))
  | live c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl⟩)))))

theorem cache_priority (p : Parameters) (hm : p.maskMatches = true)
    (hc : reuseDrawing p = true) :
    compile p = .unchanged := by simp [compile, hm, hc]

theorem mask_priority (p : Parameters) (hm : p.maskMatches = false) :
    compile p = .maskError := by simp [compile, hm]

theorem empty_priority (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = true) (hz : p.nInputs = 0 ∨ p.fftSize = 0) :
    compile p = .empty := by simp [compile, reuseDrawing, hc, hm, hz]

theorem mask_default_empty : compile maskDefaults = .empty := by
  apply empty_priority <;> decide

/-- Nonempty means both zero tests failed. Negative sizes reach the model
boundary and must remain distinguishable from the source's empty branch. -/
def Active (p : Parameters) : Prop :=
  reuseDrawing p = false ∧ p.maskMatches = true ∧ ¬ (p.nInputs = 0 ∨ p.fftSize = 0)

private theorem compile_inactive (p : Parameters) (h : ¬ Active p) :
    compile p = .unchanged ∨ compile p = .maskError ∨ compile p = .empty := by
  cases hm : p.maskMatches
  · exact Or.inr (Or.inl (mask_priority p hm))
  cases hc : reuseDrawing p
  · by_cases hz : p.nInputs = 0 ∨ p.fftSize = 0
    · have hp : p.cached = false := by
        rcases hz with h | h <;> simpa [reuseDrawing, h] using hc
      exact Or.inr (Or.inr (empty_priority p hp hm hz))
    · exact False.elim (h ⟨hc, hm, hz⟩)
  · exact Or.inl (cache_priority p hm hc)

private theorem compile_active (p : Parameters) (h : Active p) :
    compile p = if hd : ParentDomain p then compileCore p hd
      else .outside (boundaryReason p) := by
  obtain ⟨hc, hm, hz⟩ := h
  simp [compile, hc, hm, hz]

theorem compile_outside_iff (p : Parameters) (b : ModelBoundary) :
    compile p = .outside b ↔ Active p ∧ ¬ ParentDomain p ∧ boundaryReason p = b := by
  by_cases ha : Active p
  · rw [compile_active p ha]
    by_cases hd : ParentDomain p
    · rw [dite_eq_left hd]
      constructor
      · intro h
        unfold compileCore compileUnscr at h
        repeat' (split at h)
        all_goals cases h
      · rintro ⟨_, failed, _⟩
        exact False.elim (failed hd)
    · simp [hd, ha]
  · rcases compile_inactive p ha with h | h | h <;> simp [h, ha]

/-- Carry the observed child equality into the successful branch of each
dependent match. The parent can then be reduced one constructor at a time. -/
private theorem compileCore_at {p : Parameters} (hd : ParentDomain p)
    {outcome : BiplexCoreFamily.Resolution}
    (hc : BiplexCoreFamily.resolve (coreParameters p) = outcome) :
    compileCore p hd = (match outcome with
      | .ready core => compileUnscr p hd core hc
      | other => .coreResult other) := by
  cases outcome <;> unfold compileCore <;> split <;>
    first
    | (rename_i _ heq; cases hc.symm.trans heq; try rfl)
    | simp_all

private theorem compileUnscr_at {p : Parameters} (hd : ParentDomain p)
    {core : BiplexCoreFamily.Config} (hc : BiplexCoreFamily.resolve (coreParameters p) = .ready core)
    {outcome : Casper.BiRealUnscr4x.Compilation}
    (hu : Casper.BiRealUnscr4x.compile (unscrParameters p) = outcome) :
    compileUnscr p hd core hc = (match outcome with
      | .live unscr => .live ⟨p, hd, core, unscr, hc, hu, unscr_compile_source _ _ hu⟩
      | other => .unscrResult other) := by
  cases outcome <;> unfold compileUnscr <;> split <;>
    first
    | (rename_i _ heq; cases hu.symm.trans heq; try rfl)
    | simp_all

theorem compile_core_result_iff (p : Parameters) (result : BiplexCoreFamily.Resolution) :
    compile p = .coreResult result ↔ Active p ∧ ParentDomain p ∧
      BiplexCoreFamily.resolve (coreParameters p) = result ∧
      (∀ c, result ≠ .ready c) := by
  by_cases ha : Active p
  · rw [compile_active p ha]
    by_cases hd : ParentDomain p
    · rw [dite_eq_left hd]
      simp only [ha, hd, true_and]
      cases hc : BiplexCoreFamily.resolve (coreParameters p) with
      | empty | fftTooSmall _ | sourceFailure _ _ | childResult _ _ =>
        rw [compileCore_at hd hc]
        constructor
        · intro h
          cases Compilation.coreResult.inj h
          exact ⟨rfl, fun _ impossible => nomatch impossible⟩
        · rintro ⟨rfl, _⟩
          rfl
      | ready core =>
        rw [compileCore_at hd hc]
        change compileUnscr p hd core hc = .coreResult result ↔ _
        constructor
        · intro h
          cases hu : Casper.BiRealUnscr4x.compile (unscrParameters p) with
          | unchanged | maskError | empty | outside _ | live _ =>
            rw [compileUnscr_at hd hc hu] at h
            cases h
        · rintro ⟨rfl, nonready⟩
          exact (nonready core rfl).elim
    · simp [hd]
  · rcases compile_inactive p ha with h | h | h <;> simp [h, ha]

theorem compile_unscr_result_iff (p : Parameters) (result : Casper.BiRealUnscr4x.Compilation) :
    compile p = .unscrResult result ↔ Active p ∧ ParentDomain p ∧
      (∃ c, BiplexCoreFamily.resolve (coreParameters p) = .ready c) ∧
      Casper.BiRealUnscr4x.compile (unscrParameters p) = result ∧
      (∀ u, result ≠ .live u) := by
  by_cases ha : Active p
  · rw [compile_active p ha]
    by_cases hd : ParentDomain p
    · rw [dite_eq_left hd]
      simp only [ha, hd, true_and]
      cases hc : BiplexCoreFamily.resolve (coreParameters p) with
      | empty | fftTooSmall _ | sourceFailure _ _ | childResult _ _ =>
        rw [compileCore_at hd hc]
        constructor
        · intro h
          cases h
        · rintro ⟨⟨_, h⟩, _⟩
          cases h
      | ready core =>
        rw [compileCore_at hd hc]
        change compileUnscr p hd core hc = .unscrResult result ↔ _
        cases hu : Casper.BiRealUnscr4x.compile (unscrParameters p) with
        | unchanged | maskError | empty | outside _ =>
          rw [compileUnscr_at hd hc hu]
          constructor
          · intro h
            cases Compilation.unscrResult.inj h
            exact ⟨⟨core, rfl⟩, rfl, fun _ impossible => nomatch impossible⟩
          · rintro ⟨_, rfl, _⟩
            rfl
        | live unscr =>
          rw [compileUnscr_at hd hc hu]
          constructor
          · intro h
            cases h
          · rintro ⟨_, rfl, nonlive⟩
            exact (nonlive unscr rfl).elim
    · simp [hd]
  · rcases compile_inactive p ha with h | h | h <;> simp [h, ha]

theorem compile_source (p : Parameters) (c : Config)
    (h : compile p = .live c) : c.source = p := by
  unfold compile compileCore compileUnscr at h
  repeat' (split at h)
  all_goals cases h
  all_goals rfl

/-- The three editor exits are selected before any child resolution. -/
theorem compile_unchanged_iff (p : Parameters) :
    compile p = .unchanged ↔ p.maskMatches = true ∧ reuseDrawing p = true := by
  constructor
  · intro h
    unfold compile compileCore compileUnscr at h
    repeat' (split at h)
    all_goals cases h
    all_goals simp_all
  · rintro ⟨hm,hc⟩
    exact cache_priority p hm hc

theorem compile_mask_error_iff (p : Parameters) :
    compile p = .maskError ↔ p.maskMatches = false := by
  constructor
  · intro h
    unfold compile compileCore compileUnscr at h
    repeat' (split at h)
    all_goals cases h
    all_goals simp_all
  · exact mask_priority p

theorem compile_empty_iff (p : Parameters) :
    compile p = .empty ↔ p.cached = false ∧ p.maskMatches = true ∧
      (p.nInputs = 0 ∨ p.fftSize = 0) := by
  constructor
  · intro h
    by_cases hz : p.nInputs = 0 ∨ p.fftSize = 0
    · rcases hz with h0 | h0 <;> cases hm : p.maskMatches <;> cases hc : p.cached <;>
        simp_all [compile, reuseDrawing]
    · unfold compile compileCore compileUnscr at h
      repeat' (split at h)
      all_goals cases h
  · rintro ⟨hc, hm, hz⟩
    exact empty_priority p hc hm hz

/-- Source identity and the actual child outcomes fix the returned Config.
The editor guards are needed even for a configuration with ready children. -/
def LiveResolution (p : Parameters) (c : Config) : Prop :=
  Active p ∧ ParentDomain p ∧ c.source = p ∧
    BiplexCoreFamily.resolve (coreParameters p) = .ready c.core ∧
    Casper.BiRealUnscr4x.compile (unscrParameters p) = .live c.unscr

theorem compile_live_iff (p : Parameters) (c : Config) :
    compile p = .live c ↔ Active p ∧ ParentDomain p ∧ c.source = p ∧
      BiplexCoreFamily.resolve (coreParameters p) = .ready c.core ∧
      Casper.BiRealUnscr4x.compile (unscrParameters p) = .live c.unscr := by
  constructor
  · intro live
    have ha : Active p := by
      by_contra inactive
      rcases compile_inactive p inactive with h | h | h <;> rw [h] at live <;> cases live
    have source := compile_source p c live
    subst p
    exact ⟨ha, c.domain, rfl, c.coreResolved, c.unscrCompiled⟩
  · rintro ⟨ha, hd, source, hc, hu⟩
    subst p
    rw [compile_active _ ha, dite_eq_left hd, compileCore_at hd hc]
    exact compileUnscr_at hd hc hu

theorem compile_live_fixed_iff (p : Parameters) (c : Config) :
    (compile p = .live c ∧ p.floatingPoint ≠ 1) ↔
      LiveResolution p c ∧ p.floatingPoint ≠ 1 :=
  and_congr (compile_live_iff p c) Iff.rfl

theorem compile_live_single_iff (p : Parameters) (c : Config) :
    (compile p = .live c ∧ p.floatingPoint = 1 ∧ p.floatSelection ≠ 2) ↔
      LiveResolution p c ∧ p.floatingPoint = 1 ∧ p.floatSelection ≠ 2 :=
  and_congr (compile_live_iff p c) Iff.rfl

theorem compile_live_custom_iff (p : Parameters) (c : Config) :
    (compile p = .live c ∧ p.floatingPoint = 1 ∧ p.floatSelection = 2) ↔
      LiveResolution p c ∧ p.floatingPoint = 1 ∧ p.floatSelection = 2 :=
  and_congr (compile_live_iff p c) Iff.rfl

theorem compile_nine_way_partition (p : Parameters) :
    compile p = .unchanged ∨ compile p = .maskError ∨ compile p = .empty ∨
    (∃ b, compile p = .outside b) ∨
    (∃ r, compile p = .coreResult r) ∨ (∃ r, compile p = .unscrResult r) ∨
    (∃ c, compile p = .live c ∧ p.floatingPoint ≠ 1) ∨
    (∃ c, compile p = .live c ∧ p.floatingPoint = 1 ∧ p.floatSelection ≠ 2) ∨
    (∃ c, compile p = .live c ∧ p.floatingPoint = 1 ∧ p.floatSelection = 2) := by
  cases h : compile p with
  | unchanged | maskError | empty | outside _ | coreResult _ | unscrResult _ => simp
  | live c =>
    by_cases hf : p.floatingPoint = 1 <;> by_cases hs : p.floatSelection = 2 <;> simp [hf, hs]

/-- Constructor disjointness separates the six exits. The selector tests
separate the three live cases, even when they share the same payload. -/
theorem compile_nine_way_exclusive (p : Parameters) :
    [compile p = .unchanged, compile p = .maskError, compile p = .empty,
     ∃ b, compile p = .outside b, ∃ r, compile p = .coreResult r,
     ∃ r, compile p = .unscrResult r,
     ∃ c, compile p = .live c ∧ p.floatingPoint ≠ 1,
     ∃ c, compile p = .live c ∧ p.floatingPoint = 1 ∧ p.floatSelection ≠ 2,
     ∃ c, compile p = .live c ∧ p.floatingPoint = 1 ∧ p.floatSelection = 2].Pairwise
       (fun a b => ¬ (a ∧ b)) := by
  cases h : compile p with
  | unchanged | maskError | empty | outside _ | coreResult _ | unscrResult _ =>
    simp [List.pairwise_cons, List.forall_mem_cons]
  | live c =>
    by_cases hf : p.floatingPoint = 1 <;> by_cases hs : p.floatSelection = 2 <;>
      simp [hf, hs, List.pairwise_cons, List.forall_mem_cons]

theorem configured_children (c : Config) :
    c.core.source = coreParameters c.source ∧
    c.unscr.raw = unscrParameters c.source ∧
    BiplexCoreFamily.resolve (coreParameters c.source) = .ready c.core ∧
    Casper.BiRealUnscr4x.compile (unscrParameters c.source) = .live c.unscr :=
  ⟨BiplexCoreFamily.resolve_source _ _ c.coreResolved, c.unscrSource,
    c.coreResolved, c.unscrCompiled⟩

theorem Config.lanes_positive (c : Config) : 0 < c.lanes := by
  have h := c.domain.2.1
  simp only [Config.lanes]
  omega

theorem Config.input_width_positive (c : Config) : 0 < c.inputWidth := by
  have h := c.domain.2.2.1
  simp only [Config.inputWidth]
  omega

theorem Config.output_width_positive (c : Config) : 0 < c.outputWidth := by
  have h := c.domain.2.2.2.1
  simp only [Config.outputWidth]
  omega

theorem Config.core_async (c : Config) : c.core.source.async = c.source.async := by
  rw [(configured_children c).1]
  rfl

theorem Config.unscr_async (c : Config) :
    Casper.BiRealUnscr4x.asynchronous c.unscr.raw = c.source.async := by
  rw [c.unscrSource]
  cases ha : c.source.async <;> simp [Casper.BiRealUnscr4x.asynchronous,
    unscrParameters, boolToken, ha]

theorem Config.unscr_lanes (c : Config) : c.unscr.raw.nInputs = c.source.nInputs := by
  rw [c.unscrSource]
  rfl

/-- Successful accepted mirror construction exposes the concrete source
count, parent component width, and async flag. No output behavior is assumed. -/
theorem mirror_resolver_geometry (r : CasperLean.MirrorSpectrumFull.RawConfig)
    (mirror : CasperLean.MirrorSpectrumFull.Circuit)
    (resolved : CasperLean.MirrorSpectrumFull.resolve r = .ok (some mirror)) :
    mirror.count = r.nInputs.toNat ∧
    mirror.parentWidth = (CasperLean.MirrorSpectrumFull.parentWidth r).toNat ∧
    mirror.async = (r.async == "on") := by
  unfold CasperLean.MirrorSpectrumFull.resolve at resolved
  split at resolved
  · cases resolved
  · split at resolved
    · cases resolved
    · split at resolved
      · cases resolved
      · split at resolved
        · cases resolved
        · split at resolved
          · cases resolved
          · split at resolved
            · cases resolved
            · split at resolved
              · cases resolved
              · split at resolved
                · cases resolved
                · cases resolved
                · split at resolved
                  · cases resolved
                  · dsimp only at resolved
                    split at resolved
                    next => cases resolved; exact ⟨rfl, rfl, rfl⟩
                    next => cases resolved

theorem unscr_mirror_effective_width (r : Casper.BiRealUnscr4x.RawConfig) :
    CasperLean.MirrorSpectrumFull.parentWidth (Casper.BiRealUnscr4x.mirrorRaw r) =
      Casper.BiRealUnscr4x.effectiveWidth r := by
  by_cases floating : r.floatingPoint = 1 <;>
    simp [CasperLean.MirrorSpectrumFull.parentWidth, Casper.BiRealUnscr4x.mirrorRaw,
      Casper.BiRealUnscr4x.effectiveWidth, CasperLean.MirrorSpectrumFull.normalizedExp,
      CasperLean.MirrorSpectrumFull.normalizedFrac, Casper.BiRealUnscr4x.normalizedExp,
      Casper.BiRealUnscr4x.normalizedFrac, floating] <;> split <;> simp_all

theorem Config.mirror_count (c : Config) : c.unscr.mirror.count = c.lanes := by
  have count := (mirror_resolver_geometry _ _ c.unscr.mirrorResolved).1
  change c.unscr.mirror.count = c.unscr.raw.nInputs.toNat at count
  simpa only [c.unscr_lanes, Config.lanes] using count

theorem Config.mirror_width (c : Config) :
    c.unscr.mirror.parentWidth =
      (Casper.BiRealUnscr4x.effectiveWidth (unscrParameters c.source)).toNat := by
  have width := (mirror_resolver_geometry _ _ c.unscr.mirrorResolved).2.1
  rw [unscr_mirror_effective_width, c.unscrSource] at width
  exact width

theorem Config.mirror_async (c : Config) : c.unscr.mirror.async = c.source.async := by
  have mode := (mirror_resolver_geometry _ _ c.unscr.mirrorResolved).2.2
  change c.unscr.mirror.async = Casper.BiRealUnscr4x.asynchronous c.unscr.raw at mode
  exact mode.trans c.unscr_async

theorem Config.child_bus_width (c : Config) :
    c.unscr.mirror.totalWidth = 2 * c.lanes *
      (Casper.BiRealUnscr4x.effectiveWidth (unscrParameters c.source)).toNat := by
  unfold CasperLean.MirrorSpectrumFull.Circuit.totalWidth
  rw [c.mirror_count, c.mirror_width]

theorem fixed_child_component_width (p : Parameters) (fixed : floating p = false) :
    Casper.BiRealUnscr4x.effectiveWidth (unscrParameters p) = outputComponentWidth p := by
  simp [Casper.BiRealUnscr4x.effectiveWidth, unscrParameters, fixed]

theorem floating_child_component_width (p : Parameters) (floatMode : floating p = true) :
    Casper.BiRealUnscr4x.effectiveWidth (unscrParameters p) = inputComponentWidth p := by
  by_cases h : p.floatSelection = 2 <;>
    simp [Casper.BiRealUnscr4x.effectiveWidth, unscrParameters, inputComponentWidth, floatMode,
      Casper.BiRealUnscr4x.normalizedExp, Casper.BiRealUnscr4x.normalizedFrac,
      selectedFloatType, selectedExponent, selectedFraction, h]

theorem bin_point_legacy (p : Parameters) (hf : floating p = false) :
    effectiveBinPt { p with binPtIn := -1 } = p.inputBitWidth - 1 := by
  simp [effectiveBinPt, show floating { p with binPtIn := -1 } = false from hf]

theorem growth_width (p : Parameters) (hf : floating p = false) :
    outputComponentWidth { p with bitgrowth := true } =
      min (p.inputBitWidth + p.fftSize) p.maxBits ∧
    outputComponentWidth { p with bitgrowth := false } = p.inputBitWidth := by
  unfold floating at hf
  simp [outputComponentWidth, effectiveGrowth, inputComponentWidth, floating, hf]

theorem multiplier_forwarding (p : Parameters) :
    (coreParameters p).multSpec =
      BiplexCoreFamily.normalizeMultiplierSpec p.fftSize.toNat p.multSpec ∧
    (coreParameters p).multSpec.length = p.fftSize.toNat := by
  exact ⟨rfl, BiplexCoreFamily.normalizeMultiplierSpec_length _ _⟩

theorem single_format_reset (p : Parameters) (h : p.floatSelection ≠ 2) :
    (coreParameters p).expWidth = 8 ∧ (coreParameters p).fracWidth = 24 ∧
    (unscrParameters p).expWidth = 8 ∧ (unscrParameters p).fracWidth = 24 := by
  simp [coreParameters, unscrParameters, selectedExponent, selectedFraction, h]

theorem threshold_nonnegative (quantity exponent : Int) (h : 0 ≤ exponent) :
    meetsPow2Threshold quantity exponent =
      decide (((2 ^ exponent.toNat : Nat) : Int) ≤ quantity) := by
  have hn : (-exponent).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  simp [meetsPow2Threshold, hn]

theorem threshold_negative (quantity exponent : Int) (h : exponent < 0) :
    meetsPow2Threshold quantity exponent = decide (1 ≤ quantity) := by
  have hz : exponent.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  have hp := Nat.two_pow_pos (-exponent).toNat
  have factor : (0 : Int) < ((2 ^ (-exponent).toNat : Nat) : Int) := by omega
  unfold meetsPow2Threshold
  rw [hz]
  apply decide_eq_decide.mpr
  change 1 ≤ quantity * ((2 ^ (-exponent).toNat : Nat) : Int) ↔ 1 ≤ quantity
  constructor
  · intro hprod
    by_contra hn
    have hnonpos := Int.mul_le_mul_of_nonneg_right (show quantity ≤ 0 by omega)
      (Int.le_of_lt factor)
    rw [Int.zero_mul] at hnonpos
    omega
  · intro pos
    have hprod := Int.mul_pos (show 0 < quantity by omega) factor
    omega

/-- Zero distinguishes the exact positive dyadic threshold from flooring the
threshold itself. One distinguishes the negative exponent from exponent +1. -/
theorem negative_threshold_not_truncated :
    meetsPow2Threshold 1 (-3) = true ∧
    meetsPow2Threshold 0 (-3) = false ∧ meetsPow2Threshold 1 1 = false := by decide

theorem bram_binary64_boundary :
    (4 * 2 * 134217727 * 134217729 : Int) = 2 ^ 57 - 8 ∧
    bramDelays { initializerDefaults with
      fftSize := 3, bramLatency := 2,
      inputBitWidth := 134217727, nInputs := 134217729, delaysBitLimit := 57 } = false := by
  decide

theorem bram_threshold_equality :
    bramDelays { initializerDefaults with
      fftSize := 4, inputBitWidth := 1, nInputs := 1, delaysBitLimit := 4,
      bramLatency := 6 } = true ∧
    bramDelays { initializerDefaults with
      fftSize := 4, inputBitWidth := 1, nInputs := 1, delaysBitLimit := 4,
      bramLatency := 7 } = false := by decide

theorem float_output_width (p : Parameters) (hf : floating p = true) :
    outputComponentWidth p = inputComponentWidth p ∧
    (coreParameters p).inputBitWidth = selectedExponent p + selectedFraction p ∧
    (coreParameters p).bitgrowth = false ∧ (coreParameters p).binPtIn = 0 ∧
    (unscrParameters p).binPt = 0 := by
  simp [coreParameters, unscrParameters, outputComponentWidth, effectiveGrowth,
    inputComponentWidth, effectiveBinPt, hf]

theorem all_child_widths (p : Parameters) :
    Casper.BiRealUnscr4x.effectiveWidth (unscrParameters p) = outputComponentWidth p := by
  cases h : floating p
  · exact fixed_child_component_width p h
  · exact (floating_child_component_width p h).trans (float_output_width p h).1.symm

theorem default_differences :
    maskDefaults.nInputs = 0 ∧ initializerDefaults.nInputs = 1 ∧
    maskDefaults.binPtIn = -1 ∧ initializerDefaults.binPtIn = 17 ∧
    publicMaskParameters.length = 29 := by decide

/-- Graph node identifiers are local to this family. There are fourteen
constructors, with natural indices representing all lane multiplicities. -/
inductive SourceNode
  | sync | shift | dataIn (index : Nat) | pack (index : Nat)
  | evenBus | oddBus | core | unscr | debus (stream : Nat)
  | syncOut | dataOut (index : Nat) | overflow | enable | valid
  deriving DecidableEq

structure SourcePort where
  node : SourceNode
  port : Nat
  deriving DecidableEq

abbrev SourceWire := SourcePort × SourcePort

def groupInputWires (group : Nat) : List SourceWire :=
  [(⟨.dataIn (4 * group), 1⟩, ⟨.pack (2 * group), 1⟩),
   (⟨.dataIn (4 * group + 1), 1⟩, ⟨.pack (2 * group), 2⟩),
   (⟨.pack (2 * group), 1⟩, ⟨.evenBus, group + 1⟩),
   (⟨.dataIn (4 * group + 2), 1⟩, ⟨.pack (2 * group + 1), 1⟩),
   (⟨.dataIn (4 * group + 3), 1⟩, ⟨.pack (2 * group + 1), 2⟩),
   (⟨.pack (2 * group + 1), 1⟩, ⟨.oddBus, group + 1⟩)]

def groupOutputWires (group : Nat) : List SourceWire :=
  (List.range 4).map fun stream =>
    (⟨.debus stream, group + 1⟩, ⟨.dataOut (4 * group + stream), 1⟩)

def fixedWires : List SourceWire :=
  [(⟨.sync, 1⟩, ⟨.core, 1⟩), (⟨.shift, 1⟩, ⟨.core, 2⟩),
   (⟨.evenBus, 1⟩, ⟨.core, 3⟩), (⟨.oddBus, 1⟩, ⟨.core, 4⟩),
   (⟨.core, 1⟩, ⟨.unscr, 1⟩), (⟨.core, 2⟩, ⟨.unscr, 2⟩),
   (⟨.core, 3⟩, ⟨.unscr, 3⟩), (⟨.core, 4⟩, ⟨.overflow, 1⟩),
   (⟨.unscr, 1⟩, ⟨.syncOut, 1⟩),
   (⟨.unscr, 2⟩, ⟨.debus 0, 1⟩), (⟨.unscr, 3⟩, ⟨.debus 1, 1⟩),
   (⟨.unscr, 4⟩, ⟨.debus 2, 1⟩), (⟨.unscr, 5⟩, ⟨.debus 3, 1⟩)]

def asyncWires : List SourceWire :=
  [(⟨.enable, 1⟩, ⟨.core, 5⟩),
   (⟨.core, 5⟩, ⟨.unscr, 4⟩), (⟨.unscr, 6⟩, ⟨.valid, 1⟩)]

def sourceWires (p : Parameters) : List SourceWire :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else fixedWires ++ (List.range p.nInputs.toNat).flatMap
    (fun group => groupInputWires group ++ groupOutputWires group) ++
    if p.async then asyncWires else []

def inputPorts (p : Parameters) : List (SourceNode × Nat) :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else [(.sync, 1), (.shift, 2)] ++
    (List.range (4 * p.nInputs.toNat)).map (fun i => (.dataIn i, 3 + i)) ++
    if p.async then [(.enable, 4 * p.nInputs.toNat + 3)] else []

def outputPorts (p : Parameters) : List (SourceNode × Nat) :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else [(.syncOut, 1)] ++
    (List.range (4 * p.nInputs.toNat)).map (fun i => (.dataOut i, 2 + i)) ++
    [(.overflow, 4 * p.nInputs.toNat + 2)] ++
    if p.async then [(.valid, 4 * p.nInputs.toNat + 3)] else []

theorem public_interface (p : Parameters)
    (h : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) :
    (inputPorts p).length = 4 * p.nInputs.toNat + 2 + (if p.async then 1 else 0) ∧
    (outputPorts p).length = 4 * p.nInputs.toNat + 2 + (if p.async then 1 else 0) := by
  cases ha : p.async <;> simp [inputPorts, outputPorts, h, ha]

theorem empty_graph (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    inputPorts p = [] ∧ outputPorts p = [] ∧ sourceWires p = [] := by
  simp [inputPorts, outputPorts, sourceWires, h]

theorem source_input_pairs (group : Nat) :
    (⟨.dataIn (4 * group), 1⟩, ⟨.pack (2 * group), 1⟩) ∈ groupInputWires group ∧
    (⟨.dataIn (4 * group + 1), 1⟩, ⟨.pack (2 * group), 2⟩) ∈ groupInputWires group ∧
    (⟨.dataIn (4 * group + 2), 1⟩, ⟨.pack (2 * group + 1), 1⟩) ∈ groupInputWires group ∧
    (⟨.dataIn (4 * group + 3), 1⟩, ⟨.pack (2 * group + 1), 2⟩) ∈ groupInputWires group := by
  simp [groupInputWires]

theorem source_output_lanes (group stream : Nat) (h : stream < 4) :
    (⟨.debus stream, group + 1⟩, ⟨.dataOut (4 * group + stream), 1⟩) ∈
      groupOutputWires group := by
  exact List.mem_map.mpr ⟨stream, List.mem_range.mpr h, rfl⟩

theorem overflow_bypasses_unscrambler :
    (⟨.core, 4⟩, ⟨.overflow, 1⟩) ∈ fixedWires := by decide

theorem async_child_handshake :
    (⟨.enable, 1⟩, ⟨.core, 5⟩) ∈ asyncWires ∧
    (⟨.core, 5⟩, ⟨.unscr, 4⟩) ∈ asyncWires ∧
    (⟨.unscr, 6⟩, ⟨.valid, 1⟩) ∈ asyncWires := by decide

theorem real_port_identity (group other stream index : Nat)
    (hs : stream < 4) (hi : index < 4)
    (h : 4 * group + stream = 4 * other + index) :
    group = other ∧ stream = index := by omega

end Casper.Blocks.FftBiplexReal4x
