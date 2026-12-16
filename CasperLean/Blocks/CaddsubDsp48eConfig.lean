import CasperLean.Blocks.CaddsubDsp48eArithmetic

/-! Resolved initializer for the pinned `casper_library_misc/caddsub_dsp48e`.
Integer fields deliberately retain negative/error cases.  The numeric fields are the integers obtained after conversion to double. -/
namespace Casper.CaddsubDsp48e

structure Params where
  mode : String := "Addition"
  nBitsA : Int := 18
  binPtA : Int := 17
  nBitsB : Int := 8
  binPtB : Int := 7
  fullPrecision : String := "on"
  nBitsC : Int := 19
  binPtC : Int := 17
  rounding : Rounding := .truncate
  overflow : Overflow := .wrap
  castLatency : Int := 0
  deriving Repr

def integerBits (p : Params) : Int := max (p.nBitsA - p.binPtA) (p.nBitsB - p.binPtB)
def fractionalBits (p : Params) : Int := max p.binPtA p.binPtB
def temporaryBp (p : Params) : Int :=
  if p.fullPrecision = "on" then 24 - (integerBits p + 1) else 24 - (integerBits p + 2)
def outputWidth (p : Params) : Int :=
  if p.fullPrecision = "on" then integerBits p + fractionalBits p + 1 else p.nBitsC
def outputBp (p : Params) : Int :=
  if p.fullPrecision = "on" then fractionalBits p else p.binPtC

inductive InitError where
  | latencyNegative | outputWidthNonpositive | outputBpInvalid
  | inputAWidth | inputBWidth | inputABpNegative | inputBBpNegative
  | inputABpTooLarge | inputBBpTooLarge | outputTooWide | invalidMode
  deriving DecidableEq, Repr

/-- Values sent to the children after validation and a cache miss. -/
structure Initialized where
  subtract : Bool
  tmpBp : Int
  width : Int
  bp : Int
  rounding : Rounding
  overflow : Overflow
  latency : Int
  deriving Repr

def initializedValues (p : Params) : Initialized :=
  { subtract := p.mode == "Subtraction", tmpBp := temporaryBp p,
    width := outputWidth p, bp := outputBp p, rounding := p.rounding,
    overflow := p.overflow, latency := p.castLatency }

/-- Integer guard order after mask_integer conversion. Manual edits are inactive
in full precision. The two popup fields here are the canonical validatestring results. -/
def initializeFresh (p : Params) : Except InitError Initialized :=
  if p.castLatency < 0 then .error .latencyNegative
  else if p.nBitsA < 1 then .error .inputAWidth
  else if p.nBitsB < 1 then .error .inputBWidth
  else if p.binPtA < 0 then .error .inputABpNegative
  else if p.binPtB < 0 then .error .inputBBpNegative
  else if p.binPtA > p.nBitsA then .error .inputABpTooLarge
  else if p.binPtB > p.nBitsB then .error .inputBBpTooLarge
  else if p.fullPrecision ≠ "on" ∧ p.nBitsC ≤ 0 then .error .outputWidthNonpositive
  else if p.fullPrecision ≠ "on" ∧ (p.binPtC < 0 ∨ p.nBitsC < p.binPtC) then .error .outputBpInvalid
  else if outputWidth p > 24 then .error .outputTooWide
  else if p.mode = "Addition" ∨ p.mode = "Subtraction" then .ok (initializedValues p)
  else .error .invalidMode

def InputsValid (p : Params) : Prop :=
  1 ≤ p.nBitsA ∧ 1 ≤ p.nBitsB ∧ 0 ≤ p.binPtA ∧ 0 ≤ p.binPtB ∧
  p.binPtA ≤ p.nBitsA ∧ p.binPtB ≤ p.nBitsB

def ManualValid (p : Params) : Prop :=
  p.fullPrecision = "on" ∨ (0 < p.nBitsC ∧ 0 ≤ p.binPtC ∧ p.binPtC ≤ p.nBitsC)

def SourceValid (p : Params) : Prop :=
  InputsValid p ∧ outputWidth p ≤ 24 ∧ 0 ≤ p.castLatency ∧
  ManualValid p ∧ (p.mode = "Addition" ∨ p.mode = "Subtraction")

def FirstError (p : Params) : InitError → Prop
  | .latencyNegative => p.castLatency < 0
  | .inputAWidth => 0 ≤ p.castLatency ∧ p.nBitsA < 1
  | .inputBWidth => 0 ≤ p.castLatency ∧ 1 ≤ p.nBitsA ∧ p.nBitsB < 1
  | .inputABpNegative => 0 ≤ p.castLatency ∧ 1 ≤ p.nBitsA ∧ 1 ≤ p.nBitsB ∧ p.binPtA < 0
  | .inputBBpNegative => 0 ≤ p.castLatency ∧ 1 ≤ p.nBitsA ∧ 1 ≤ p.nBitsB ∧ 0 ≤ p.binPtA ∧ p.binPtB < 0
  | .inputABpTooLarge => 0 ≤ p.castLatency ∧ 1 ≤ p.nBitsA ∧ 1 ≤ p.nBitsB ∧ 0 ≤ p.binPtA ∧
      0 ≤ p.binPtB ∧ p.nBitsA < p.binPtA
  | .inputBBpTooLarge => 0 ≤ p.castLatency ∧ 1 ≤ p.nBitsA ∧ 1 ≤ p.nBitsB ∧ 0 ≤ p.binPtA ∧
      0 ≤ p.binPtB ∧ p.binPtA ≤ p.nBitsA ∧ p.nBitsB < p.binPtB
  | .outputWidthNonpositive => 0 ≤ p.castLatency ∧ InputsValid p ∧
      p.fullPrecision ≠ "on" ∧ p.nBitsC ≤ 0
  | .outputBpInvalid => 0 ≤ p.castLatency ∧ InputsValid p ∧
      p.fullPrecision ≠ "on" ∧ 0 < p.nBitsC ∧ (p.binPtC < 0 ∨ p.nBitsC < p.binPtC)
  | .outputTooWide => 0 ≤ p.castLatency ∧ InputsValid p ∧ ManualValid p ∧ 24 < outputWidth p
  | .invalidMode => 0 ≤ p.castLatency ∧ InputsValid p ∧ ManualValid p ∧ outputWidth p ≤ 24 ∧
      p.mode ≠ "Addition" ∧ p.mode ≠ "Subtraction"

theorem initialize_success_iff (p : Params) (r : Initialized) :
    initializeFresh p = .ok r ↔ SourceValid p ∧ initializedValues p = r := by
  by_cases h : p.fullPrecision = "on" <;>
    simp [initializeFresh, SourceValid, InputsValid, ManualValid, h, ite_eq_iff] <;> tauto

set_option maxHeartbeats 1200000 in
theorem initialize_error_iff (p : Params) (e : InitError) :
    initializeFresh p = .error e ↔ FirstError p e := by
  cases e <;> by_cases h : p.fullPrecision = "on" <;>
    simp [initializeFresh, FirstError, InputsValid, ManualValid, h, ite_eq_iff] <;> first | omega | tauto

/-- Exact text following the block path in the two negative-point dialogs. -/
def pointDialog (p : Params) : Option String :=
  match initializeFresh p with
  | .error .inputABpNegative => some ": Input 'a' binary point must be nonnegative."
  | .error .inputBBpNegative => some ": Input 'b' binary point must be nonnegative."
  | _ => none

theorem binary_point_diagnostics (p : Params) :
    (pointDialog p = some ": Input 'a' binary point must be nonnegative." ↔
      0 ≤ p.castLatency ∧ 1 ≤ p.nBitsA ∧ 1 ≤ p.nBitsB ∧ p.binPtA < 0) ∧
    (pointDialog p = some ": Input 'b' binary point must be nonnegative." ↔
      0 ≤ p.castLatency ∧ 1 ≤ p.nBitsA ∧ 1 ≤ p.nBitsB ∧ 0 ≤ p.binPtA ∧ p.binPtB < 0) := by
  change (_ ↔ FirstError p .inputABpNegative) ∧ (_ ↔ FirstError p .inputBBpNegative)
  rw [← initialize_error_iff, ← initialize_error_iff]
  unfold pointDialog
  cases initializeFresh p with
  | error e => cases e <;> simp
  | ok r => simp

theorem configuration_coverage (p : Params) :
    ((∃ e, FirstError p e ∧ initializeFresh p = .error e) ∨
      (SourceValid p ∧ initializeFresh p = .ok (initializedValues p))) ∧
    (0 ≤ p.binPtA → 0 ≤ p.binPtB → pointDialog p = none) := by
  constructor
  · cases h : initializeFresh p with
    | error e => exact Or.inl ⟨e, (initialize_error_iff p e).mp h, rfl⟩
    | ok r =>
      have hh := (initialize_success_iff p r).mp h
      exact Or.inr ⟨hh.1, by rw [hh.2]⟩
  · intro ha hb
    unfold pointDialog
    cases h : initializeFresh p with
    | ok => rfl
    | error e =>
      have he := (initialize_error_iff p e).mp h
      cases e <;> first | rfl | simp only [FirstError] at he; omega

inductive InvocationResult where
  | unchanged | maskMismatch
  | initialized (result : Except InitError Initialized)
  deriving Repr

def «initialize» (p : Params) (sameState maskMatches : Bool) : InvocationResult :=
  match initializeFresh p with
  | .error e => .initialized (.error e)
  | .ok v =>
    if sameState then .unchanged
    else if maskMatches then .initialized (.ok v) else .maskMismatch

theorem validation_before_cache (p : Params) (hit mask : Bool) (e : InitError) (h : FirstError p e) :
    «initialize» p hit mask = .initialized (.error e) := by
  simp [«initialize», (initialize_error_iff p e).mpr h]

theorem cached_priority (p : Params) (maskMatches : Bool) (h : SourceValid p) :
    «initialize» p true maskMatches = .unchanged := by
  simp [«initialize», (initialize_success_iff p _).mpr ⟨h, rfl⟩]

theorem mask_priority (p : Params) (h : SourceValid p) :
    «initialize» p false false = .maskMismatch := by
  simp [«initialize», (initialize_success_iff p _).mpr ⟨h, rfl⟩]

theorem uncached_initialization (p : Params) :
    «initialize» p false true = .initialized (initializeFresh p) := by
  unfold «initialize»
  cases initializeFresh p <;> rfl

def realignmentWritten (p : Params) : Bool :=
  match initializeFresh p with | .ok _ => true | .error _ => false

def castsWritten (p : Params) : Bool :=
  match initializeFresh p with | .ok _ => true | .error _ => false

theorem invalid_mode_no_update (p : Params) (h : FirstError p .invalidMode) :
    realignmentWritten p = false ∧ castsWritten p = false := by
  simp [realignmentWritten, castsWritten, (initialize_error_iff p .invalidMode).mpr h]

structure Config where
  subtract : Bool
  inputWidthA : Nat
  inputBpA : Int
  inputWidthB : Nat
  inputBpB : Int
  tmpBp : Int
  output : CastCfg
  latency : Nat
  deriving Repr

def totalLatency (c : Config) : Nat := 2 + c.latency

def resolvedValues (p : Params) : Config :=
  { subtract := p.mode == "Subtraction", inputWidthA := p.nBitsA.toNat,
    inputBpA := p.binPtA, inputWidthB := p.nBitsB.toNat, inputBpB := p.binPtB,
    tmpBp := temporaryBp p,
    output := {
      width := (outputWidth p).toNat, bp := outputBp p,
      rounding := p.rounding, overflow := p.overflow },
    latency := p.castLatency.toNat }

inductive ResolutionError where
  | source (error : InitError)
  deriving DecidableEq, Repr

def resolve (p : Params) : Except ResolutionError Config :=
  match initializeFresh p with
  | .error e => .error (.source e)
  | .ok _ => .ok (resolvedValues p)

def Supported (p : Params) : Prop := SourceValid p

theorem resolve_success_iff (p : Params) (c : Config) :
    resolve p = .ok c ↔ Supported p ∧ resolvedValues p = c := by
  unfold resolve Supported
  cases h : initializeFresh p with
  | error e =>
    have hn : ¬SourceValid p := by
      intro hv
      have hs := (initialize_success_iff p _).mpr ⟨hv, rfl⟩
      simp [h] at hs
    simp [hn]
  | ok r => simp [((initialize_success_iff p r).mp h).1]

theorem supported_width (p : Params) (h : Supported p) :
    0 < (resolvedValues p).output.width ∧ (resolvedValues p).output.width ≤ 24 := by
  obtain ⟨hi, ho, _, hm, _⟩ := h
  unfold InputsValid at hi
  unfold ManualValid at hm
  simp only [resolvedValues]
  by_cases hf : p.fullPrecision = "on" <;>
    simp [outputWidth, integerBits, fractionalBits, hf] at ho hm ⊢ <;> omega

theorem supported_latency (p : Params) (h : Supported p) :
    (totalLatency (resolvedValues p) : Int) = 2 + p.castLatency := by
  simp [totalLatency, resolvedValues, Int.toNat_of_nonneg h.2.2.1]

theorem full_precision_derived (p : Params) (h : p.fullPrecision = "on") :
    outputWidth p = integerBits p + fractionalBits p + 1 ∧
    outputBp p = fractionalBits p ∧
    temporaryBp p = fractionalBits p + 24 - outputWidth p := by
  simp [outputWidth, outputBp, temporaryBp, h]
  omega

theorem manual_precision_derived (p : Params) (h : p.fullPrecision ≠ "on") :
    outputWidth p = p.nBitsC ∧ outputBp p = p.binPtC ∧
    temporaryBp p = 24 - (integerBits p + 2) := by
  simp [outputWidth, outputBp, temporaryBp, h]

/-- The GUI disables these fields in full-precision mode, but the initializer
still forwards all three. No rounding, overflow, or latency mode is dropped. -/
theorem controls_forwarded (p : Params) :
    (resolvedValues p).output.rounding = p.rounding ∧
    (resolvedValues p).output.overflow = p.overflow ∧
    (resolvedValues p).latency = p.castLatency.toNat := by exact ⟨rfl, rfl, rfl⟩

theorem default_supported : Supported ({} : Params) := by
  unfold Supported SourceValid InputsValid ManualValid
  decide

theorem default_parameters :
    temporaryBp ({} : Params) = 22 ∧ outputWidth ({} : Params) = 19 ∧
    outputBp ({} : Params) = 17 ∧ totalLatency (resolvedValues ({} : Params)) = 2 := by decide

theorem latency_precedes_width :
    initializeFresh ({
      nBitsA := -1, nBitsB := -1, binPtA := -2,
      mode := "invalid", castLatency := -1 } : Params) = .error .latencyNegative := by rfl

theorem zero_output_is_source_error :
    resolve ({ fullPrecision := "off", nBitsC := 0 } : Params) =
      .error (.source .outputWidthNonpositive) := by rfl

theorem negative_latency_is_source_error :
    resolve ({ castLatency := -1 } : Params) = .error (.source .latencyNegative) := by rfl

theorem initialized_parameters (p : Params) (h : SourceValid p) :
    initializeFresh p = .ok
      ⟨p.mode == "Subtraction",
       24 - (max (p.nBitsA - p.binPtA) (p.nBitsB - p.binPtB) +
         if p.fullPrecision = "on" then 1 else 2),
       if p.fullPrecision = "on" then
         max (p.nBitsA - p.binPtA) (p.nBitsB - p.binPtB) + max p.binPtA p.binPtB + 1
       else p.nBitsC,
       if p.fullPrecision = "on" then max p.binPtA p.binPtB else p.binPtC,
       p.rounding, p.overflow, p.castLatency⟩ := by
  apply (initialize_success_iff _ _).mpr
  refine ⟨h, ?_⟩
  by_cases hf : p.fullPrecision = "on" <;>
    simp [initializedValues, outputWidth, outputBp, temporaryBp, integerBits, fractionalBits, hf]

theorem zero_points_valid (p : Params) (ha : p.binPtA = 0) (hb : p.binPtB = 0)
    (hwa : 1 ≤ p.nBitsA) (hwb : 1 ≤ p.nBitsB) (hl : 0 ≤ p.castLatency)
    (hm : ManualValid p) (hw : outputWidth p ≤ 24)
    (hop : p.mode = "Addition" ∨ p.mode = "Subtraction") :
    initializeFresh p = .ok (initializedValues p) ∧ pointDialog p = none := by
  have hv : InputsValid p := by unfold InputsValid; omega
  exact ⟨(initialize_success_iff _ _).mpr ⟨⟨hv, hw, hl, hm, hop⟩, rfl⟩,
    (configuration_coverage p).2 (by omega) (by omega)⟩

/-- The registered interpreter receives exactly the validated child settings.
This also fixes both input formats and explicitly selects subtraction. -/
theorem resolved_parameters (p : Params) (c : Config) (hc : resolve p = .ok c) :
    c = ⟨if p.mode = "Addition" then false else true,
      p.nBitsA.toNat, p.binPtA, p.nBitsB.toNat, p.binPtB,
      24 - (max (p.nBitsA - p.binPtA) (p.nBitsB - p.binPtB) +
        if p.fullPrecision = "on" then 1 else 2),
      ⟨(if p.fullPrecision = "on" then
         max (p.nBitsA - p.binPtA) (p.nBitsB - p.binPtB) + max p.binPtA p.binPtB + 1
        else p.nBitsC).toNat,
       if p.fullPrecision = "on" then max p.binPtA p.binPtB else p.binPtC,
       p.rounding, p.overflow⟩, p.castLatency.toNat⟩ := by
  obtain ⟨hs, rfl⟩ := (resolve_success_iff p c).mp hc
  rcases hs.2.2.2.2 with h | h <;> by_cases hf : p.fullPrecision = "on" <;>
    simp [resolvedValues, h, hf, temporaryBp, integerBits, fractionalBits, outputWidth, outputBp]

end Casper.CaddsubDsp48e
