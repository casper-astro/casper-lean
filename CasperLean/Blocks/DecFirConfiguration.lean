import Std
import CasperLean.Blocks.FirDblTap

/-! Resolved finite MATLAB values. Integer arrays use denominator one.
    Precise host classes and shapes are retained in the callback snapshot. -/
namespace Casper.DecFir

inductive Quantization
  | truncate | tiesAway | tiesEven
  deriving DecidableEq, Repr

inductive AdderImpl
  | behavioral | fabric | dsp48
  deriving DecidableEq, Repr

structure DecimalCoeff where
  num : Int
  den : Nat
  deriving DecidableEq, Repr


def DecimalCoeff.value (x : DecimalCoeff) : Int × Nat :=
  let g := x.num.natAbs.gcd x.den
  (x.num / g, x.den / g)

def wideFactor (kind : String) (x : DecimalCoeff) : Bool :=
  if kind = "int64" then Casper.FirDblTap.needsWords x.num (2^63-1)
  else if kind = "uint64" then Casper.FirDblTap.needsWords x.num (2^64-1)
  else false

theorem wide_factor_contract (k : String) (x : DecimalCoeff) :
    wideFactor k x = true ↔
      (k = "int64" ∧ (x.num = 2^63-1 ∨ x.num.natAbs % 2^(x.num.natAbs.log2-52) ≠ 0)) ∨
      (k = "uint64" ∧ (x.num = 2^64-1 ∨ x.num.natAbs % 2^(x.num.natAbs.log2-52) ≠ 0)) := by
  by_cases a : k = "int64"
  · subst k
    simp [wideFactor, Casper.FirDblTap.needsWords]
  · by_cases b : k = "uint64" <;> simp [wideFactor, a, b, Casper.FirDblTap.needsWords]

/-- Source `ceil(log2 n)` on the positive integer adapter domain. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + ceilLog2 ((n + 1) / 2)
termination_by n
decreasing_by omega

structure RawConfig where
  nInputs : Int := 0
  coeffs : List DecimalCoeff := [⟨3602879701896397, 36028797018963968⟩]
  coeffKind : String := "double"
  pointValid : Bool := true
  /-- None is a row vector. Some(rows,cols) is resolved MATLAB column-major storage. -/
  coeffShape : Option (Nat × Nat) := none
  outWidth : Int := 8
  outBP : Option Int := some 7
  coeffWidth : Int := 25
  coeffBP : Int := 24
  addLatency : Int := 1
  multLatency : Int := 2
  convLatency : Int := 2
  lshift : Option Int := some 1
  quantization : Quantization := .tiesAway
  absorbAdders : Bool := true
  adderImpl : AdderImpl := .dsp48
  deriving DecidableEq, Repr

def RawConfig.effectiveBP (r : RawConfig) : Int := r.outBP.getD (r.outWidth - 1)
def RawConfig.effectiveShift (r : RawConfig) : Int := r.lshift.getD 1

def RawConfig.shapeCoherent (r : RawConfig) : Prop :=
  match r.coeffShape with
  | none => True
  | some (rows, cols) => r.coeffs.length = rows * cols

instance rawConfigShapeDecidable (r : RawConfig) : Decidable r.shapeCoherent := by
  unfold RawConfig.shapeCoherent
  split <;> infer_instance


def RawConfig.isVector (r : RawConfig) : Bool :=
  match r.coeffShape with
  | none => true
  | some (rows, cols) => rows == 1 || cols == 1

/-- coeff(:).' keeps the entire column-major list, in order. -/
def RawConfig.sourceCoeffCount (r : RawConfig) : Nat := r.coeffs.length
def RawConfig.sourceCoeffs (r : RawConfig) : List DecimalCoeff := r.coeffs

def exactSymmetric (xs : List DecimalCoeff) : Bool :=
  !xs.isEmpty && (xs.map DecimalCoeff.value).take (xs.length / 2) ==
    (xs.map DecimalCoeff.value).reverse.take (xs.length / 2)

/-- On positive integer lane counts, the original ratio is an even integer
exactly when remainder zero and the integer quotient is even. -/
def selectFold (lanes : Nat) (coeffs : List DecimalCoeff) : Bool :=
  lanes != 0 && coeffs.length % lanes == 0 && coeffs.length % 2 == 0 &&
    (coeffs.length / lanes) % 2 == 0 && exactSymmetric coeffs

def RawConfig.folded (r : RawConfig) : Bool := selectFold r.nInputs.toNat r.sourceCoeffs

def RawConfig.drawnColumns (r : RawConfig) : Nat :=
  (r.sourceCoeffCount / r.nInputs.toNat) / (if r.folded then 2 else 1)

structure Config where
  lanes : Nat
  columns : Nat
  folded : Bool
  coeffs : List DecimalCoeff
  coeffKind : String := "double"
  outWidth : Nat
  outBP : Int
  coeffWidth : Nat
  coeffBP : Int
  addLatency : Nat
  multLatency : Nat
  convLatency : Nat
  lshift : Nat
  quantization : Quantization
  absorbAdders : Bool
  adderImpl : AdderImpl
  deriving DecidableEq, Repr

def Config.preSyncLatency (c : Config) : Nat :=
  c.multLatency + ceilLog2 c.lanes * c.addLatency + c.convLatency +
    (if c.folded then c.addLatency else 0)

def Config.outerLatency (c : Config) : Nat := ceilLog2 c.columns * c.addLatency

def Config.pipelineDepth (c : Config) : Nat := c.preSyncLatency + c.outerLatency

def Config.originalColumns (c : Config) : Nat :=
  (if c.folded then 2 else 1) * c.columns

def Config.historyDepth (c : Config) : Nat := c.originalColumns - 1

def Config.outerFirstStageHdl (c : Config) : Bool :=
  if c.lanes = 1 then c.absorbAdders else false

def Config.Valid (c : Config) : Prop :=
  0 < c.lanes ∧ 0 < c.columns ∧ 0 < c.outWidth ∧ 0 < c.coeffWidth ∧
    c.coeffs.length = c.lanes * c.originalColumns ∧
    (∀ coefficient ∈ c.coeffs, 0 < coefficient.den) ∧
    c.folded = selectFold c.lanes c.coeffs

def sourceConfig (r : RawConfig) : Config :=
  { lanes := r.nInputs.toNat
    columns := r.drawnColumns
    folded := r.folded
    coeffs := r.sourceCoeffs
    coeffKind := r.coeffKind
    outWidth := r.outWidth.toNat
    outBP := r.effectiveBP
    coeffWidth := r.coeffWidth.toNat
    coeffBP := r.coeffBP
    addLatency := r.addLatency.toNat
    multLatency := r.multLatency.toNat
    convLatency := r.convLatency.toNat
    lshift := r.effectiveShift.toNat
    quantization := r.quantization
    absorbAdders := r.absorbAdders
    adderImpl := r.adderImpl }


inductive AdapterError
  | negativeLanes | nonpositiveCoefficientWidth | incoherentArray | zeroDenominator
  | wideWidth | invalidPoint | nonvector | nonintegralColumns
  | nonpositiveOutputWidth | negativeMultiplierLatency | negativeConverterLatency
  | invalidAdderLatency | tooManyInputs | negativeShift
  deriving DecidableEq, Repr

inductive Resolution
  | empty
  | active (config : Config)
  | adapterError (error : AdapterError)
  deriving DecidableEq, Repr

def RawConfig.hasWide (r : RawConfig) := r.coeffs.any (wideFactor r.coeffKind)

/-- Representation guards and active source errors precede same_state. -/
def validate (r : RawConfig) : Option AdapterError :=
  if r.nInputs < 0 then some .negativeLanes
  else if r.nInputs = 0 then none
  else if r.coeffWidth ≤ 0 then some .nonpositiveCoefficientWidth
  else if ¬r.shapeCoherent then some .incoherentArray
  else if r.coeffs.any (fun x => x.den == 0) then some .zeroDenominator
  else if r.hasWide && decide (4096 < r.coeffWidth) then some .wideWidth
  else if r.hasWide && !r.pointValid then some .invalidPoint
  else if !r.isVector || r.coeffs.isEmpty then some .nonvector
  else if r.sourceCoeffCount % r.nInputs.toNat ≠ 0 then some .nonintegralColumns
  else none

/-- Post-miss adapter limits, including adder_tree's validation even at N=1. -/
def drawError (r : RawConfig) : Option AdapterError :=
  if r.outWidth ≤ 0 then some .nonpositiveOutputWidth
  else if r.multLatency < 0 then some .negativeMultiplierLatency
  else if r.convLatency < 0 then some .negativeConverterLatency
  else if r.effectiveShift < 0 then some .negativeShift
  else if r.addLatency < 0 ∨ 2^53 < r.addLatency then some .invalidAdderLatency
  else if 2^53 < r.nInputs ∨ 2^53 < r.drawnColumns then some .tooManyInputs
  else if !r.pointValid then some .invalidPoint
  else none

def resolve (r : RawConfig) : Resolution :=
  match validate r with
  | some err => .adapterError err
  | none => if r.nInputs = 0 then .empty else
      match drawError r with
      | some err => .adapterError err
      | none => .active (sourceConfig r)

inductive InitResult
  | maskMismatch | evaluationFailure | rejected (error : AdapterError) | keepExisting
  | rewireFailure | draw (result : Resolution)
  deriving DecidableEq, Repr

def initializeModel (maskMatches evaluationValid cached : Bool) (r : RawConfig) : InitResult :=
  if !maskMatches then .maskMismatch
  else match validate r with
  | some err => .rejected err
  | none => if !evaluationValid then .evaluationFailure
            else if cached then .keepExisting else .draw (resolve r)

def Resolvable (r : RawConfig) : Prop :=
  0 < r.nInputs ∧ 0 < r.coeffWidth ∧ r.shapeCoherent ∧
    r.coeffs.any (fun x => x.den == 0) = false ∧
    (r.hasWide = true → r.coeffWidth ≤ 4096) ∧ r.pointValid = true ∧
    r.isVector = true ∧ r.coeffs.length ≠ 0 ∧ r.sourceCoeffCount % r.nInputs.toNat = 0 ∧
    0 < r.outWidth ∧ 0 ≤ r.multLatency ∧ 0 ≤ r.convLatency ∧ 0 ≤ r.effectiveShift ∧
    0 ≤ r.addLatency ∧ r.addLatency ≤ 2^53 ∧ r.nInputs ≤ 2^53 ∧ r.drawnColumns ≤ 2^53

def maskDefaults : RawConfig := {}
def fallbackDefaults : RawConfig := { maskDefaults with nInputs := 1 }

theorem default_distinction : maskDefaults.nInputs = 0 ∧ fallbackDefaults.nInputs = 1 := by
  decide

theorem fallback_parameters :
    fallbackDefaults.coeffs = [⟨3602879701896397, 36028797018963968⟩] ∧
    fallbackDefaults.quantization = .tiesAway ∧ fallbackDefaults.outWidth = 8 ∧ fallbackDefaults.effectiveBP = 7 ∧
    fallbackDefaults.coeffWidth = 25 ∧ fallbackDefaults.coeffBP = 24 ∧
    fallbackDefaults.addLatency = 1 ∧ fallbackDefaults.multLatency = 2 ∧
    fallbackDefaults.convLatency = 2 ∧ fallbackDefaults.effectiveShift = 1 ∧
    fallbackDefaults.absorbAdders = true ∧ fallbackDefaults.adderImpl = .dsp48 := by
  decide

theorem legacy_binpoint (r : RawConfig) :
    ({ r with outBP := none }).effectiveBP = r.outWidth - 1 := by rfl

theorem legacy_shift (r : RawConfig) :
    ({ r with lshift := none }).effectiveShift = 1 := by rfl


theorem source_vector_count (xs : List DecimalCoeff) :
    ({ coeffs := xs } : RawConfig).sourceCoeffCount = xs.length := rfl

theorem source_vector_coefficients (xs : List DecimalCoeff) :
    ({ coeffs := xs } : RawConfig).sourceCoeffs = xs := rfl

theorem source_count_le_storage (r : RawConfig) :
    r.sourceCoeffCount ≤ r.coeffs.length := Nat.le_refl _

theorem source_coefficients_length (r : RawConfig) :
    r.sourceCoeffs.length = r.sourceCoeffCount := rfl

theorem vector_normalization (r : RawConfig) :
    ({ r with coeffShape := some (r.coeffs.length, 1) }).isVector = true ∧
    ({ r with coeffShape := some (1, r.coeffs.length) }).isVector = true ∧
    ({ r with coeffShape := some (r.coeffs.length, 1) }).sourceCoeffs = r.coeffs ∧
    sourceConfig { r with coeffShape := some (1, r.coeffs.length) } =
      sourceConfig { r with coeffShape := some (r.coeffs.length, 1) } := by
  simp [RawConfig.isVector, RawConfig.sourceCoeffs]
  rfl

theorem exact_fold_iff (n : Nat) (xs : List DecimalCoeff) :
    selectFold n xs = true ↔ n ≠ 0 ∧ xs.length % n = 0 ∧ xs.length % 2 = 0 ∧
      (xs.length / n) % 2 = 0 ∧ xs ≠ [] ∧
      (xs.take (xs.length / 2)).map DecimalCoeff.value =
      (xs.reverse.take (xs.length / 2)).map DecimalCoeff.value := by
  simp [selectFold, exactSymmetric, and_assoc, List.map_take,
    List.map_reverse]

theorem distinct_pair_unfolded (a b : DecimalCoeff) (h : a.value ≠ b.value) :
    selectFold 1 [a,b] = false := by simp [selectFold, exactSymmetric, h]

theorem exact_precision_witness :
    selectFold 1 [⟨1, 100000000000000000⟩, ⟨2, 100000000000000000⟩] = false ∧
    selectFold 1 [⟨1,2⟩, ⟨2,4⟩] = true := by decide

theorem mask_mismatch_before_cache (ev cache : Bool) (r : RawConfig) :
    initializeModel false ev cache r = .maskMismatch := by rfl

theorem evaluation_before_cache (cache : Bool) (r : RawConfig) (h : validate r = none) :
    initializeModel true false cache r = .evaluationFailure := by simp [initializeModel, h]

theorem cache_return (r : RawConfig) (h : validate r = none) :
    initializeModel true true true r = .keepExisting := by simp [initializeModel, h]

theorem changed_state_plan (r : RawConfig) (h : validate r = none) :
    initializeModel true true false r = .draw (resolve r) := by simp [initializeModel, h]

theorem validation_precedes_cache (r : RawConfig) (e : AdapterError) (ok hit : Bool)
    (h : validate r = some e) :
    initializeModel true ok hit r = .rejected e := by simp [initializeModel, h]

theorem empty_precedes_bad_settings (r : RawConfig) (h : r.nInputs = 0) :
    validate r = none ∧ resolve r = .empty := by simp [resolve, validate, h]

theorem negative_lanes_boundary (r : RawConfig) (h : r.nInputs < 0) :
    resolve r = .adapterError .negativeLanes := by simp [resolve, validate, h]

theorem active_width_required (r : RawConfig) (hn : 0 < r.nInputs) (hw : r.coeffWidth ≤ 0)
    (ev hit : Bool) : initializeModel true ev hit r = .rejected .nonpositiveCoefficientWidth := by
  apply validation_precedes_cache
  simp [validate, hw, Int.not_lt.mpr (Int.le_of_lt hn), Int.ne_of_gt hn]

theorem count_mismatch_rejected (r : RawConfig) (hn : 0 < r.nInputs)
    (hm : r.coeffs.length % r.nInputs.toNat ≠ 0) (ev hit : Bool) :
    ∃ e, initializeModel true ev hit r = .rejected e := by
  have hv : validate r ≠ none := by
    unfold validate
    simp [Int.ne_of_gt hn, RawConfig.sourceCoeffCount, hm]
    repeat' first | split | simp
  cases he : validate r with
  | none => contradiction
  | some e => exact ⟨e, validation_precedes_cache r e ev hit he⟩

theorem validation_contract (r : RawConfig) :
    validate r = if r.nInputs < 0 then some .negativeLanes
      else if r.nInputs = 0 then none
      else if r.coeffWidth ≤ 0 then some .nonpositiveCoefficientWidth
      else if ¬r.shapeCoherent then some .incoherentArray
      else if ∃ x ∈ r.coeffs, x.den = 0 then some .zeroDenominator
      else if r.hasWide = true ∧ 4096 < r.coeffWidth then some .wideWidth
      else if r.hasWide = true ∧ r.pointValid = false then some .invalidPoint
      else if r.isVector = false ∨ r.coeffs = [] then some .nonvector
      else if r.coeffs.length % r.nInputs.toNat ≠ 0 then some .nonintegralColumns
      else none := by
  by_cases h : r.coeffs.length % r.nInputs.toNat = 0 <;>
    simp [validate, RawConfig.sourceCoeffCount, List.any_eq_true, h]

theorem redraw_guards (r : RawConfig) :
    drawError r = if r.outWidth ≤ 0 then some .nonpositiveOutputWidth
      else if r.multLatency < 0 then some .negativeMultiplierLatency
      else if r.convLatency < 0 then some .negativeConverterLatency
      else if r.effectiveShift < 0 then some .negativeShift
      else if r.addLatency < 0 ∨ 9007199254740992 < r.addLatency then some .invalidAdderLatency
      else if 9007199254740992 < r.nInputs ∨ 9007199254740992 < r.drawnColumns then some .tooManyInputs
      else if r.pointValid = false then some .invalidPoint else none := by
  simp [drawError]

theorem resolved_config_unique (r : RawConfig) (c : Config)
    (h : resolve r = .active c) : c = sourceConfig r := by
  unfold resolve at h
  split at h <;> first | contradiction | skip
  split at h <;> first | contradiction | skip
  split at h <;> first | contradiction | exact (Resolution.active.inj h).symm

theorem resolve_active_iff (r : RawConfig) :
    resolve r = .active (sourceConfig r) ↔ Resolvable r := by
  have hs : resolve r = .active (sourceConfig r) ↔
      validate r = none ∧ r.nInputs ≠ 0 ∧ drawError r = none := by
    cases h : validate r <;> cases e : drawError r <;> by_cases z : r.nInputs = 0 <;>
      simp [resolve, h, e, z]
  rw [hs]
  simp [validate, drawError, Resolvable, apply_ite (fun x : Option AdapterError => x = none),
    List.length_eq_zero_iff, ne_eq]
  grind

theorem resolve_of_resolvable (r : RawConfig) (h : Resolvable r) :
    resolve r = .active (sourceConfig r) := (resolve_active_iff r).2 h

theorem active_implies_resolvable (r : RawConfig) (c : Config)
    (h : resolve r = .active c) : Resolvable r := by
  rw [resolved_config_unique r c h] at h
  exact (resolve_active_iff r).1 h

theorem selectFold_even_columns (n : Nat) (xs : List DecimalCoeff)
    (h : selectFold n xs = true) : (xs.length / n) % 2 = 0 := by
  simp [selectFold] at h
  omega

/-- Successful resolution discharges every structural premise used by the
public circuit theorem, including complete coefficient coverage and the
exact fold selection. -/
theorem resolve_active_valid (r : RawConfig) (c : Config)
    (h : resolve r = .active c) : c.Valid := by
  have hc := active_implies_resolvable r c h
  have heq := resolved_config_unique r c h
  rcases hc with ⟨hn, hw, _, hd, _, _, _, hcount, hmod, how, _⟩
  change r.sourceCoeffCount ≠ 0 at hcount
  change r.sourceCoeffs.any (fun x => x.den == 0) = false at hd
  have hlanes : 0 < r.nInputs.toNat := by omega
  have hlen := source_coefficients_length r
  have hdecomp : r.sourceCoeffCount =
      r.nInputs.toNat * (r.sourceCoeffCount / r.nInputs.toNat) := by
    have hh := Nat.mod_add_div r.sourceCoeffCount r.nInputs.toNat
    simp [hmod] at hh
    omega
  have hquot : 0 < r.sourceCoeffCount / r.nInputs.toNat := by
    by_cases hz : r.sourceCoeffCount / r.nInputs.toNat = 0
    · simp [hz] at hdecomp
      contradiction
    · exact Nat.pos_of_ne_zero hz
  have hcolumns : 0 < r.drawnColumns := by
    unfold RawConfig.drawnColumns
    cases hfold : r.folded with
    | false => simpa using hquot
    | true =>
      have hp := selectFold_even_columns r.nInputs.toNat r.sourceCoeffs hfold
      rw [hlen] at hp
      simp only [ite_true]
      omega
  have hshape : r.sourceCoeffs.length = r.nInputs.toNat *
      ((if r.folded then 2 else 1) * r.drawnColumns) := by
    rw [hlen]
    unfold RawConfig.drawnColumns
    cases hfold : r.folded with
    | false => simpa using hdecomp
    | true =>
      have hp := selectFold_even_columns r.nInputs.toNat r.sourceCoeffs hfold
      rw [hlen] at hp
      have hh := Nat.mod_add_div (r.sourceCoeffCount / r.nInputs.toNat) 2
      have hhalf : 2 * (r.sourceCoeffCount / r.nInputs.toNat / 2) =
          r.sourceCoeffCount / r.nInputs.toNat := by omega
      simpa [hhalf] using hdecomp
  have hden : ∀ x ∈ r.sourceCoeffs, 0 < x.den := by
    intro x hx
    have hnot : x.den ≠ 0 := by
      intro hz
      have hbad : r.sourceCoeffs.any (fun y => y.den == 0) = true := by
        apply List.any_eq_true.mpr
        exact ⟨x, hx, by simp [hz]⟩
      simp [hd] at hbad
    omega
  rw [heq]
  refine ⟨hlanes, hcolumns, ?_, ?_, hshape, hden, rfl⟩
  · change 0 < r.outWidth.toNat
    omega
  · change 0 < r.coeffWidth.toNat
    omega

theorem resolution_partition (r : RawConfig) :
    resolve r = .empty ∨ (∃ c, resolve r = .active c) ∨
      (∃ e, resolve r = .adapterError e) := by cases resolve r <;> simp

theorem no_fold_for_empty (n : Nat) : selectFold n [] = false := by
  simp [selectFold, exactSymmetric]

theorem folded_one_lane_pre_latency (c : Config) (hn : c.lanes = 1)
    (hf : c.folded = true) :
    c.preSyncLatency = c.multLatency + c.convLatency + c.addLatency := by
  simp [Config.preSyncLatency, ceilLog2, hn, hf]

theorem ordinary_pre_latency (c : Config) (hf : c.folded = false) :
    c.preSyncLatency = c.multLatency + ceilLog2 c.lanes * c.addLatency + c.convLatency := by
  simp [Config.preSyncLatency, hf]

theorem external_first_stage_single (c : Config) (h : c.lanes = 1) :
    c.outerFirstStageHdl = c.absorbAdders := by
  simp [Config.outerFirstStageHdl, h]

theorem external_first_stage_multiple (c : Config) (h : c.lanes ≠ 1) :
    c.outerFirstStageHdl = false := by
  simp [Config.outerFirstStageHdl, h]


theorem folded_pre_latency (c : Config) (hf : c.folded = true) :
    c.preSyncLatency = c.addLatency + c.multLatency + ceilLog2 c.lanes * c.addLatency +
      c.convLatency := by
  simp only [Config.preSyncLatency, hf, ite_true]
  omega

def zeroCoefficient : DecimalCoeff := ⟨0, 1⟩
def oneCoefficient : DecimalCoeff := ⟨1, 1⟩

theorem take_head_positive {α : Type} (xs : List α) (n : Nat) (h : 0 < n) :
    (xs.take n).head? = xs.head? := by
  cases n with
  | zero => omega
  | succ n => cases xs <;> rfl

theorem marker_breaks_exact_symmetry (tail : Nat) :
    exactSymmetric (oneCoefficient :: List.replicate (tail + 1) zeroCoefficient) = false := by
  cases h : exactSymmetric (oneCoefficient :: List.replicate (tail + 1) zeroCoefficient) with
  | false => rfl
  | true =>
    simp only [exactSymmetric, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      beq_iff_eq] at h
    have hs : 0 < (oneCoefficient :: List.replicate (tail + 1) zeroCoefficient).length / 2 := by
      simp only [List.length_cons, List.length_replicate]
      omega
    have hh := congrArg List.head? h
    rw [take_head_positive _ _ hs, take_head_positive _ _ hs] at hh
    simp only [List.map_cons, List.map_replicate, oneCoefficient, zeroCoefficient, List.head?_cons, List.reverse_cons,
      List.reverse_replicate] at hh
    rw [List.replicate_succ] at hh
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
    exact absurd hh (by decide)


theorem marker_prevents_folding (lanes tail : Nat) :
    selectFold lanes (oneCoefficient :: List.replicate tail zeroCoefficient) = false := by
  cases tail with
  | zero => simp [selectFold]
  | succ tail => simp [selectFold, marker_breaks_exact_symmetry]

def ordinaryWitness (lanes columns : Nat) : Config :=
  { lanes := lanes
    columns := columns
    folded := false
    coeffs := oneCoefficient :: List.replicate (lanes * columns - 1) zeroCoefficient
    outWidth := 8
    outBP := 7
    coeffWidth := 25
    coeffBP := 24
    addLatency := 1
    multLatency := 2
    convLatency := 2
    lshift := 1
    quantization := .tiesAway
    absorbAdders := true
    adderImpl := .dsp48 }

def foldedWitness (columns : Nat) : Config :=
  { ordinaryWitness 1 columns with
    folded := true
    coeffs := List.replicate (2 * columns) oneCoefficient }

theorem ordinary_positive_family_witness (lanes columns : Nat)
    (hn : 0 < lanes) (hc : 0 < columns) :
    (ordinaryWitness lanes columns).Valid ∧
    (ordinaryWitness lanes columns).lanes = lanes ∧
    (ordinaryWitness lanes columns).columns = columns ∧
    (ordinaryWitness lanes columns).folded = false := by
  have hp : 0 < lanes * columns := Nat.mul_pos hn hc
  have hl : (oneCoefficient :: List.replicate (lanes * columns - 1) zeroCoefficient).length =
      lanes * columns := by
    simp only [List.length_cons, List.length_replicate]
    omega
  have hd : ∀ x ∈ oneCoefficient :: List.replicate (lanes * columns - 1) zeroCoefficient,
      0 < x.den := by
    intro x hx
    simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with he | ⟨_, he⟩ <;> subst x <;> decide
  refine ⟨?_, rfl, rfl, rfl⟩
  refine ⟨hn, hc, by simp [ordinaryWitness], by simp [ordinaryWitness], ?_, hd, ?_⟩
  · simpa [Config.originalColumns, ordinaryWitness] using hl
  · change false = selectFold lanes
      (oneCoefficient :: List.replicate (lanes * columns - 1) zeroCoefficient)
    exact (marker_prevents_folding lanes _).symm


theorem repeated_coefficients_fold (columns : Nat) (h : 0 < columns) :
    selectFold 1 (List.replicate (2 * columns) oneCoefficient) = true := by
  have hp : 2 * columns ≠ 0 := by omega
  simp [selectFold, exactSymmetric, List.map_replicate, hp,
    List.reverse_replicate, Nat.mul_mod]

theorem folded_positive_family_witness (columns : Nat) (h : 0 < columns) :
    (foldedWitness columns).Valid ∧ (foldedWitness columns).lanes = 1 ∧
      (foldedWitness columns).columns = columns ∧ (foldedWitness columns).folded = true := by
  have hd : ∀ x ∈ List.replicate (2 * columns) oneCoefficient, 0 < x.den := by
    intro x hx
    have he := (List.mem_replicate.mp hx).2
    subst x
    decide
  refine ⟨?_, rfl, rfl, rfl⟩
  refine ⟨by simp [foldedWitness, ordinaryWitness], h,
    by simp [foldedWitness, ordinaryWitness], by simp [foldedWitness, ordinaryWitness],
    ?_, hd, ?_⟩
  · simp [foldedWitness, ordinaryWitness, Config.originalColumns]
  · change true = selectFold 1 (List.replicate (2 * columns) oneCoefficient)
    exact (repeated_coefficients_fold columns h).symm

/-- The legacy unparameterized fallback is a productive one-lane, one-column
configuration, whereas the library mask itself is the successful empty case. -/
theorem default_productivity_distinction :
    resolve maskDefaults = .empty ∧
    resolve fallbackDefaults = .active (sourceConfig fallbackDefaults) := by
  decide



theorem zero_input_with_invalid_unused_settings :
    resolve { nInputs := 0, coeffs := [⟨1, 0⟩], outWidth := -3, coeffWidth := -7, multLatency := -4, addLatency := -2, convLatency := -1, lshift := some (-8) } =
      .empty := by decide

theorem malformed_vectors_rejected :
    validate { nInputs := 2, coeffs := List.replicate 3 zeroCoefficient } =
      some .nonintegralColumns ∧
    validate { nInputs := 1, coeffs := [] } = some .nonvector ∧
    validate { nInputs := 2, coeffs := List.replicate 4 oneCoefficient, coeffShape := some (2, 2) } = some .nonvector ∧
    drawError { fallbackDefaults with addLatency := -7 } = some .invalidAdderLatency := by decide

theorem column_vector_active :
    resolve { nInputs := 2, coeffs := [oneCoefficient, ⟨2,1⟩], coeffShape := some (2,1) } =
      .active (sourceConfig { nInputs := 2, coeffs := [oneCoefficient, ⟨2,1⟩] }) := by decide

theorem folded_multi_lane_active :
    resolve { nInputs := 2, coeffs := List.replicate 4 oneCoefficient } =
      .active { foldedWitness 1 with lanes := 2, coeffs := List.replicate 4 oneCoefficient } := by
  decide

theorem single_lane_column_vector_active_witness :
    resolve
      { nInputs := 1
        coeffs := [oneCoefficient, ⟨2, 1⟩]
        coeffShape := some (2, 1) } =
      .active (sourceConfig
        { nInputs := 1
          coeffs := [oneCoefficient, ⟨2, 1⟩]
          coeffShape := some (2, 1) }) := by
  decide

theorem folded_single_lane_active_witness :
    resolve { nInputs := 1, coeffs := List.replicate 4 oneCoefficient } =
      .active (sourceConfig { nInputs := 1, coeffs := List.replicate 4 oneCoefficient }) := by
  decide


/-- Element syntax for the vector mat2str call and subsequent scalar call.
The double payload is the value before printing with 17 significant digits. -/
inductive Literal
  | decimal (digits : Nat) (x : DecimalCoeff)
  | shifted (kind : String) (digits : Nat) (hi lo : Int)
  deriving DecidableEq, Repr

def serialize (kind : String) (x : DecimalCoeff) : Literal :=
  if kind = "int64" ∨ kind = "uint64" then .shifted kind 17 (x.num / 4294967296) (x.num % 4294967296)
  else .decimal 17 x

def readLiteral : Literal → DecimalCoeff
  | .decimal _ x => x
  | .shifted _ _ hi lo => ⟨hi * 4294967296 + lo, 1⟩

theorem literal_contract (k : String) (x : DecimalCoeff) :
    serialize k x = (if k = "int64" ∨ k = "uint64"
      then .shifted k 17 (x.num / 2^32) (x.num % 2^32) else .decimal 17 x) ∧
    readLiteral (serialize k x) =
      (if k = "int64" ∨ k = "uint64" then ⟨x.num,1⟩ else x) := by
  refine ⟨rfl, ?_⟩
  unfold serialize
  split
  · simp only [readLiteral, DecimalCoeff.mk.injEq, and_true]
    omega
  · rfl

theorem literal_roundtrip (k : String) (x : DecimalCoeff)
    (h : k = "int64" ∨ k = "uint64" → x.den = 1) :
    readLiteral (serialize k x) = x := by
  rw [(literal_contract k x).2]
  split
  · next he => rw [← h he]
  · rfl

theorem config_projection (r : RawConfig) :
    sourceConfig r = {
      lanes := r.nInputs.toNat
      columns := (r.coeffs.length / r.nInputs.toNat) /
        (if selectFold r.nInputs.toNat r.coeffs then 2 else 1)
      folded := selectFold r.nInputs.toNat r.coeffs
      coeffs := r.coeffs
      coeffKind := r.coeffKind
      outWidth := r.outWidth.toNat
      outBP := r.outBP.getD (r.outWidth - 1)
      coeffWidth := r.coeffWidth.toNat
      coeffBP := r.coeffBP
      addLatency := r.addLatency.toNat
      multLatency := r.multLatency.toNat
      convLatency := r.convLatency.toNat
      lshift := (r.lshift.getD 1).toNat
      quantization := r.quantization
      absorbAdders := r.absorbAdders
      adderImpl := r.adderImpl } := rfl

theorem complete_latency (c : Config) :
    c.pipelineDepth = c.multLatency + ceilLog2 c.lanes * c.addLatency + c.convLatency +
      (if c.folded then c.addLatency else 0) + ceilLog2 c.columns * c.addLatency ∧
    c.historyDepth = (if c.folded then 2 else 1) * c.columns - 1 := ⟨rfl, rfl⟩

end Casper.DecFir
