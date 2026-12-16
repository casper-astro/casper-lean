import Std

/-!
# Source-grounded polynomial configuration and structure

CASPER `casper_library_misc/polynomial`, xzackli/mlib_devel at
`ae0a1f9e9c6024a59410d6ca41f0443e9f646898`, polynomial_init.m 39–229.
Degree validation precedes both reuse and bypass. The additional width and
latency checks describe the resolved arithmetic adapter. PolynomialInit
handles the evaluated mask boundary and the drawing cache.
-/

namespace Casper.Polynomial

inductive Quantization where
  | truncate
  | nearestAway
  | nearestEven
  deriving DecidableEq, Repr

inductive Overflow where
  | wrap
  | saturate
  | error
  deriving DecidableEq, Repr

/-- Exact popup values in the unchanged SID 96 mask. -/
def quantPopup : Quantization → String
  | .truncate => "Truncate"
  | .nearestAway => "Round  (unbiased: +/- Inf)"
  | .nearestEven => "Round  (unbiased: even values)"

def overflowPopup : Overflow → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .error => "Error"

def normalizeOptions (q o : String) : String × String :=
  (if q = "Round  (unbiased: even values)" then "Round  (unbiased: Even Values)" else q,
   if o = "Error" then "Flag as error" else o)

theorem normalize_options_exact (q o : String) :
    normalizeOptions q o =
      (if "Round  (unbiased: even values)" = q then "Round  (unbiased: Even Values)" else q,
       if "Error" = o then "Flag as error" else o) := by
  simp only [normalizeOptions, eq_comm]

def convertOptions (q : Quantization) (o : Overflow) :=
  normalizeOptions (quantPopup q) (overflowPopup o)

theorem canonical_convert_options (q : Quantization) (o : Overflow) :
    convertOptions q o =
      ((match q with
        | .truncate => "Truncate"
        | .nearestAway => "Round  (unbiased: +/- Inf)"
        | .nearestEven => "Round  (unbiased: Even Values)"),
       (match o with
        | .wrap => "Wrap"
        | .saturate => "Saturate"
        | .error => "Flag as error")) := by
  cases q <;> cases o <;> decide

/-- The ten resolved public mask parameters; integers retain negative cases. -/
structure Params where
  nPolys : Int
  degree : Int
  multLatency : Int
  convLatency : Int
  bitsIn : Int
  binPtIn : Int
  bitsOut : Int
  binPtOut : Int
  quantization : Quantization
  overflow : Overflow
  deriving DecidableEq, Repr

/-- SID 96 stored mask defaults, distinct from initializer fallback defaults. -/
def maskDefaults : Params :=
  { nPolys := 0, degree := 0, multLatency := 2, convLatency := 2,
    bitsIn := 8, binPtIn := 0, bitsOut := 18, binPtOut := 17,
    quantization := .truncate, overflow := .wrap }

/-- `polynomial_init.m` lines 44–47; not the stored library defaults. -/
def fallbackDefaults : Params :=
  { maskDefaults with nPolys := 1, degree := 3 }

/-- Misc delay expression at source lines 75–80. -/
def sourceSidebandDelay (degree multLatency convLatency : Int) : Int :=
  (degree + 1) * multLatency + convLatency

/-- Last x-delay expression at source lines 128–129. -/
def sourceFinalXDelay (degree multLatency convLatency : Int) : Int :=
  min (degree + 1) 3 * multLatency + convLatency

/-- Delays added to the x chain by source lines 113–121. -/
def sourcePrefixXDelay (degree multLatency : Int) : Int :=
  max (degree - 2) 0 * multLatency

/-- Coefficient input ports, source lines 158–161 and 182–184. -/
def coefficientPort (degree : Int) (poly coefficient : Nat) : Int :=
  3 + (poly : Int) * (degree + 1) + (coefficient : Int)

/-- Polynomial result output ports, source line 218. -/
def polynomialPort (poly : Nat) : Nat := 3 + poly

/-- Value-path delay from the a0 delay, adders and output converter. -/
def sourceValueDelay (degree multLatency convLatency : Int) : Int :=
  (degree + 1) * multLatency + convLatency

/-- No public flow-control or reset ports occur in the initializer. -/
structure Controls where
  enable : Bool
  reset : Bool
  valid : Bool
  ready : Bool
  overflowFlag : Bool
  deriving DecidableEq, Repr

def publicControls : Controls := ⟨false, false, false, false, false⟩

/-- Compact raw blueprint; it does not declare vendor-invalid plans executable. -/
structure RawPlan where
  bypass : Bool
  nPolys : Nat
  coefficientCount : Nat
  inputs : Nat
  outputs : Nat
  miscDelay : Int
  xPrefixDelay : Int
  xFinalDelay : Int
  valueDelay : Int
  deriving DecidableEq, Repr

private def bypassPlan : RawPlan :=
  { bypass := true, nPolys := 0, coefficientCount := 0,
    inputs := 2, outputs := 2, miscDelay := 0,
    xPrefixDelay := 0, xFinalDelay := 0, valueDelay := 0 }

private def activePlan (p : Params) : RawPlan :=
  { bypass := false,
    nPolys := p.nPolys.toNat,
    coefficientCount := p.degree.toNat + 1,
    inputs := 2 + p.nPolys.toNat * (p.degree.toNat + 1),
    outputs := 2 + p.nPolys.toNat,
    miscDelay := sourceSidebandDelay p.degree p.multLatency p.convLatency,
    xPrefixDelay := sourcePrefixXDelay p.degree p.multLatency,
    xFinalDelay := sourceFinalXDelay p.degree p.multLatency p.convLatency,
    valueDelay := sourceValueDelay p.degree p.multLatency p.convLatency }

/-- No raw drawing is generated for a rejected degree. -/
def plan (p : Params) : Option RawPlan :=
  if p.degree < 0 then none else some (if p.nPolys ≤ 0 then bypassPlan else activePlan p)

/-- Resolved model validation failures, in the documented adapter order. -/
inductive ResolveError where
  | negativeMultLatency
  | negativeConvLatency
  | invalidInputWidth
  | invalidOutputWidth
  | invalidDegree
  deriving DecidableEq, Repr

structure ActiveConfig where
  nPolys : Nat
  degree : Int
  multLatency : Nat
  convLatency : Nat
  bitsIn : Nat
  binPtIn : Int
  bitsOut : Nat
  binPtOut : Int
  quantization : Quantization
  overflow : Overflow
  nPolys_pos : 0 < nPolys
  bitsOut_pos : 0 < bitsOut
  degree_nonnegative : 0 ≤ degree
  deriving Repr

/-- Number of positive-degree coefficient and addition stages. -/
def activeDegree (c : ActiveConfig) : Nat := c.degree.toNat

/-- Explicit Signed Convert width, source line 95. -/
def xWidth (c : ActiveConfig) : Nat := c.bitsIn + 1

/-- Source expression for misc and x sidebands, before conversion to Nat. -/
def sidebandExpr (c : ActiveConfig) : Int :=
  sourceSidebandDelay c.degree (c.multLatency : Int) (c.convLatency : Int)

def sidebandLatency (c : ActiveConfig) : Nat := (sidebandExpr c).toNat

/-- All x-chain delays inserted before the final delay, source lines 113–121. -/
def xPrefixLatency (c : ActiveConfig) : Nat :=
  (activeDegree c - 2) * c.multLatency

/-- The separately represented last x-delay, source lines 128–134. -/
def xFinalLatency (c : ActiveConfig) : Nat :=
  (sourceFinalXDelay c.degree (c.multLatency : Int) (c.convLatency : Int)).toNat

/-- Every value has a0's initial multiplier-latency delay plus all add stages. -/
def valueLatency (c : ActiveConfig) : Nat :=
  (activeDegree c + 1) * c.multLatency + c.convLatency

/-- Power n uses the tap before the update at lines 113–121. -/
def powerLeftDelay (c : ActiveConfig) (n : Nat) : Nat :=
  (n - 2) * c.multLatency

/-- Coefficients n>1 are delayed (n−1)*L, source lines 187–195. -/
def coefficientDelay (c : ActiveConfig) (n : Nat) : Nat :=
  (n - 1) * c.multLatency

/-- Counts and numeric public port positions of the resolved interface. -/
structure Interface where
  inputs : Nat
  outputs : Nat
  miscInput : Nat := 1
  xInput : Nat := 2
  miscOutput : Nat := 1
  xOutput : Nat := 2
  controls : Controls := publicControls
  deriving DecidableEq, Repr

def activeInterface (c : ActiveConfig) : Interface :=
  { inputs := 2 + c.nPolys * (activeDegree c + 1),
    outputs := 2 + c.nPolys }

/-- All instantiated primitive families, without assuming any vendor defaults. -/
structure PrimitiveCounts where
  miscDelays : Nat
  xConverts : Nat
  xDelays : Nat
  powerMults : Nat
  coefficientDelays : Nat
  coefficientMults : Nat
  addSubs : Nat
  outputConverts : Nat
  deriving DecidableEq, Repr

def primitiveCounts (c : ActiveConfig) : PrimitiveCounts :=
  { miscDelays := 1,
    xConverts := 1,
    xDelays := (activeDegree c - 2) + 1,
    powerMults := activeDegree c - 1,
    coefficientDelays := c.nPolys * (1 + (activeDegree c - 1)),
    coefficientMults := c.nPolys * activeDegree c,
    addSubs := c.nPolys * activeDegree c,
    outputConverts := c.nPolys }

inductive Resolved where
  | bypass
  | active (config : ActiveConfig)
  deriving Repr

def interface : Resolved → Interface
  | .bypass => { inputs := 2, outputs := 2 }
  | .active c => activeInterface c

/-- Source degree gate and count split, followed by the arithmetic adapter. -/
def resolve (p : Params) : Except ResolveError Resolved :=
  if hd : p.degree < 0 then .error .invalidDegree
  else if hn : p.nPolys ≤ 0 then .ok .bypass
  else if p.multLatency < 0 then .error .negativeMultLatency
  else if p.convLatency < 0 then .error .negativeConvLatency
  else if p.bitsIn < 0 then .error .invalidInputWidth
  else if hw : p.bitsOut ≤ 0 then .error .invalidOutputWidth
  else .ok (.active {
    nPolys := p.nPolys.toNat, degree := p.degree,
    multLatency := p.multLatency.toNat, convLatency := p.convLatency.toNat,
    bitsIn := p.bitsIn.toNat, binPtIn := p.binPtIn,
    bitsOut := p.bitsOut.toNat, binPtOut := p.binPtOut,
    quantization := p.quantization, overflow := p.overflow,
    nPolys_pos := by omega, bitsOut_pos := by omega, degree_nonnegative := by omega })

/-- Observable resolution class, with every rejection reason retained. -/
inductive ResolutionTag where
  | bypass
  | active
  | rejected (reason : ResolveError)
  deriving DecidableEq, Repr

def resolutionTag : Except ResolveError Resolved → ResolutionTag
  | .ok .bypass => .bypass
  | .ok (.active _) => .active
  | .error e => .rejected e

/-- Independent integer-inequality partition of the adapter domain.
This definition neither calls resolve nor inspects its output. -/
def classifyParams (p : Params) : ResolutionTag :=
  if p.degree < 0 then .rejected .invalidDegree
  else if p.nPolys < 1 then .bypass
  else if p.multLatency < 0 then .rejected .negativeMultLatency
  else if p.convLatency < 0 then .rejected .negativeConvLatency
  else if p.bitsIn + 1 ≤ 0 then .rejected .invalidInputWidth
  else if p.bitsOut < 1 then .rejected .invalidOutputWidth
  else .active

def ActiveAdmissible (p : Params) : Prop :=
  0 ≤ p.degree ∧ 0 < p.nPolys ∧ 0 ≤ p.multLatency ∧ 0 ≤ p.convLatency ∧
    0 < p.bitsIn + 1 ∧ 0 < p.bitsOut

theorem resolve_partition (p : Params) :
    resolutionTag (resolve p) = classifyParams p := by
  unfold classifyParams resolve
  simp only [show p.nPolys < 1 ↔ p.nPolys ≤ 0 by omega,
      show p.bitsIn + 1 ≤ 0 ↔ p.bitsIn < 0 by omega,
      show p.bitsOut < 1 ↔ p.bitsOut ≤ 0 by omega]
  repeat' first | rfl | split

theorem resolve_active_iff (p : Params) :
    resolutionTag (resolve p) = .active ↔ ActiveAdmissible p := by
  rw [resolve_partition]
  unfold classifyParams ActiveAdmissible
  repeat' first | split | (simp only [reduceCtorEq, false_iff, true_iff]; omega)

/-- Every emitted field is tied back to the supplied parameter, including
binary points and the two independent popup choices. -/
theorem resolve_active_fields (p : Params) (c : ActiveConfig)
    (h : resolve p = .ok (.active c)) :
    (c.nPolys : Int) = p.nPolys ∧ c.degree = p.degree ∧
    (c.multLatency : Int) = p.multLatency ∧ (c.convLatency : Int) = p.convLatency ∧
    (c.bitsIn : Int) = p.bitsIn ∧ c.binPtIn = p.binPtIn ∧
    (c.bitsOut : Int) = p.bitsOut ∧ c.binPtOut = p.binPtOut ∧
    c.quantization = p.quantization ∧ c.overflow = p.overflow := by
  unfold resolve at h
  repeat' first | split at h | (cases h; done)
  cases h
  simp only [and_true, true_and]
  omega

theorem negative_degree_rejected (p : Params) (hd : p.degree < 0) :
    resolve p = .error .invalidDegree ∧ plan p = none := by
  simp [resolve, plan, hd]

/-- Public adapter classification, used without comparing proof fields. -/
def activeResult : Except ResolveError Resolved → Bool
  | .ok (.active _) => true
  | _ => false

theorem activeResult_iff (r : Except ResolveError Resolved) :
    activeResult r = true ↔ resolutionTag r = .active := by
  cases r with
  | error e => simp [activeResult, resolutionTag]
  | ok r => cases r <;> simp [activeResult, resolutionTag]

/-- Source branches for nonpositive count ignore arithmetic configuration. -/
theorem resolve_bypass (p : Params) (hd : 0 ≤ p.degree) (h : p.nPolys ≤ 0) :
    resolve p = .ok .bypass := by simp [resolve, Int.not_lt.mpr hd, h]

theorem plan_bypass (p : Params) (hd : 0 ≤ p.degree) (h : p.nPolys ≤ 0) :
    plan p = some ⟨true, 0, 0, 2, 2, 0, 0, 0, 0⟩ := by
  simp [plan, Int.not_lt.mpr hd, h, bypassPlan]

theorem plan_active (p : Params) (hd : 0 ≤ p.degree) (h : 0 < p.nPolys) :
    plan p = some ⟨false, p.nPolys.toNat, p.degree.toNat + 1,
      2 + p.nPolys.toNat * (p.degree.toNat + 1), 2 + p.nPolys.toNat,
      (p.degree + 1) * p.multLatency + p.convLatency,
      max (p.degree - 2) 0 * p.multLatency,
      min (p.degree + 1) 3 * p.multLatency + p.convLatency,
      (p.degree + 1) * p.multLatency + p.convLatency⟩ := by
  simp only [plan, ite_eq_right (Int.not_lt.mpr hd), ite_eq_right (Int.not_le.mpr h)]
  rfl

theorem mask_default_bypass : resolve maskDefaults = .ok .bypass := by rfl

theorem defaults_are_distinct : maskDefaults ≠ fallbackDefaults := by decide

theorem fallback_default_active : activeResult (resolve fallbackDefaults) = true := by decide

theorem no_public_controls : publicControls = ⟨false, false, false, false, false⟩ := by rfl

theorem positive_widths (c : ActiveConfig) : 0 < xWidth c ∧ 0 < c.bitsOut := by
  exact ⟨by simp [xWidth], c.bitsOut_pos⟩

theorem positive_count (c : ActiveConfig) : 0 < c.nPolys := c.nPolys_pos

theorem active_interface_shape (c : ActiveConfig) :
    (activeInterface c).inputs = 2 + c.nPolys * (activeDegree c + 1) ∧
    (activeInterface c).outputs = 2 + c.nPolys ∧
    (activeInterface c).controls = publicControls := by
  exact ⟨rfl, rfl, rfl⟩

theorem interface_sideband_ports (r : Resolved) :
    (interface r).miscInput = 1 ∧ (interface r).xInput = 2 ∧
    (interface r).miscOutput = 1 ∧ (interface r).xOutput = 2 := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Constant coefficients always occupy port 3 in the singleton circuit. -/
theorem singleton_constant_port (degree : Int) : coefficientPort degree 0 0 = 3 := by
  simp [coefficientPort]

/-- Within one polynomial the declared coefficient ordering is injective. -/
theorem coefficient_port_injective (degree : Int) (poly n m : Nat) :
    coefficientPort degree poly n = coefficientPort degree poly m ↔ n = m := by
  simp only [coefficientPort]
  omega

private theorem packed_index_injective (stride p q n m : Nat)
    (hn : n < stride) (hm : m < stride)
    (he : p * stride + n = q * stride + m) : p = q ∧ n = m := by
  have hpq : p = q := by
    by_cases hpq : p = q
    · exact hpq
    · by_cases hlt : p < q
      · have hstep := Nat.mul_le_mul_right stride (show p + 1 ≤ q by omega)
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
      · have hstep := Nat.mul_le_mul_right stride (show q + 1 ≤ p by omega)
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
  subst q
  exact ⟨rfl, by omega⟩

/-- Distinct polynomial/coefficient identities cannot alias any valid input port. -/
theorem coefficient_ports_injective (degree : Int) (p q n m : Nat)
    (hd : 0 ≤ degree) (hn : (n : Int) ≤ degree) (hm : (m : Int) ≤ degree)
    (he : coefficientPort degree p n = coefficientPort degree q m) : p = q ∧ n = m := by
  have hdegree : (degree.toNat : Int) = degree := by omega
  have hcast : ((p * (degree.toNat + 1) + n : Nat) : Int) =
      ((q * (degree.toNat + 1) + m : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    rw [hdegree]
    unfold coefficientPort at he
    omega
  have hnat : p * (degree.toNat + 1) + n = q * (degree.toNat + 1) + m := by omega
  exact packed_index_injective (degree.toNat + 1) p q n m (by omega) (by omega) hnat

theorem polynomial_port_injective (p q : Nat) :
    polynomialPort p = polynomialPort q ↔ p = q := by
  simp [polynomialPort]

theorem active_ports (c : ActiveConfig) (p n : Nat) (hp : p < c.nPolys)
    (hn : n ≤ activeDegree c) :
    coefficientPort c.degree p n = 3 + (p : Int) * (c.degree + 1) + n ∧
    3 ≤ coefficientPort c.degree p n ∧
    coefficientPort c.degree p n ≤ ((activeInterface c).inputs : Int) ∧
    polynomialPort p = 3 + p ∧ polynomialPort p ≤ (activeInterface c).outputs := by
  have hd : (activeDegree c : Int) = c.degree := Int.toNat_of_nonneg c.degree_nonnegative
  have h := Nat.mul_le_mul_right (activeDegree c + 1) (show p + 1 ≤ c.nPolys from hp)
  rw [Nat.add_mul, Nat.one_mul] at h
  have he : coefficientPort c.degree p n = ((3 + p * (activeDegree c + 1) + n : Nat) : Int) := by
    simp [coefficientPort, hd]
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩ <;> simp only [he, activeInterface, polynomialPort] <;> omega

theorem active_ports_unique (c : ActiveConfig) (p q n m : Nat)
    (hn : n ≤ activeDegree c) (hm : m ≤ activeDegree c)
    (he : coefficientPort c.degree p n = coefficientPort c.degree q m) : p = q ∧ n = m := by
  have hd := c.degree_nonnegative
  unfold activeDegree at hn hm
  exact coefficient_ports_injective c.degree p q n m hd (by omega) (by omega) he

theorem ActiveConfig.sideband_nonnegative (c : ActiveConfig) :
    0 ≤ sourceSidebandDelay c.degree (c.multLatency : Int) (c.convLatency : Int) := by
  have hd := c.degree_nonnegative
  exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)

/-- The sum of prefix and final x delays equals the source misc delay,
including negative degree.  Multiplication is factored explicitly. -/
theorem source_x_delay_alignment (degree l c : Int) :
    sourcePrefixXDelay degree l + sourceFinalXDelay degree l c =
      sourceSidebandDelay degree l c := by
  have h : max (degree - 2) 0 + min (degree + 1) 3 = degree + 1 := by omega
  unfold sourcePrefixXDelay sourceFinalXDelay sourceSidebandDelay
  rw [← Int.add_assoc, ← Int.add_mul, h]

/-- The final delay remains nonnegative for every accepted signed degree. -/
theorem x_final_delay_nonnegative (c : ActiveConfig) :
    0 ≤ sourceFinalXDelay c.degree (c.multLatency : Int) (c.convLatency : Int) := by
  rcases Int.le_total c.degree 2 with h | h
  · have hm : min (c.degree + 1) 3 = c.degree + 1 := Int.min_eq_left (by omega)
    simpa [sourceFinalXDelay, sourceSidebandDelay, hm] using c.sideband_nonnegative
  · have hm : min (c.degree + 1) 3 = 3 := Int.min_eq_right (by omega)
    simp only [sourceFinalXDelay, hm]
    omega

/-- Conversion to natural cycle counts preserves the accepted source expression. -/
theorem sideband_latency_cast (c : ActiveConfig) :
    (sidebandLatency c : Int) = sidebandExpr c := by
  have h := c.sideband_nonnegative
  unfold sidebandLatency sidebandExpr
  omega

/-- The natural x prefix is exactly the signed source prefix expression. -/
theorem x_prefix_latency_cast (c : ActiveConfig) :
    (xPrefixLatency c : Int) = sourcePrefixXDelay c.degree (c.multLatency : Int) := by
  have hn : ((c.degree.toNat - 2 : Nat) : Int) = max (c.degree - 2) 0 := by omega
  unfold xPrefixLatency activeDegree sourcePrefixXDelay
  rw [Int.natCast_mul, hn]

/-- No negative final delay is silently truncated by the resolved adapter. -/
theorem x_final_latency_cast (c : ActiveConfig) :
    (xFinalLatency c : Int) =
      sourceFinalXDelay c.degree (c.multLatency : Int) (c.convLatency : Int) := by
  have h := x_final_delay_nonnegative c
  unfold xFinalLatency
  omega

/-- Actual sequential x prefix and final delays equal the misc sideband delay. -/
theorem x_total_latency (c : ActiveConfig) :
    xPrefixLatency c + xFinalLatency c = sidebandLatency c := by
  have h := source_x_delay_alignment c.degree (c.multLatency : Int) (c.convLatency : Int)
  have hp := x_prefix_latency_cast c
  have hf := x_final_latency_cast c
  have hs := sideband_latency_cast c
  unfold sidebandExpr at hs
  omega

theorem same_event_latency (c : ActiveConfig) :
    sidebandLatency c = valueLatency c := by
  have h := sideband_latency_cast c
  have hd : (activeDegree c : Int) = c.degree := Int.toNat_of_nonneg c.degree_nonnegative
  have he : (valueLatency c : Int) = sidebandExpr c := by
    simp [valueLatency, sidebandExpr, sourceSidebandDelay, hd]
  omega

/-- Positive-width, positive-count, nonnegative-degree family used for witnesses. -/
def positiveParams (countPred degree l c bitsIn bitsOutPred : Nat)
    (binPtIn binPtOut : Int) (q : Quantization) (o : Overflow) : Params :=
  { nPolys := (countPred + 1 : Nat), degree := degree,
    multLatency := l, convLatency := c,
    bitsIn := bitsIn, binPtIn := binPtIn,
    bitsOut := (bitsOutPred + 1 : Nat), binPtOut := binPtOut,
    quantization := q, overflow := o }

/-- Every positive-size, nonnegative-degree class has resolved configurations,
for all bit points and all nine quantization/overflow combinations. -/
theorem positive_config_witness (countPred degree l c bitsIn bitsOutPred : Nat)
    (binPtIn binPtOut : Int) (q : Quantization) (o : Overflow) :
    activeResult (resolve
      (positiveParams countPred degree l c bitsIn bitsOutPred binPtIn binPtOut q o)) = true := by
  rw [activeResult_iff, resolve_active_iff]
  simp only [ActiveAdmissible, positiveParams]
  omega

/-- Negative-count bypass beats every invalid arithmetic parameter. -/
theorem bypass_validation_priority (n : Nat) :
    resolve { fallbackDefaults with nPolys := .negSucc n, multLatency := (-1), convLatency := (-1), bitsIn := (-1), bitsOut := 0 } =
      .ok .bypass := by rfl

theorem multiplier_validation_priority :
    resolve { fallbackDefaults with multLatency := (-1), convLatency := (-1), bitsIn := (-1), bitsOut := 0 } = .error .negativeMultLatency := by rfl

theorem converter_validation_priority :
    resolve { fallbackDefaults with convLatency := -1, bitsIn := -1, bitsOut := 0 } =
      .error .negativeConvLatency := by rfl

theorem input_width_validation_priority :
    resolve { fallbackDefaults with bitsIn := -1, bitsOut := 0 } =
      .error .invalidInputWidth := by rfl

theorem output_width_validation_priority :
    resolve { fallbackDefaults with bitsOut := 0 } =
      .error .invalidOutputWidth := by rfl

theorem generated_counts (c : ActiveConfig) :
    primitiveCounts c = ⟨1, 1, c.degree.toNat - 2 + 1, c.degree.toNat - 1,
      c.nPolys * (1 + (c.degree.toNat - 1)), c.nPolys * c.degree.toNat,
      c.nPolys * c.degree.toNat, c.nPolys⟩ ∧
    interface (.active c) = ⟨2 + c.nPolys * (c.degree.toNat + 1), 2 + c.nPolys,
      1, 2, 1, 2, ⟨false, false, false, false, false⟩⟩ ∧
    interface .bypass = ⟨2, 2, 1, 2, 1, 2, ⟨false, false, false, false, false⟩⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem tap_schedule (c : ActiveConfig) (k : Nat) (hk : k + 2 ≤ activeDegree c) :
    powerLeftDelay c (k + 2) = k * c.multLatency ∧
    coefficientDelay c (k + 2) = (k + 1) * c.multLatency ∧
    k * c.multLatency ≤ xPrefixLatency c := by
  exact ⟨rfl, rfl, Nat.mul_le_mul_right _ (by omega)⟩

end Casper.Polynomial
