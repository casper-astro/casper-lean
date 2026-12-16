import Std

/-!
Resolved fixed-point model for casper_library_correlator/cmac, SID 810,
mlib_devel 6989d899ee09873333fdad1b6c182869bcfa027f. The raw MATLAB
frontend and System Generator execution are correspondence boundaries.
See certificates/sources/cmac/mask.xml (embedded initialization), cmult_init.m,
system_810.xml and the scalar accumulator systems 871/886.
-/
namespace Casper.Cmac

inductive MultiplierImplementation where
  | behavioral | standard | embedded
  deriving DecidableEq, Repr

def implementationFlags : MultiplierImplementation → Bool × Bool
  | .behavioral => (true, false)
  | .standard => (false, false)
  | .embedded => (false, true)

def parseImplementation (s : String) : Option MultiplierImplementation :=
  if s = "behavioral HDL" then some .behavioral
  else if s = "standard core" then some .standard
  else if s = "embedded multiplier core" then some .embedded else none

/-- Resolved integer mask arguments; hidden fields are retained to show they
are ignored, rather than being mistaken for propagated child settings. -/
structure RawConfig where
  accLen : Int
  aWidth : Int
  aPoint : Int
  bWidth : Int
  bPoint : Int
  mulLatency : Int
  addLatency : Int
  implementation : String
  quantization : String := "Truncate"
  overflow : String := "Wrap"
  inLatency : Int := 0
  convLatency : Int := 0
  deriving DecidableEq, Repr

structure Config where
  accLen : Nat
  aWidth : Nat
  aPoint : Int
  bWidth : Nat
  bPoint : Int
  mulLatency : Nat
  addLatency : Nat
  implementation : MultiplierImplementation
  deriving DecidableEq, Repr

/-- Bit length of N-1, equal to ceil(log2 N) for positive integer N.
The zero and one cases remain explicit, including the source's zero-bit counter. -/
def bitGrowth (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

def accumulatorWidth (c : Config) : Nat := c.aWidth + c.bWidth + 1 + bitGrowth c.accLen
def productPoint (c : Config) : Int := c.aPoint + c.bPoint
def chainPoint (c : Config) : Int := (c.aWidth : Int) + (c.bWidth : Int) - 2
def productLatency (c : Config) : Nat := c.mulLatency + c.addLatency
def outputPoint (c : Config) : Int := max (productPoint c) (chainPoint c)
def localShift (c : Config) : Nat := (outputPoint c - productPoint c).toNat
def chainShift (c : Config) : Nat := (outputPoint c - chainPoint c).toNat
def outputWidth (c : Config) : Nat :=
  accumulatorWidth c + (productPoint c - chainPoint c).natAbs

/-- Resolved-model admissibility, distinct from the child initializer's
ordered errors. N=1 is admitted by the mathematical counter model; the requested
zero-bit vendor Counter and Constant remain an explicit external boundary. -/
def Legal (c : Config) : Prop :=
  0 < c.accLen ∧ 0 < c.aWidth ∧ 0 < c.bWidth ∧
  (0 ≤ c.aPoint ∧ c.aPoint ≤ (c.aWidth : Int)) ∧ (0 ≤ c.bPoint ∧ c.bPoint ≤ (c.bWidth : Int)) ∧
  0 < productLatency c

instance instDecidableLegal (c : Config) : Decidable (Legal c) := by unfold Legal; infer_instance

inductive Resolution where
  | nonpositiveLength
  | emptyMultiplier
  | aPointError
  | bPointError
  | productPointError
  | negativeWidthBoundary
  | negativeLatencyBoundary
  | negativeSyncDelayBoundary
  | unknownImplementationBoundary
  | resolved (config : Config)
  deriving DecidableEq, Repr

/-- This classifier preserves the fixed-point cmult initializer's zero / widths / A / B /
AB guard order. Parent log-domain and vendor validity are named boundaries, not
invented MATLAB error messages. Callback/set_param evaluation is not executed. -/
def resolve (r : RawConfig) : Resolution :=
  if r.accLen ≤ 0 then .nonpositiveLength
  else if r.aWidth = 0 ∨ r.bWidth = 0 then .emptyMultiplier
  else if r.aWidth < 0 ∨ r.bWidth < 0 then .negativeWidthBoundary
  else if r.aPoint < 0 ∨ r.aWidth < r.aPoint then .aPointError
  else if r.bPoint < 0 ∨ r.bWidth < r.bPoint then .bPointError
  else if r.aWidth + r.bWidth + 1 + (bitGrowth r.accLen.toNat : Int) < r.aPoint + r.bPoint
    then .productPointError
  else if r.mulLatency < 0 ∨ r.addLatency < 0 then .negativeLatencyBoundary
  else if r.mulLatency + r.addLatency = 0 then .negativeSyncDelayBoundary
  else match parseImplementation r.implementation with
    | none => .unknownImplementationBoundary
    | some implementation => .resolved
      ⟨r.accLen.toNat, r.aWidth.toNat, r.aPoint, r.bWidth.toNat,
        r.bPoint, r.mulLatency.toNat, r.addLatency.toNat, implementation⟩

def maskDefault : RawConfig :=
  ⟨128, 4, 3, 4, 3, 1, 1, "embedded multiplier core", "Truncate", "Wrap", 0, 0⟩
def defaultConfig : Config := ⟨128, 4, 3, 4, 3, 1, 1, .embedded⟩

theorem mask_default_resolves : resolve maskDefault = .resolved defaultConfig := by decide

theorem configurations_exhaustive (r : RawConfig) :
    resolve r = .nonpositiveLength ∨ resolve r = .emptyMultiplier ∨
    resolve r = .aPointError ∨ resolve r = .bPointError ∨
    resolve r = .productPointError ∨ resolve r = .negativeWidthBoundary ∨
    resolve r = .negativeLatencyBoundary ∨ resolve r = .negativeSyncDelayBoundary ∨
    resolve r = .unknownImplementationBoundary ∨ ∃ c, resolve r = .resolved c := by
  cases resolve r <;> simp

theorem zero_child_precedes_point_errors (r : RawConfig) (hn : 0 < r.accLen)
    (hz : r.aWidth = 0 ∨ r.bWidth = 0) : resolve r = .emptyMultiplier := by
  simp [resolve, show ¬r.accLen ≤ 0 by omega, hz]

theorem a_error_precedes_b (r : RawConfig) (hn : 0 < r.accLen)
    (ha : 0 < r.aWidth) (hb : 0 < r.bWidth) (h : r.aPoint < 0 ∨ r.aWidth < r.aPoint) :
    resolve r = .aPointError := by
  unfold resolve
  simp [show ¬r.accLen ≤ 0 by omega, show r.aWidth ≠ 0 by omega,
    show r.bWidth ≠ 0 by omega, show ¬r.aWidth < 0 by omega, show ¬r.bWidth < 0 by omega, h]

theorem hidden_fields_ignored (r : RawConfig) (q o : String) (i v : Int) :
    resolve {r with quantization := q, overflow := o, inLatency := i, convLatency := v} =
      resolve r := by rfl

theorem implementations_exhaustive (i : MultiplierImplementation) :
    i = .behavioral ∨ i = .standard ∨ i = .embedded := by cases i <;> simp

def implementationName : MultiplierImplementation → String
  | .behavioral => "behavioral HDL"
  | .standard => "standard core"
  | .embedded => "embedded multiplier core"

def rawOfConfig (c : Config) : RawConfig :=
  ⟨c.accLen, c.aWidth, c.aPoint, c.bWidth, c.bPoint, c.mulLatency,
    c.addLatency, implementationName c.implementation, "Truncate", "Wrap", 0, 0⟩

theorem parse_implementation_name (i : MultiplierImplementation) :
    parseImplementation (implementationName i) = some i := by cases i <;> decide

theorem legal_config_resolves (c : Config) (h : Legal c) :
    resolve (rawOfConfig c) = .resolved c := by
  obtain ⟨hn, ha, hb, hpa, hpb, hl⟩ := h
  have hn' : ¬(c.accLen : Int) ≤ 0 := by omega
  have hz : ¬((c.aWidth : Int) = 0 ∨ (c.bWidth : Int) = 0) := by omega
  have hpa' : ¬(c.aPoint < 0 ∨ (c.aWidth : Int) < c.aPoint) := by omega
  have hpb' : ¬(c.bPoint < 0 ∨ (c.bWidth : Int) < c.bPoint) := by omega
  have hnegw : ¬((c.aWidth : Int) < 0 ∨ (c.bWidth : Int) < 0) := by omega
  have hnegl : ¬((c.mulLatency : Int) < 0 ∨ (c.addLatency : Int) < 0) := by omega
  have hw : ¬(c.aWidth : Int) + (c.bWidth : Int) + 1 +
      (bitGrowth c.accLen : Int) < c.aPoint + c.bPoint := by omega
  have hl' : ¬(c.mulLatency : Int) + (c.addLatency : Int) = 0 := by
    simp only [productLatency] at hl
    omega
  simp only [resolve, rawOfConfig, Int.toNat_natCast, hn', hz, hpa', hpb', hw,
    hnegw, hnegl, hl', ite_false, parse_implementation_name]

theorem resolved_config_legal (r : RawConfig) (c : Config)
    (h : resolve r = .resolved c) : Legal c := by
  unfold resolve at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp only [Legal, productLatency]
  omega

/-- Productive configurations exist for every positive count, both zero/positive
multiplier latency branches, every positive input width, and all resource modes. -/
def witnessConfig (n a b m d : Nat) (i : MultiplierImplementation) : Config :=
  ⟨n, a + 1, a, b + 1, b, m, d, i⟩

theorem legal_witness (n a b m d : Nat) (i : MultiplierImplementation)
    (hn : 0 < n) (hl : 0 < m + d) : Legal (witnessConfig n a b m d i) := by
  simp only [Legal, witnessConfig, productLatency]
  omega

theorem negative_points_rejected (r : RawConfig) (c : Config)
    (h : r.aPoint < 0 ∨ r.bPoint < 0) : resolve r ≠ .resolved c := by
  unfold resolve
  intro he
  repeat split at he <;> try contradiction
  all_goals omega

/-- The active tap and nonempty X-engine paths check this before cache lookup.
The standalone mask has no such check. -/
def latencyGuard (add mult : Int) : Bool :=
  !(decide (add < 0 ∨ mult < 0 ∨ add + mult < 1))

def callerResolve (r : RawConfig) : Except String Resolution :=
  if latencyGuard r.addLatency r.mulLatency then .ok (resolve r)
  else .error "casper:cmacLatency"

theorem latency_guard_contract (a m : Int) :
    latencyGuard a m = true ↔ 0 ≤ a ∧ 0 ≤ m ∧ 0 ≤ a + m - 1 := by
  simp only [latencyGuard, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem caller_latency_error (r : RawConfig) :
    callerResolve r = .error "casper:cmacLatency" ↔
      r.addLatency < 0 ∨ r.mulLatency < 0 ∨ r.addLatency + r.mulLatency < 1 := by
  simp [callerResolve, latencyGuard]
  omega

theorem zero_sum_rejected (r : RawConfig) (h : r.addLatency + r.mulLatency = 0) :
    callerResolve r = .error "casper:cmacLatency" :=
  (caller_latency_error r).2 (Or.inr (Or.inr (by omega)))

theorem caller_legal (c : Config) (h : Legal c) :
    callerResolve (rawOfConfig c) = .ok (.resolved c) := by
  have hl : 0 < productLatency c := h.2.2.2.2.2
  unfold productLatency at hl
  rw [callerResolve, ite_eq_left ((latency_guard_contract _ _).2 (by simp only [rawOfConfig]; omega)),
    legal_config_resolves c h]

theorem raw_defaults_exact :
    maskDefault = ⟨128, 4, 3, 4, 3, 1, 1, "embedded multiplier core", "Truncate", "Wrap", 0, 0⟩ ∧
    defaultConfig = ⟨128, 4, 3, 4, 3, 1, 1, .embedded⟩ := by decide

theorem model_boundary_singleton_counter : bitGrowth 1 = 0 := by decide
theorem non_power_two_count_width : bitGrowth 3 = 2 ∧ bitGrowth 5 = 3 := by decide

/-- Symbolic generated parameters are staged to avoid exponentially large
equation declarations. Every field corresponds to a saved/forced child setting. -/
structure Plan where
  countPeriod : Nat
  countLimit : Nat
  countWidth : Nat
  signedWidth : Nat
  productBinPt : Int
  externalBinPt : Int
  commonBinPt : Int
  resultWidth : Nat
  multDelay : Nat
  addDelay : Nat
  syncDelay : Nat
  compareDelay : Nat
  accumulatorDelay : Nat
  muxDelay : Nat
  conjugated : Bool
  async : Bool
  childInDelay : Nat
  childConvertDelay : Nat
  behavioral : Bool
  embedded : Bool
  deriving DecidableEq, Repr

def generate (c : Config) : Plan :=
  ⟨c.accLen, c.accLen - 1, bitGrowth c.accLen, accumulatorWidth c,
    productPoint c, chainPoint c, outputPoint c, outputWidth c,
    c.mulLatency, c.addLatency, productLatency c - 1, 1, 1, 2,
    true, false, 0, 0, (implementationFlags c.implementation).1,
    (implementationFlags c.implementation).2⟩

theorem generated_parameters (c : Config) :
    (generate c).countLimit = c.accLen - 1 ∧
    (generate c).signedWidth = c.aWidth + c.bWidth + 1 + bitGrowth c.accLen ∧
    (generate c).productBinPt = c.aPoint + c.bPoint ∧
    (generate c).externalBinPt = (c.aWidth : Int) + (c.bWidth : Int) - 2 ∧
    (generate c).syncDelay = productLatency c - 1 ∧
    (generate c).compareDelay = 1 ∧ (generate c).accumulatorDelay = 1 ∧
    (generate c).muxDelay = 2 ∧ (generate c).conjugated = true ∧
    (generate c).async = false ∧ (generate c).childInDelay = 0 ∧
    (generate c).childConvertDelay = 0 := by
  simp [generate, accumulatorWidth, productPoint, chainPoint]

/-- The executable constructor consumes these generated values. The explicit
period keeps the totalized zero-count case distinct from the one-count case;
the saved count-limit expression alone cannot encode that distinction. -/
theorem generated_runtime_parameters (c : Config) :
    (generate c).countPeriod = c.accLen ∧
    (generate c).signedWidth = accumulatorWidth c ∧
    (generate c).multDelay = c.mulLatency ∧
    (generate c).addDelay = c.addLatency ∧
    (generate c).syncDelay = productLatency c - 1 := by
  simp [generate]

theorem generated_count_limit (c : Config) :
    (generate c).countLimit = (generate c).countPeriod - 1 := by rfl

/-- For each positive source count, the generated limit implements exactly N
states. The excluded N=0 is separately classified by the raw frontend. -/
theorem generated_count_period (c : Config) (hn : 0 < c.accLen) :
    (generate c).countLimit + 1 = (generate c).countPeriod := by
  simp only [generate]
  omega

theorem generated_format_parameters (c : Config) :
    (generate c).countWidth = bitGrowth c.accLen ∧
    (generate c).commonBinPt = outputPoint c ∧
    (generate c).resultWidth = outputWidth c ∧
    ((generate c).behavioral, (generate c).embedded) = implementationFlags c.implementation := by
  simp [generate]

def complexMul (a b : Int × Int) : Int × Int :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def conjugate (a : Int × Int) : Int × Int := (a.1, -a.2)
def visibility (a b : Int × Int) : Int × Int := complexMul a (conjugate b)

def fourProducts (a b : Int × Int) : (Int × Int) × (Int × Int) :=
  ((a.1 * b.1, a.2 * b.2), (a.2 * b.1, a.1 * b.2))
def addSubtract (p : (Int × Int) × (Int × Int)) : Int × Int :=
  (p.1.1 + p.1.2, p.2.1 - p.2.2)
def multiplyNetwork (a b : Int × Int) : Int × Int := addSubtract (fourProducts a b)

/-- The helper now documents the same B conjugation as the ordered subtract. -/
theorem multiply_refines_visibility (a b : Int × Int) :
    multiplyNetwork a b = visibility a b := by
  simp [multiplyNetwork, fourProducts, addSubtract, visibility, complexMul,
    conjugate, Int.mul_neg, Int.sub_eq_add_neg, Int.add_comm]

theorem conjugation_sign_witness (a b : Int × Int) :
    multiplyNetwork a b = complexMul a (conjugate b) ∧
    multiplyNetwork a b = (a.1 * b.1 + a.2 * b.2, a.2 * b.1 - a.1 * b.2) :=
  ⟨multiply_refines_visibility a b, rfl⟩

def decodeComplex {w : Nat} (x : BitVec w × BitVec w) : Int × Int :=
  (x.1.toInt, x.2.toInt)

def productWords (c : Config) (a : BitVec c.aWidth × BitVec c.aWidth)
    (b : BitVec c.bWidth × BitVec c.bWidth) :
    BitVec (accumulatorWidth c) × BitVec (accumulatorWidth c) :=
  let p := multiplyNetwork (decodeComplex a) (decodeComplex b)
  (BitVec.ofInt _ p.1, BitVec.ofInt _ p.2)

theorem product_word_contract (c : Config) (a : BitVec c.aWidth × BitVec c.aWidth)
    (b : BitVec c.bWidth × BitVec c.bWidth) :
    productWords c a b =
      (BitVec.ofInt _ (visibility (decodeComplex a) (decodeComplex b)).1,
       BitVec.ofInt _ (visibility (decodeComplex a) (decodeComplex b)).2) := by
  simp [productWords, multiply_refines_visibility]

/-- Left extension into the common signed fixed-point format. No bit is
discarded by binary-point alignment. Finite-word encoding is explicit. -/
def alignCode (w shift : Nat) (x : Int) : BitVec w :=
  BitVec.ofInt w (x * (2 : Int) ^ shift)

def alignLocal (c : Config) (x : BitVec (accumulatorWidth c)) : BitVec (outputWidth c) :=
  alignCode (outputWidth c) (localShift c) x.toInt
def alignChain (c : Config) (x : BitVec (accumulatorWidth c)) : BitVec (outputWidth c) :=
  alignCode (outputWidth c) (chainShift c) x.toInt

def pack {w : Nat} (re im : BitVec w) : BitVec (w + w) := re ++ im
def packedLocal (c : Config) (x : BitVec (accumulatorWidth c) × BitVec (accumulatorWidth c)) :
    BitVec (outputWidth c + outputWidth c) := pack (alignLocal c x.1) (alignLocal c x.2)
def packedChain (c : Config) (x : BitVec (accumulatorWidth c) × BitVec (accumulatorWidth c)) :
    BitVec (outputWidth c + outputWidth c) := pack (alignChain c x.1) (alignChain c x.2)

theorem binary_point_alignment (c : Config) :
    productPoint c + (localShift c : Int) = outputPoint c ∧
    chainPoint c + (chainShift c : Int) = outputPoint c := by
  have hp : productPoint c ≤ outputPoint c := by unfold outputPoint; omega
  have hq : chainPoint c ≤ outputPoint c := by unfold outputPoint; omega
  simp only [localShift, chainShift, Int.toNat_of_nonneg (show 0 ≤ outputPoint c - productPoint c by omega),
    Int.toNat_of_nonneg (show 0 ≤ outputPoint c - chainPoint c by omega)]
  omega

theorem equal_points_no_extension (c : Config) (h : productPoint c = chainPoint c) :
    outputWidth c = accumulatorWidth c ∧ localShift c = 0 ∧ chainShift c = 0 := by
  simp [outputWidth, localShift, chainShift, outputPoint, h]

theorem local_scaling_exact (c : Config) (x : BitVec (accumulatorWidth c)) :
    alignLocal c x = BitVec.ofInt (outputWidth c) (x.toInt * (2 : Int) ^ localShift c) := by rfl

theorem chain_scaling_exact (c : Config) (x : BitVec (accumulatorWidth c)) :
    alignChain c x = BitVec.ofInt (outputWidth c) (x.toInt * (2 : Int) ^ chainShift c) := by rfl

/-- A legal nondefault format distinguishes the chain and local scale. -/
def unequalPoints : Config := ⟨3, 4, 1, 4, 2, 0, 1, .standard⟩

theorem unequal_binary_points_witness :
    Legal unequalPoints ∧ accumulatorWidth unequalPoints = 11 ∧
    outputWidth unequalPoints = 14 ∧ productPoint unequalPoints = 3 ∧
    chainPoint unequalPoints = 6 ∧ localShift unequalPoints = 3 ∧
    chainShift unequalPoints = 0 ∧
    alignLocal unequalPoints (BitVec.ofInt 11 1) = BitVec.ofInt 14 8 ∧
    alignChain unequalPoints (BitVec.ofInt 11 1) = BitVec.ofInt 14 1 := by
  simp [Legal, unequalPoints, accumulatorWidth, bitGrowth, outputWidth, productPoint,
    chainPoint, productLatency, localShift, chainShift, outputPoint, alignLocal,
    alignChain, alignCode]
  decide

theorem default_format :
    Legal defaultConfig ∧ bitGrowth 128 = 7 ∧ accumulatorWidth defaultConfig = 16 ∧
    productLatency defaultConfig = 2 ∧ productPoint defaultConfig = 6 ∧
    chainPoint defaultConfig = 6 ∧ outputWidth defaultConfig = 16 := by decide

/-- Product/event delay is a clock pipeline, not a valid-enabled pipeline.
Initial contents are arguments, since the saved library does not specify them. -/
def pipeline {α : Type} (latency : Nat) (initial input : Nat → α) (t : Nat) : α :=
  if t < latency then initial t else input (t - latency)

/-- An M-clock multiplier stage followed by a D-clock add stage has the exact
M+D-clock stream semantics. Arbitrary startup values are reindexed explicitly:
the outer D slots use `initial`, and the inner M slots use its following slots.
Both zero-delay stages are included, with no assumptions on the input stream. -/
theorem pipeline_compose {α : Type} (m d t : Nat) (initial input : Nat → α) :
    pipeline d initial (pipeline m (fun k => initial (k + d)) input) t =
      pipeline (m + d) initial input t := by
  by_cases hd : t < d
  · have htotal : t < m + d := by omega
    simp [pipeline, hd, htotal]
  · by_cases hm : t - d < m
    · have htotal : t < m + d := by omega
      have hindex : t - d + d = t := by omega
      simp [pipeline, hd, hm, htotal, hindex]
    · have htotal : ¬t < m + d := by omega
      have hindex : t - d - m = t - (m + d) := by omega
      simp [pipeline, hd, hm, htotal, hindex]

theorem pipeline_delivery {α : Type} (latency t : Nat) (initial input : Nat → α) :
    pipeline latency initial input (t + latency) = input t := by
  have h : ¬t + latency < latency := by omega
  simp [pipeline, h]

theorem pipeline_fill {α : Type} (latency t : Nat) (initial input : Nat → α)
    (h : t < latency) : pipeline latency initial input t = initial t := by simp [pipeline, h]

theorem pipeline_prefix {α : Type} (latency t : Nat) (initial a b : Nat → α)
    (h : ∀ k, k ≤ t → a k = b k) : pipeline latency initial a t = pipeline latency initial b t := by
  simp only [pipeline]
  split
  · rfl
  · exact h _ (Nat.sub_le _ _)

theorem input_identity_injective (latency a b : Nat) :
    a + latency = b + latency ↔ a = b := by omega

theorem input_identity_order (latency a b : Nat) :
    a + latency < b + latency ↔ a < b := by omega


/-- Four source-wired real products are computed before the M-clock multiplier
registers. Each full-precision primitive is interpreted as exact integer
arithmetic; unresolved register contents are explicit independent inputs. -/
def fourProductStage (c : Config)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth) :
    Nat → (Int × Int) × (Int × Int) :=
  pipeline c.mulLatency initialFour
    (fun t => fourProducts (decodeComplex (a t)) (decodeComplex (b t)))

/-- The source's real addition and imaginary subtraction occur after the four
multiplier pipelines and before the independent D-clock adder registers. -/
def addSubtractStage (c : Config)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int)
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth) : Nat → Int × Int :=
  pipeline c.addLatency initialAdd
    (fun t => addSubtract (fourProductStage c initialFour a b t))

/-- Zero-latency signed W-bit Wrap conversion, followed by the product
decoder. The product binary point is unchanged by this conversion. -/
def decodeConvertedProduct (c : Config) (p : Int × Int) : Int × Int :=
  decodeComplex (BitVec.ofInt (accumulatorWidth c) p.1,
    BitVec.ofInt (accumulatorWidth c) p.2)

/-- Executable child composition: four multiplier registers, two add/subtract
registers and the forced zero-latency product conversion and decoding. -/
def stagedProducts (c : Config)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int)
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth) (t : Nat) : Int × Int :=
  decodeConvertedProduct c (addSubtractStage c initialFour initialAdd a b t)

/-- Every post-fill result comes from exactly the input at the translated
clock. This includes M=0 and D=0 and quantifies over all initial registers. -/
theorem stagedProducts_delivery (c : Config)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int)
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth) (t : Nat) :
    stagedProducts c initialFour initialAdd a b
        (t + c.mulLatency + c.addLatency) =
      decodeComplex (productWords c (a t) (b t)) := by
  simp only [stagedProducts, addSubtractStage, pipeline_delivery,
    fourProductStage, decodeConvertedProduct, productWords, multiplyNetwork]

/-- Startup depends only on the two groups of initial registers, never on
future input samples. This is an explicit fill mapping rather than an assumed
output behavior or a call to the child execution being specified. -/
def stagedProductFill (c : Config)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int) (t : Nat) : Int × Int :=
  decodeConvertedProduct c
    (if t < c.addLatency then initialAdd t
     else addSubtract (initialFour (t - c.addLatency)))

theorem stagedProducts_fill (c : Config)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int)
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth) (t : Nat)
    (h : t < productLatency c) :
    stagedProducts c initialFour initialAdd a b t =
      stagedProductFill c initialFour initialAdd t := by
  by_cases hd : t < c.addLatency
  · simp [stagedProducts, addSubtractStage, stagedProductFill, pipeline, hd]
  · have hm : t - c.addLatency < c.mulLatency := by
      unfold productLatency at h
      omega
    simp [stagedProducts, addSubtractStage, fourProductStage, stagedProductFill,
      pipeline, hd, hm]

/-- Full all-clock child refinement, with the independent explicit startup
mapping. Conversion is after the add/subtract stage on the left, and part of
each delayed product on the right; their equivalence is proved here. -/
theorem stagedProducts_refines_pipeline (c : Config)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int)
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth) (t : Nat) :
    stagedProducts c initialFour initialAdd a b t =
      pipeline (productLatency c) (stagedProductFill c initialFour initialAdd)
        (fun k => decodeComplex (productWords c (a k) (b k))) t := by
  by_cases h : t < productLatency c
  · simp only [pipeline, h, ite_true]
    exact stagedProducts_fill c initialFour initialAdd a b t h
  · have ht : t - productLatency c + c.mulLatency + c.addLatency = t := by
      unfold productLatency at h ⊢
      omega
    have hd := stagedProducts_delivery c initialFour initialAdd a b (t - productLatency c)
    rw [ht] at hd
    simpa only [pipeline, h, ite_false] using hd

/-- A caller may provide any total fill stream with the same finite startup
prefix. Its unused suffix imposes no restriction and cannot affect execution. -/
theorem stagedProducts_refines_fill (c : Config)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int)
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth)
    (fill : Nat → Int × Int)
    (initialization : ∀ t, t < productLatency c →
      stagedProductFill c initialFour initialAdd t = fill t) (t : Nat) :
    stagedProducts c initialFour initialAdd a b t =
      pipeline (productLatency c) fill
        (fun k => decodeComplex (productWords c (a k) (b k))) t := by
  rw [stagedProducts_refines_pipeline]
  by_cases h : t < productLatency c
  · simp only [pipeline, h, ite_true]
    exact initialization t h
  · simp only [pipeline, h, ite_false]

/-- The equivalent total-delay abstraction can also take its startup slots
directly from the child execution. Only the finite fill prefix is observed. -/
theorem stagedProducts_self_fill (c : Config)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int)
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth) (t : Nat) :
    stagedProducts c initialFour initialAdd a b t =
      pipeline (productLatency c) (stagedProducts c initialFour initialAdd a b)
        (fun k => decodeComplex (productWords c (a k) (b k))) t := by
  apply stagedProducts_refines_fill
  intro k hk
  exact (stagedProducts_fill c initialFour initialAdd a b k hk).symm

/-- The total functions describing initial registers are only notation for
finite storage: exactly the first M four-product slots and first D add-stage
slots can influence execution. Their unused suffixes are unobservable. -/
theorem stagedProducts_initial_prefix (c : Config)
    (initialFour initialFour' : Nat → (Int × Int) × (Int × Int))
    (initialAdd initialAdd' : Nat → Int × Int)
    (a : Nat → BitVec c.aWidth × BitVec c.aWidth)
    (b : Nat → BitVec c.bWidth × BitVec c.bWidth)
    (multiplierRegisters : ∀ k, k < c.mulLatency → initialFour k = initialFour' k)
    (adderRegisters : ∀ k, k < c.addLatency → initialAdd k = initialAdd' k)
    (t : Nat) :
    stagedProducts c initialFour initialAdd a b t =
      stagedProducts c initialFour' initialAdd' a b t := by
  by_cases h : t < productLatency c
  · rw [stagedProducts_fill c initialFour initialAdd a b t h,
      stagedProducts_fill c initialFour' initialAdd' a b t h]
    by_cases hd : t < c.addLatency
    · simp only [stagedProductFill, hd, ite_true, adderRegisters t hd]
    · have hm : t - c.addLatency < c.mulLatency := by
        unfold productLatency at h
        omega
      simp only [stagedProductFill, hd, ite_false,
        multiplierRegisters (t - c.addLatency) hm]
  · rw [stagedProducts_refines_pipeline, stagedProducts_refines_pipeline]
    simp only [pipeline, h, ite_false]

theorem resolve_exact (r : RawConfig) :
    resolve r = (
      if r.accLen ≤ 0 then .nonpositiveLength
      else if r.aWidth = 0 ∨ r.bWidth = 0 then .emptyMultiplier
      else if r.aWidth < 0 ∨ r.bWidth < 0 then .negativeWidthBoundary
      else if r.aPoint < 0 ∨ r.aWidth < r.aPoint then .aPointError
      else if r.bPoint < 0 ∨ r.bWidth < r.bPoint then .bPointError
      else if r.aWidth + r.bWidth + 1 + (bitGrowth r.accLen.toNat : Int) < r.aPoint + r.bPoint
        then .productPointError
      else if r.mulLatency < 0 ∨ r.addLatency < 0 then .negativeLatencyBoundary
      else if r.mulLatency + r.addLatency = 0 then .negativeSyncDelayBoundary
      else match parseImplementation r.implementation with
        | none => .unknownImplementationBoundary
        | some implementation => .resolved
          ⟨r.accLen.toNat, r.aWidth.toNat, r.aPoint, r.bWidth.toNat,
            r.bPoint, r.mulLatency.toNat, r.addLatency.toNat, implementation⟩) := rfl

theorem generate_exact (c : Config) :
    generate c = (
      ⟨c.accLen, c.accLen - 1, bitGrowth c.accLen, accumulatorWidth c,
        productPoint c, chainPoint c, outputPoint c, outputWidth c,
        c.mulLatency, c.addLatency, productLatency c - 1, 1, 1, 2,
        true, false, 0, 0, (implementationFlags c.implementation).1,
        (implementationFlags c.implementation).2⟩) := rfl

theorem latencyGuard_exact (add mult : Int) :
    latencyGuard add mult = (
      !(decide (add < 0 ∨ mult < 0 ∨ add + mult < 1))) := rfl

theorem Legal_exact (c : Config) :
    Legal c = (
      0 < c.accLen ∧ 0 < c.aWidth ∧ 0 < c.bWidth ∧
      (0 ≤ c.aPoint ∧ c.aPoint ≤ (c.aWidth : Int)) ∧ (0 ≤ c.bPoint ∧ c.bPoint ≤ (c.bWidth : Int)) ∧
      0 < productLatency c) := rfl

end Casper.Cmac

namespace Casper.Cmac.Mask

/-! Values at the evaluated MATLAB interface. Elements are in column-major order.
Dimensions are MATLAB size vectors (including both dimensions of scalars).
A finite component denotes its exact represented value, after storage rounding. -/
inductive NumericClass where
  | double | single | logical
  | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq, BEq

inductive Component where
  | finite (q : Rat)
  | posInf | negInf | nan
  deriving DecidableEq, BEq

structure Scalar where
  re : Component
  im : Option Component := none
  deriving DecidableEq, BEq

inductive Value where
  | number (kind : NumericClass) (dims : List Nat) (data : List Scalar)
  | text (s : String)
  | chars (dims : List Nat) (units : List UInt16)
  | cell (dims : List Nat) (items : List Value)

def encodeChar (c : Char) : List UInt16 :=
  let n := c.toNat
  if n < 65536 then [UInt16.ofNat n] else
    [UInt16.ofNat (55296 + (n - 65536) / 1024), UInt16.ofNat (56320 + (n - 65536) % 1024)]

def utf16 (s : String) : List UInt16 := s.toList.flatMap encodeChar

def row (n : Nat) : List Nat := if n = 0 then [0, 0] else [1, n]

def shape : Value → List Nat
  | .number _ d _ | .chars d _ | .cell d _ => d
  | .text s => row (utf16 s).length

def empty (v : Value) : Bool := (shape v).contains 0

inductive Kind where
  | numeric (k : NumericClass)
  | charArray | cell
  deriving DecidableEq, BEq

def kind : Value → Kind
  | .number k _ _ => .numeric k
  | .cell .. => .cell
  | _ => .charArray

def scalar (x : Component) (k : NumericClass := .double) (i : Option Component := none) : Value :=
  .number k [1, 1] [⟨x, i⟩]

def num (x : Int) (k : NumericClass := .double) : Value := scalar (.finite x) k

def cells (xs : List Value) : Value := .cell (row xs.length) xs

/-- Prefix encoding keeps every recursive shape and cell boundary. The strict
version also keeps the class at every depth, as required by same_values. -/
inductive Token where
  | array (tag : Option Kind) (dims : List Nat) (count : Nat)
  | elem (real imaginary : Component)
  deriving DecidableEq, BEq

mutual
def tokens (strict : Bool) (v : Value) : List Token :=
  let tag := if strict || kind v == .cell then some (kind v) else none
  let header := Token.array tag (shape v)
  match v with
  | .cell _ xs => header xs.length :: tokenList strict xs
  | .number _ _ xs => header xs.length :: xs.map fun x => .elem x.re (x.im.getD (.finite 0))
  | .text s =>
    let u := utf16 s
    header u.length :: u.map fun c => .elem (.finite c.toNat) (.finite 0)
  | .chars _ u => header u.length :: u.map fun c => .elem (.finite c.toNat) (.finite 0)

def tokenList (strict : Bool) : List Value → List Token
  | [] => []
  | x :: xs => tokens strict x ++ tokenList strict xs
end

def hasNaN : Token → Bool
  | .elem x y => x == .nan || y == .nan
  | _ => false

def isequaln (x y : Value) : Bool := tokens false x == tokens false y
def isequal (x y : Value) : Bool := isequaln x y && !(tokens false x).any hasNaN
def sameValues (x y : Value) : Bool := decide (tokens true x = tokens true y)

def charMatch (s : String) : Value → Bool
  | .text t => utf16 s == utf16 t
  | .chars d cs => d == row (utf16 s).length && cs == utf16 s
  | _ => false

/-- strcmp with a literal and a scalar result. A nested cell is not text. -/
def strcmp (s : String) : Value → Bool
  | .cell [1, 1] [v] => charMatch s v
  | v => charMatch s v

def checkedOn (v : Value) : Bool :=
  strcmp "on" v || strcmp "1" v || isequal v (num 1) || isequal v (num 1 .logical)

def isZero (v : Value) : Bool :=
  match v with
  | .number .. => isequal v (num 0)
  | _ => false

def serialize (args : List (String × Value)) : List Value :=
  args.flatMap fun p => [Value.text p.1, p.2]

def withDefaults (defaults args : List Value) : List Value :=
  .text "defaults" :: cells defaults :: args

def findName (name : String) : List Value → Option Value
  | k :: v :: rest => if charMatch name k then some v else findName name rest
  | _ => none

mutual
def depth : Value → Nat
  | .cell _ xs => listDepth xs + 1
  | _ => 0
def listDepth : List Value → Nat
  | [] => 0
  | x :: xs => max (depth x) (listDepth xs)
end

/-- The first defaults value is itself a serialized argument list. No second,
independently editable defaults tree is supplied to the lookup. -/
def lookup (name : String) : Nat → List Value → Value
  | 0, _ => scalar .nan
  | fuel + 1, args =>
    match findName name args with
    | some v => v
    | none =>
      match findName "defaults" args with
      | some (.cell _ more) => lookup name fuel more
      | _ => scalar .nan

def getVar (name : String) (args : List Value) : Value := lookup name (depth (cells args)) args

theorem utf16_equivalence (s : String) :
    sameValues (.text s) (.chars (row (utf16 s).length) (utf16 s)) = true := by
  simp [sameValues, tokens, kind, shape]

theorem equality_examples :
    isequal (.text "😀") (.number .uint16 [1,2] [⟨.finite 55357, none⟩, ⟨.finite 56832, none⟩]) = true ∧
    isequaln (scalar .posInf) (scalar .negInf) = false ∧
    isequal (scalar (.finite 1) .single (some (.finite 0))) (num 1 .int16) = true ∧
    isequal (scalar (.finite 1) .double (some .nan)) (scalar (.finite 1) .double (some .nan)) = false ∧
    isequaln (scalar (.finite 1) .double (some .nan)) (scalar (.finite 2) .double (some .nan)) = false ∧
    isequaln (scalar (.finite 1) .double (some .nan)) (scalar (.finite 1) .single (some .nan)) = true ∧
    sameValues (cells [cells [num 1]]) (cells [cells [num 1 .uint64]]) = false ∧
    sameValues (cells [scalar .nan]) (cells [scalar .nan]) = true ∧
    sameValues (.cell [0,2] []) (.cell [2,0] []) = false ∧
    sameValues (.chars [0,0] []) (.chars [3,0,2] []) = false ∧
    empty (.number .int32 [3,0,2] []) = true ∧
    strcmp "on" (cells [.chars [1,2] [111,110]]) = true ∧
    strcmp "on" (.chars [2,1] [111,110]) = false := by decide +kernel

theorem recursive_defaults :
    getVar "x" (withDefaults (withDefaults [.chars [1,1] [120], num 7] []) []) = num 7 ∧
    getVar "x" (withDefaults [.text "x", num 9] [.text "k", .text "x", .text "x", num 1,
      .text "x", num 2]) = num 1 ∧
    getVar "x" [.text "defaults", cells [], .text "defaults", cells [.text "x", num 2]] =
      scalar .nan := by
  exact ⟨rfl, rfl, rfl⟩

/-- Binary64 rounding for integer classes converted by double. Nonintegral
stored singles and doubles cannot become integers through widening. -/
def doubleInteger (z : Int) : Int :=
  let n := z.natAbs
  let step := 2 ^ (Nat.log2 n - 52)
  let q := n / step
  let rem := 2 * (n % step)
  let rounded := if rem > step || (rem == step && q % 2 == 1) then q + 1 else q
  if z < 0 then -(rounded * step : Nat) else (rounded * step : Nat)

def asInteger : Value → Option Int
  | .number _ [1,1] [⟨.finite q, none⟩] =>
    if q.den = 1 then some (doubleInteger q.num) else none
  | _ => none

def maskInteger (v : Value) (lower : Int) (upper : Option Int := none) : Option Int :=
  match asInteger v with
  | some z => if lower ≤ z && upper.all (z ≤ ·) then some z else none
  | none => none

theorem integer_examples :
    maskInteger (num 1 .logical) 1 = some 1 ∧
    maskInteger (scalar (.finite 0) .double (some (.finite 0))) 0 = none ∧
    maskInteger (scalar .negInf) 0 = none ∧ maskInteger (scalar .nan) 0 = none ∧
    maskInteger (scalar (.finite (1/2))) 0 = none ∧
    maskInteger (.number .double [1,2] [⟨.finite 1, none⟩, ⟨.finite 1, none⟩]) 0 = none ∧
    maskInteger (num 9 .uint32) 0 (some 8) = none ∧
    maskInteger (num 9007199254740993 .uint64) 1 = some 9007199254740992 := by decide +kernel

def cmultDefaults : List Value := serialize
  [("n_bits_a", num 18), ("bin_pt_a", num 17), ("n_bits_b", num 18), ("bin_pt_b", num 17),
   ("n_bits_ab", num 37), ("bin_pt_ab", num 14), ("quantization", .text "Truncate"),
   ("overflow", .text "Wrap"), ("floating_point", .text "0"), ("float_type", .text "single"),
   ("exp_width", num 8), ("frac_width", num 24), ("mult_latency", num 3),
   ("add_latency", num 1), ("conv_latency", num 1), ("in_latency", num 0),
   ("pipeline_cmult_en", .text "off"), ("pipeline_latency", num 2),
   ("conjugated", .text "off"), ("async", .text "off"), ("pipelined_enable", .text "on"),
   ("multiplier_implementation", .text "behavioral HDL"), ("reg_retiming", .text "on"),
   ("draw_version", num 4)]

def replicateDefaults : List Value := serialize
  [("replication", num 8), ("csp_latency", num 4), ("misc", .text "on"),
   ("implementation", .text "core")]

def createDefaults : List Value := serialize [("inputNum", num 2)]

def expandDefaults : List Value := serialize
  [("mode", .text "divisions of equal size"), ("outputNum", num 2), ("outputWidth", num 8),
   ("outputBinaryPt", num 7), ("outputArithmeticType", num 1), ("outputToWorkspace", .text "off"),
   ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "off"),
   ("block_version", num 1), ("draw_version", num 3)]

/-- set_param order in the parent, distinct from the child callback order. -/
def parentWrites (c : Config) : List (String × Value) :=
  [("LinkStatus", .text "inactive"), ("cmult*/LinkStatus", .text "inactive"),
   ("multiplier_implementation", .text (implementationName c.implementation)),
   ("mult_latency", num c.mulLatency), ("conjugated", .text "on"), ("add_latency", num c.addLatency),
   ("n_bits_ab", num (accumulatorWidth c)), ("n_bits_a", num c.aWidth), ("n_bits_b", num c.bWidth),
   ("bin_pt_a", num c.aPoint), ("bin_pt_b", num c.bPoint), ("bin_pt_ab", num (productPoint c)),
   ("conv_latency", num 0), ("in_latency", num 0)]

def childOrder : List String :=
  ["n_bits_a", "bin_pt_a", "n_bits_b", "bin_pt_b", "n_bits_ab", "bin_pt_ab", "quantization",
   "overflow", "in_latency", "mult_latency", "add_latency", "conv_latency", "conjugated",
   "multiplier_implementation", "async", "pipelined_enable"]

def childArgs (c : Config) : List Value :=
  let fields := serialize (parentWrites c ++ [("quantization", .text "Truncate"),
    ("overflow", .text "Wrap"), ("async", .text "off"), ("pipelined_enable", .text "on")])
  serialize (childOrder.map fun name => (name, getVar name fields))

inductive Check where
  | invalid (field : String)
  | template
  | ready
  deriving DecidableEq

def activeLatency (field : String → Value) (floating : Bool) : Check :=
  let common := strcmp "on" (field "async") && !strcmp "on" (field "pipelined_enable")
  let piped := checkedOn (field "pipeline_cmult_en") &&
    strcmp "embedded multiplier core" (field "multiplier_implementation")
  if (maskInteger (field "mult_latency") 0).isNone then .invalid "mult_latency"
  else if (maskInteger (field "add_latency") 0).isNone then .invalid "add_latency"
  else if !common && (maskInteger (field "in_latency") 0).isNone then .invalid "in_latency"
  else if piped && (maskInteger (field "pipeline_latency") 0).isNone then .invalid "pipeline_latency"
  else if !floating && (maskInteger (field "conv_latency") 0).isNone then .invalid "conv_latency"
  else .ready

def checkCmult (args : List Value) : Check :=
  let field := fun name => getVar name (withDefaults cmultDefaults args)
  if checkedOn (field "floating_point") then
    let custom := isequal (field "float_type") (num 2) || strcmp "custom" (field "float_type")
    if custom && (maskInteger (field "exp_width") 1).isNone then .invalid "exp_width"
    else if custom && (maskInteger (field "frac_width") 1).isNone then .invalid "frac_width"
    else activeLatency field true
  else if isZero (field "n_bits_a") || isZero (field "n_bits_b") then .template
  else
    let a := maskInteger (field "n_bits_a") 1
    let b := maskInteger (field "n_bits_b") 1
    let ab := maskInteger (field "n_bits_ab") 1
    if a.isNone then .invalid "n_bits_a"
    else if b.isNone then .invalid "n_bits_b"
    else if ab.isNone then .invalid "n_bits_ab"
    else if (maskInteger (field "bin_pt_a") 0 a).isNone then .invalid "bin_pt_a"
    else if (maskInteger (field "bin_pt_b") 0 b).isNone then .invalid "bin_pt_b"
    else if (maskInteger (field "bin_pt_ab") 0 ab).isNone then .invalid "bin_pt_ab"
    else activeLatency field false

def replicaArgs : List Value := serialize
  [("replication", num 2), ("csp_latency", num 0), ("implementation", .text "core"),
   ("misc", .text "off")]

def createArgs : List Value := serialize [("inputNum", num 2)]

def four (v : Int) : Value := .number .double [1,4] (List.replicate 4 ⟨.finite v, none⟩)

def expandArgs (w : Nat) (p : Int) : List Value := serialize
  [("mode", .text "divisions of equal size"), ("outputNum", num 4), ("outputWidth", four w),
   ("outputBinaryPt", four p), ("outputArithmeticType", four 1), ("show_format", .text "off"),
   ("outputToWorkspace", .text "off"), ("variablePrefix", .text "out"),
   ("outputToModelAsWell", .text "on")]

def numericInteger (v : Value) (lo : Int) : Option Int :=
  if kind v == .numeric .logical then none else maskInteger v lo

def checkReplica (args : List Value) : Check :=
  let n := getVar "replication" (withDefaults replicateDefaults args)
  if empty n || asInteger n == some 0 then .template
  else if (maskInteger n 0).isSome then .ready else .invalid "replication"

def checkCreate (args : List Value) : Check :=
  if (numericInteger (getVar "inputNum" (withDefaults createDefaults args)) 0).isSome
  then .ready else .invalid "inputNum"

def firstNumber : Value → Value
  | .number k _ (x :: _) => .number k [1,1] [x]
  | _ => scalar .nan

/-- The reachable equal-division, signed, no-workspace expansion. Only the
first lane of each format vector is read. -/
def checkExpand (args : List Value) : Check :=
  let field := fun name => getVar name (withDefaults expandDefaults args)
  let lane := fun name => firstNumber (field name)
  let n := numericInteger (field "outputNum") 1
  let w := numericInteger (lane "outputWidth") 1
  if !strcmp "divisions of equal size" (field "mode") then .invalid "mode"
  else if n.isNone then .invalid "outputNum"
  else if w.isNone then .invalid "outputWidth"
  else if w.getD 0 > 9007199254740992 then .invalid "total_bits"
  else if (numericInteger (lane "outputBinaryPt") 0).isNone ||
      (asInteger (lane "outputBinaryPt")).getD 0 > w.getD 0 then .invalid "outputBinaryPt"
  else if numericInteger (lane "outputArithmeticType") 0 != some 1 then .invalid "outputArithmeticType"
  else if n.getD 0 * w.getD 0 > 9007199254740992 then .invalid "total_bits"
  else .ready

theorem validation_examples :
    checkCmult [.text "n_bits_a", cells [num 4], .text "n_bits_b", num 0 .logical] = .template ∧
    checkCmult [.text "n_bits_b", scalar .posInf, .text "bin_pt_a", num (-1)] = .invalid "n_bits_b" ∧
    checkCmult [.text "bin_pt_b", num (-1)] = .invalid "bin_pt_b" ∧
    checkCmult [.text "mult_latency", cells [num 1]] = .invalid "mult_latency" ∧
    checkReplica [.text "replication", num 1 .logical] = .ready ∧
    checkCreate [.text "inputNum", num 1 .logical] = .invalid "inputNum" ∧
    checkExpand (expandArgs 2251799813685249 0) = .invalid "total_bits" := by decide +kernel

/-! Independent cache observations for a callback. The hash function and
eval_param results are inputs. Neither is an oracle for snapshot equality. -/
abbrev Fields := List (Value × Value)

def pairs : List Value → Fields
  | k :: v :: xs => (k,v) :: pairs xs
  | _ => []

def parameters (args : List Value) : Fields :=
  (pairs args).foldl (fun fields p =>
    p :: fields.filter (fun other => !sameValues p.1 other.1)) []

structure Saved where
  version : Option Value
  state : Option Int
  snapshot : Option Value
  fields : Option Fields

def invalidated (old : Saved) : Saved := {old with state := none}

def writeState (library : Bool) (hash : Value → Int) (key : Value) (args : List Value) : Saved :=
  if library then ⟨none, none, none, some (parameters args)⟩
  else ⟨some (num 3), some (hash key), some key, some (parameters args)⟩

def sameState (old : Saved) (hash : Value → Int) (args : List Value) : Bool :=
  old.version.any (fun v => isequal v (num 3)) &&
    old.state == some (hash (cells args)) &&
    old.snapshot.any (fun s => sameValues s (cells args))

def fieldMatch (classes : Bool) (fs : Fields) (p : Value × Value) : Bool :=
  (fs.find? fun f => sameValues f.1 p.1).any fun f =>
    (!classes || kind f.2 == kind p.2) && isequaln f.2 p.2

def sameStateExact (old : Saved) (hash : Value → Int) (args : List Value) : Bool :=
  sameState old hash args && old.fields.any fun fs =>
    fs.length * 2 == args.length && (pairs args).all (fieldMatch true fs)

inductive Evaluation where
  | literal | blank | evaluatesEmpty | evaluatesNonempty | throws
  deriving DecidableEq

def emptyError (observe : Value → Evaluation) : List Value → Option Value
  | k :: v :: xs =>
    if empty v && decide (observe k = .evaluatesNonempty ∨ observe k = .throws)
    then some k else emptyError observe xs
  | _ => none

/-- Separate-key callers skip writing only after loose struct equality, the
typed state check on the expanded key and top-level parameter class checks.
Ordinary calls (including cmult) always write on success. -/
inductive SaveResult where
  | odd | unchanged | invalidEmpty (name : Value) | written (data : Saved)

def saveState (library persistent : Bool) (old : Saved) (hash : Value → Int)
    (observe : Value → Evaluation) (args : List Value) : SaveResult :=
  let save := fun key values =>
    if values.length % 2 != 0 then SaveResult.odd
    else .written (writeState library hash key values)
  match args with
  | .cell d xs :: rest =>
    let key := Value.cell d xs
    let fs := parameters rest
    if rest.length % 2 != 0 then .odd
    else if persistent && !library && old.version.any (fun v => isequaln v (num 3)) &&
        old.state == some (hash key) && old.snapshot.any (isequaln key) &&
        old.fields.any (fun prior => prior.length == fs.length && fs.all (fieldMatch false prior)) then
      match emptyError observe xs with
      | some k => .invalidEmpty k
      | none =>
        if sameState old hash xs && old.fields.any (fun prior => fs.all (fieldMatch true prior))
        then .unchanged else save key rest
    else save key rest
  | _ => save (cells args) args

theorem invalidation_misses (old : Saved) (hash : Value → Int) (args : List Value) :
    sameState (invalidated old) hash args = false := by
  simp [sameState, invalidated]

theorem library_misses (hash : Value → Int) (args : List Value) :
    sameState (writeState true hash (cells args) args) hash args = false := by rfl

theorem collision_misses (old : Saved) (hash : Value → Int) (args : List Value)
    (h : old.snapshot.any (fun s => sameValues s (cells args)) = false) :
    sameState old hash args = false := by simp [sameState, h]

theorem saved_key_hits (hash : Value → Int) (args : List Value) :
    sameState (writeState false hash (cells args) args) hash args = true := by
  have hv : isequal (num 3) (num 3) = true := by decide +kernel
  simp [sameState, writeState, hv, sameValues]

inductive Callback where
  | cmult | replica | create | expand
  deriving DecidableEq, BEq

def defaults : Callback → List Value
  | .cmult => cmultDefaults
  | .replica => replicateDefaults
  | .create => createDefaults
  | .expand => expandDefaults

def validate : Callback → List Value → Check
  | .cmult => checkCmult
  | .replica => checkReplica
  | .create => checkCreate
  | .expand => checkExpand

structure Context where
  old : Saved
  hash : Value → Int
  observe : Value → Evaluation
  library : Bool
  failsAfterDelete : Bool

inductive Outcome where
  | rejected (field : String)
  | badEmpty (name : Value)
  | hit (retained : Saved)
  | failed (expired : Saved)
  | rebuilt (cleared : Bool) (saved : Saved)

def redraw (ctx : Context) (key : List Value) (clear : Bool) : Outcome :=
  if ctx.failsAfterDelete then .failed (invalidated ctx.old)
  else .rebuilt clear (writeState ctx.library ctx.hash (cells key) key)

def initializeChild (which : Callback) (ctx : Context) (args : List Value) : Outcome :=
  let key := withDefaults (defaults which) args
  match validate which args with
  | .invalid name => .rejected name
  | check =>
    match emptyError ctx.observe key with
    | some name => .badEmpty name
    | none =>
      let hit := if which == .expand then sameStateExact ctx.old ctx.hash key
        else sameState ctx.old ctx.hash key
      if hit then .hit ctx.old else redraw ctx key (decide (check = .template))

theorem validation_precedes_cache (which : Callback) (ctx : Context) (args : List Value)
    (name : String) (h : validate which args = .invalid name) :
    initializeChild which ctx args = .rejected name := by simp [initializeChild, h]

theorem failed_redraw_expires (ctx : Context) (key : List Value) (clear : Bool)
    (h : ctx.failsAfterDelete = true) :
    redraw ctx key clear = .failed (invalidated ctx.old) ∧
    sameState (invalidated ctx.old) ctx.hash key = false := by
  exact ⟨by simp [redraw, h], invalidation_misses ..⟩

/-- Parent/name filtering precedes ascending unique. Handles represent
distinct numeric identities in their original order relation. -/
structure Candidate where
  parent : String
  name : String
  handle : Nat

def uniqueIds : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then uniqueIds xs else x :: uniqueIds xs

theorem unique_ids_mem (xs : List Nat) (id : Nat) : id ∈ uniqueIds xs ↔ id ∈ xs := by
  induction xs with
  | nil => simp [uniqueIds]
  | cons a xs ih =>
    rw [uniqueIds]
    split
    · simp only [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h) <;> assumption
    · simp [ih]

theorem unique_ids_nodup (xs : List Nat) : (uniqueIds xs).Nodup := by
  induction xs with
  | nil => simp [uniqueIds]
  | cons a xs ih =>
    rw [uniqueIds]
    split
    · exact ih
    · simp [unique_ids_mem, *]

def handles (parent name : String) (found : List Candidate) : List Nat :=
  (uniqueIds ((found.filter fun b => b.parent == parent && b.name == name).map (·.handle))).mergeSort

inductive Reuse where
  | fresh | multiple | matching (id : Nat) | forced (id : Nat) | replace (id : Nat)
  deriving DecidableEq

def reuse (parent name : String) (found : List Candidate)
    (sourceMatches : Nat → Bool) (force : Bool) : Reuse :=
  match handles parent name found with
  | [] => .fresh
  | [id] => if sourceMatches id then .matching id else if force then .forced id else .replace id
  | _ => .multiple

theorem handles_sorted (parent name : String) (found : List Candidate) :
    (handles parent name found).Pairwise (fun x y => decide (x ≤ y) = true) :=
  List.pairwise_mergeSort (by intros; simp_all; omega) (by intros; simp; omega) _

theorem handles_membership (parent name : String) (found : List Candidate) (id : Nat) :
    id ∈ handles parent name found ↔
    ∃ b ∈ found, (b.parent = parent ∧ b.name = name) ∧ b.handle = id := by
  unfold handles
  rw [List.mergeSort_perm _ _ |>.mem_iff, unique_ids_mem]
  simp [and_assoc]

theorem handles_unique (parent name : String) (found : List Candidate) :
    (handles parent name found).Nodup := by
  unfold handles
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (unique_ids_nodup _)

def blank : Saved := ⟨none, none, none, none⟩

/-- A matching or forced reuse retains its own cache. A new or replaced
child starts without a usable snapshot. A duplicate is an error. -/
def invoke (which : Callback) (ctx : Context) (args : List Value) : Reuse → Outcome
  | .multiple => .rejected "casper:MultipleBlocksForName"
  | .fresh | .replace _ => initializeChild which {ctx with old := blank} args
  | .matching _ | .forced _ => initializeChild which ctx args

inductive Step where
  | detach | expire | deleteLines | clean | annotate | save | draw | keep | stop
  | munge (action : String)
  | enter (child : String)

def finish (which : Callback) (ctx : Context) (args : List Value) : List Step :=
  let action := getVar "munge" args
  let late := if which != .cmult || ctx.library then [] else
    if strcmp "dumbdown" action then [Step.munge "dumbdown"] else
    if strcmp "unmask" action then [Step.munge "unmask"] else []
  [.clean] ++ (if which == .expand || which == .cmult then [.annotate] else []) ++ late ++ [.save]

/-- Fold the nested callbacks in construction order. A hit skips that
subtree. Failure prevents every enclosing save and any later sibling. -/
structure Call where
  path : String
  which : Callback
  args : List Value
  children : List Call

def callbacks (c : Config) : Call :=
  let replica := fun side => Call.mk (side ++ "_replicate") .replica replicaArgs
    [⟨side ++ "_replicate/bussify", .create, createArgs, []⟩]
  ⟨"cmult*", .cmult, childArgs c, [replica "a", replica "b",
    ⟨"a_expand", .expand, expandArgs c.aWidth c.aPoint, []⟩,
    ⟨"b_expand", .expand, expandArgs c.bWidth c.bPoint, []⟩]⟩

abbrev Site := String → Context × Reuse

mutual
def visit (site : Site) : Call → Bool × List Step
| ⟨path, which, args, subs⟩ =>
  let (ctx, mode) := site path
  let start := [Step.enter path]
  let edit := start ++ (if ctx.library then [] else [.detach]) ++ [.expire, .deleteLines]
  match invoke which ctx args mode with
  | .hit _ => (true, start ++ [.keep])
  | .rejected _ | .badEmpty _ => (false, start ++ [.stop])
  | .failed _ => (false, edit ++ [.stop])
  | .rebuilt cleared _ =>
    let sub := if cleared then (true, []) else visitAll site subs
    (sub.1, edit ++ (if cleared then [] else [.draw]) ++ sub.2 ++
      (if sub.1 then finish which ctx args else []))

def visitAll (site : Site) : List Call → Bool × List Step
  | [] => (true, [])
  | c :: cs =>
    let r := visit site c
    if r.1 then
      let tail := visitAll site cs
      (tail.1, r.2 ++ tail.2)
    else r
end

def construct (site : Site) (r : RawConfig) : Except String (Bool × List Step) :=
  match callerResolve r with
  | .error e => .error e
  | .ok (.resolved c) => .ok (visit site (callbacks c))
  | .ok _ => .ok (false, [.stop])

theorem zero_never_draws (site : Site) (r : RawConfig)
    (h : r.addLatency + r.mulLatency = 0) :
    construct site r = .error "casper:cmacLatency" := by
  simp [construct, zero_sum_rejected r h]

theorem legal_callbacks (site : Site) (c : Config) (h : Legal c) :
    construct site (rawOfConfig c) = .ok (visit site (callbacks c)) := by
  simp [construct, caller_legal c h]

theorem cmultDefaults_exact :
    cmultDefaults = ( serialize
      [("n_bits_a", num 18), ("bin_pt_a", num 17), ("n_bits_b", num 18), ("bin_pt_b", num 17),
       ("n_bits_ab", num 37), ("bin_pt_ab", num 14), ("quantization", .text "Truncate"),
       ("overflow", .text "Wrap"), ("floating_point", .text "0"), ("float_type", .text "single"),
       ("exp_width", num 8), ("frac_width", num 24), ("mult_latency", num 3),
       ("add_latency", num 1), ("conv_latency", num 1), ("in_latency", num 0),
       ("pipeline_cmult_en", .text "off"), ("pipeline_latency", num 2),
       ("conjugated", .text "off"), ("async", .text "off"), ("pipelined_enable", .text "on"),
       ("multiplier_implementation", .text "behavioral HDL"), ("reg_retiming", .text "on"),
       ("draw_version", num 4)]) := rfl

theorem replicateDefaults_exact :
    replicateDefaults = ( serialize
      [("replication", num 8), ("csp_latency", num 4), ("misc", .text "on"),
       ("implementation", .text "core")]) := rfl

theorem createDefaults_exact :
    createDefaults = serialize [("inputNum", num 2)] := rfl

theorem expandDefaults_exact :
    expandDefaults = ( serialize
      [("mode", .text "divisions of equal size"), ("outputNum", num 2), ("outputWidth", num 8),
       ("outputBinaryPt", num 7), ("outputArithmeticType", num 1), ("outputToWorkspace", .text "off"),
       ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "off"),
       ("block_version", num 1), ("draw_version", num 3)]) := rfl

theorem childOrder_exact :
    childOrder = (
      ["n_bits_a", "bin_pt_a", "n_bits_b", "bin_pt_b", "n_bits_ab", "bin_pt_ab", "quantization",
       "overflow", "in_latency", "mult_latency", "add_latency", "conv_latency", "conjugated",
       "multiplier_implementation", "async", "pipelined_enable"]) := rfl

theorem parentWrites_exact (c : Config) :
    parentWrites c = (
      [("LinkStatus", .text "inactive"), ("cmult*/LinkStatus", .text "inactive"),
       ("multiplier_implementation", .text (implementationName c.implementation)),
       ("mult_latency", num c.mulLatency), ("conjugated", .text "on"), ("add_latency", num c.addLatency),
       ("n_bits_ab", num (accumulatorWidth c)), ("n_bits_a", num c.aWidth), ("n_bits_b", num c.bWidth),
       ("bin_pt_a", num c.aPoint), ("bin_pt_b", num c.bPoint), ("bin_pt_ab", num (productPoint c)),
       ("conv_latency", num 0), ("in_latency", num 0)]) := rfl

theorem childArgs_exact (c : Config) :
    childArgs c = (
      let fields := serialize (parentWrites c ++ [("quantization", .text "Truncate"),
        ("overflow", .text "Wrap"), ("async", .text "off"), ("pipelined_enable", .text "on")])
      serialize (childOrder.map fun name => (name, getVar name fields))) := rfl

theorem replicaArgs_exact :
    replicaArgs = ( serialize
      [("replication", num 2), ("csp_latency", num 0), ("implementation", .text "core"),
       ("misc", .text "off")]) := rfl

theorem createArgs_exact :
    createArgs = serialize [("inputNum", num 2)] := rfl

theorem expandArgs_exact (w : Nat) (p : Int) :
    expandArgs w p = ( serialize
      [("mode", .text "divisions of equal size"), ("outputNum", num 4), ("outputWidth", four w),
       ("outputBinaryPt", four p), ("outputArithmeticType", four 1), ("show_format", .text "off"),
       ("outputToWorkspace", .text "off"), ("variablePrefix", .text "out"),
       ("outputToModelAsWell", .text "on")]) := rfl

theorem callbacks_exact (c : Config) :
    callbacks c = (
      let replica := fun side => Call.mk (side ++ "_replicate") .replica replicaArgs
        [⟨side ++ "_replicate/bussify", .create, createArgs, []⟩]
      ⟨"cmult*", .cmult, childArgs c, [replica "a", replica "b",
        ⟨"a_expand", .expand, expandArgs c.aWidth c.aPoint, []⟩,
        ⟨"b_expand", .expand, expandArgs c.bWidth c.bPoint, []⟩]⟩) := rfl

theorem handles_exact (parent name : String) (found : List Candidate) :
    handles parent name found = (
      (uniqueIds ((found.filter fun b => b.parent == parent && b.name == name).map (·.handle))).mergeSort) := rfl

theorem initializeChild_exact (which : Callback) (ctx : Context) (args : List Value) :
    initializeChild which ctx args = (
      let key := withDefaults (defaults which) args
      match validate which args with
      | .invalid name => .rejected name
      | check =>
        match emptyError ctx.observe key with
        | some name => .badEmpty name
        | none =>
          let hit := if which == .expand then sameStateExact ctx.old ctx.hash key
            else sameState ctx.old ctx.hash key
          if hit then .hit ctx.old else redraw ctx key (decide (check = .template))) := rfl

theorem sameState_exact (old : Saved) (hash : Value → Int) (args : List Value) :
    sameState old hash args = (
      old.version.any (fun v => isequal v (num 3)) &&
        old.state == some (hash (cells args)) &&
        old.snapshot.any (fun s => sameValues s (cells args))) := rfl

theorem sameStateExact_exact (old : Saved) (hash : Value → Int) (args : List Value) :
    sameStateExact old hash args = (
      sameState old hash args && old.fields.any fun fs =>
        fs.length * 2 == args.length && (pairs args).all (fieldMatch true fs)) := rfl

theorem writeState_exact (library : Bool) (hash : Value → Int) (key : Value) (args : List Value) :
    writeState library hash key args = (
      if library then ⟨none, none, none, some (parameters args)⟩
      else ⟨some (num 3), some (hash key), some key, some (parameters args)⟩) := rfl

theorem getVar_exact (name : String) (args : List Value) :
    getVar name args = lookup name (depth (cells args)) args := rfl

theorem checkCmult_exact (args : List Value) :
    checkCmult args = (
      let field := fun name => getVar name (withDefaults cmultDefaults args)
      if checkedOn (field "floating_point") then
        let custom := isequal (field "float_type") (num 2) || strcmp "custom" (field "float_type")
        if custom && (maskInteger (field "exp_width") 1).isNone then .invalid "exp_width"
        else if custom && (maskInteger (field "frac_width") 1).isNone then .invalid "frac_width"
        else activeLatency field true
      else if isZero (field "n_bits_a") || isZero (field "n_bits_b") then .template
      else
        let a := maskInteger (field "n_bits_a") 1
        let b := maskInteger (field "n_bits_b") 1
        let ab := maskInteger (field "n_bits_ab") 1
        if a.isNone then .invalid "n_bits_a"
        else if b.isNone then .invalid "n_bits_b"
        else if ab.isNone then .invalid "n_bits_ab"
        else if (maskInteger (field "bin_pt_a") 0 a).isNone then .invalid "bin_pt_a"
        else if (maskInteger (field "bin_pt_b") 0 b).isNone then .invalid "bin_pt_b"
        else if (maskInteger (field "bin_pt_ab") 0 ab).isNone then .invalid "bin_pt_ab"
        else activeLatency field false) := rfl

theorem activeLatency_exact (field : String → Value) (floating : Bool) :
    activeLatency field floating = (
      let common := strcmp "on" (field "async") && !strcmp "on" (field "pipelined_enable")
      let piped := checkedOn (field "pipeline_cmult_en") &&
        strcmp "embedded multiplier core" (field "multiplier_implementation")
      if (maskInteger (field "mult_latency") 0).isNone then .invalid "mult_latency"
      else if (maskInteger (field "add_latency") 0).isNone then .invalid "add_latency"
      else if !common && (maskInteger (field "in_latency") 0).isNone then .invalid "in_latency"
      else if piped && (maskInteger (field "pipeline_latency") 0).isNone then .invalid "pipeline_latency"
      else if !floating && (maskInteger (field "conv_latency") 0).isNone then .invalid "conv_latency"
      else .ready) := rfl

theorem checkExpand_exact (args : List Value) :
    checkExpand args = (
      let field := fun name => getVar name (withDefaults expandDefaults args)
      let lane := fun name => firstNumber (field name)
      let n := numericInteger (field "outputNum") 1
      let w := numericInteger (lane "outputWidth") 1
      if !strcmp "divisions of equal size" (field "mode") then .invalid "mode"
      else if n.isNone then .invalid "outputNum"
      else if w.isNone then .invalid "outputWidth"
      else if w.getD 0 > 9007199254740992 then .invalid "total_bits"
      else if (numericInteger (lane "outputBinaryPt") 0).isNone ||
          (asInteger (lane "outputBinaryPt")).getD 0 > w.getD 0 then .invalid "outputBinaryPt"
      else if numericInteger (lane "outputArithmeticType") 0 != some 1 then .invalid "outputArithmeticType"
      else if n.getD 0 * w.getD 0 > 9007199254740992 then .invalid "total_bits"
      else .ready) := rfl

theorem checkCreate_exact (args : List Value) :
    checkCreate args = (
      if (numericInteger (getVar "inputNum" (withDefaults createDefaults args)) 0).isSome
      then .ready else .invalid "inputNum") := rfl

theorem checkReplica_exact (args : List Value) :
    checkReplica args = (
      let n := getVar "replication" (withDefaults replicateDefaults args)
      if empty n || asInteger n == some 0 then .template
      else if (maskInteger n 0).isSome then .ready else .invalid "replication") := rfl

theorem finish_exact (which : Callback) (ctx : Context) (args : List Value) :
    finish which ctx args = (
      let action := getVar "munge" args
      let late := if which != .cmult || ctx.library then [] else
        if strcmp "dumbdown" action then [Step.munge "dumbdown"] else
        if strcmp "unmask" action then [Step.munge "unmask"] else []
      [.clean] ++ (if which == .expand || which == .cmult then [.annotate] else []) ++ late ++ [.save]) := rfl

theorem redraw_exact (ctx : Context) (key : List Value) (clear : Bool) :
    redraw ctx key clear = (
      if ctx.failsAfterDelete then .failed (invalidated ctx.old)
      else .rebuilt clear (writeState ctx.library ctx.hash (cells key) key)) := rfl

theorem checkedOn_exact (v : Value) :
    checkedOn v = (
      strcmp "on" v || strcmp "1" v || isequal v (num 1) || isequal v (num 1 .logical)) := rfl

theorem four_exact (v : Int) :
    four v = .number .double [1,4] (List.replicate 4 ⟨.finite v, none⟩) := rfl

end Casper.Cmac.Mask
