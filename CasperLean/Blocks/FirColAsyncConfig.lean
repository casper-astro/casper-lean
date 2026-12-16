import CasperLean.Blocks.FirTapAsyncProperties

/-!
# Evaluated column callback, validation and child dispatch

Class and shape tags retain MATLAB snapshot distinctions. All represented
numeric values are resolved dyadics, with integer arrays supplied in their
original range at point zero. Attribute flags record the outcome of raw
MATLAB class, reality, finiteness, integrality and shape predicates.
-/

namespace CasperLean.FirColAsync

open CasperLean.FirTapAsync

structure ColumnTags where
  count : String := "double"
  coeff : String := "double"
  add : String := "double"
  mult : String := "double"
  width : String := "double"
  point : String := "double"
  busWidth : String := "double"
  busPoint : String := "double"
  columnVector : Bool := false
  deriving DecidableEq, Repr

structure ColumnParams where
  nInputs : Int
  coefficients : List Fixed
  addLatency : Int
  multLatency : Int
  coeffBitWidth : Int
  coeffBinPt : Int
  firstStageHdl : String
  adderImplementation : String
  asyncSetting : String
  busSetting : String
  doubleSetting : String
  inputWidth : Int
  inputBinPt : Int
  inputType : String
  tags : ColumnTags := {}
  evaluated : Bool := true
  countAttributes : Bool := true
  widthAttributes : Bool := true
  vectorAttributes : Bool := true
  pointAttributes : Bool := true
  emptyChecks : Bool := true
  deriving DecidableEq, Repr

/-- Generated mask values. The rational 0.1 is a raw expression boundary;
    its resolved dyadic value is passed explicitly even in this empty seed. -/
def maskDefaults (resolvedTenth : Fixed) : ColumnParams :=
  ⟨0, [resolvedTenth], 2, 3, 25, 24, "off", "Fabric", "off", "off", "off",
    16, 0, "Signed", {}, true, true, true, true, true, true⟩

def fallbackDefaults (resolvedTenth : Fixed) : ColumnParams :=
  { maskDefaults resolvedTenth with inputType := "Unsigned" }

structure SumPolicy where
  precision : Precision
  subtract : Bool
  deriving DecidableEq, Repr

structure SumPolicies where
  realLane : SumPolicy
  imagLane : SumPolicy
  deriving DecidableEq, Repr

def fullSumPolicies : SumPolicies := ⟨⟨.full, false⟩, ⟨.full, false⟩⟩

/-- Each inherited vendor arithmetic choice is resolved explicitly, including
    the AddSub operation, precision, rounding and overflow at each tree node.
    Slice offsets are explicit lower-bit positions, independent of the input
    payload. This records the unset vendor Slice mode rather than guessing it. -/
structure ColumnPolicies where
  tap : Policies
  sum : Nat × Nat → SumPolicies
  sliceOffsets : Nat → Nat → Nat → Nat

/-- Usual MSB-first equal-width layout; its selection is an external template
    resolution, not a fact established by the initializer's unset Slice mode. -/
def msbSliceOffset (count width lane : Nat) : Nat := (count - 1 - lane) * width

def exactColumnPolicies : ColumnPolicies :=
  ⟨exactPolicies, fun _ => fullSumPolicies, msbSliceOffset⟩

/-- Counting from the MSB puts lane i's real field immediately above its
    imaginary field. The positions are absolute, even across lane boundaries. -/
theorem msb_pair_offsets (n w i : Nat) (hi : i < n) :
    exactColumnPolicies.sliceOffsets (2 * n) w (2 * i) = (2 * (n - 1 - i) + 1) * w ∧
    exactColumnPolicies.sliceOffsets (2 * n) w (2 * i + 1) = 2 * (n - 1 - i) * w := by
  simp only [exactColumnPolicies, msbSliceOffset]
  constructor <;> congr 1 <;> omega

structure ColumnConfig where
  coefficients : List Fixed
  addLatency : Nat
  multLatency : Nat
  coeffFormat : WordFormat
  asyncOps : Bool
  busInput : Bool
  doubled : Bool
  inputFormat : WordFormat
  firstStageHdl : String
  adderImplementation : String
  policies : ColumnPolicies
  coeffClass : String := "double"
  requestedAdd : Option Int := none

def ColumnConfig.size (c : ColumnConfig) : Nat := c.coefficients.length

def makeColumnConfig (p : ColumnParams) (policies : ColumnPolicies) : ColumnConfig :=
  { coefficients := p.coefficients
    addLatency := p.addLatency.toNat
    multLatency := p.multLatency.toNat
    coeffFormat := ⟨p.coeffBitWidth.toNat, p.coeffBinPt, true⟩
    asyncOps := p.asyncSetting == "on"
    busInput := p.busSetting == "on"
    doubled := p.doubleSetting == "on"
    inputFormat := ⟨p.inputWidth.toNat, p.inputBinPt, p.inputType == "Signed"⟩
    firstStageHdl := p.firstStageHdl
    adderImplementation := p.adderImplementation
    policies := policies, coeffClass := p.tags.coeff, requestedAdd := some p.addLatency }

/-- The decimal literals in the library and the fallback resolve to the
    same binary64 dyadic. -/
def tenth : Fixed := ⟨3602879701896397, 55⟩

def librarySeed : ColumnParams := maskDefaults tenth

def columnFactor (kind : String) (x : Fixed) : TapFactor :=
  if kind = "int64" then .int64 (Int64.ofInt x.code)
  else if kind = "uint64" then .uint64 (UInt64.ofNat x.code.toNat)
  else .numeric x

def expressionFor (kind : String) (x : Fixed) : CoeffText :=
  match columnFactor kind x with
  | .int64 n => .shiftedSum "int64" (n.toInt / 4294967296) (n.toInt % 4294967296)
  | .uint64 n => .shiftedSum "uint64" ((n.toNat : Int) / 4294967296) ((n.toNat : Int) % 4294967296)
  | _ => .decimal x

theorem scalar_serialization (kind : String) (x : Fixed) :
    columnFactor kind x =
      (if kind = "int64" then .int64 (Int64.ofInt x.code)
       else if kind = "uint64" then .uint64 (UInt64.ofNat x.code.toNat)
       else .numeric x) ∧
    expressionFor kind x =
      (if kind = "int64" then .shiftedSum "int64" ((Int64.ofInt x.code).toInt / 4294967296)
         ((Int64.ofInt x.code).toInt % 4294967296)
       else if kind = "uint64" then .shiftedSum "uint64"
         (((UInt64.ofNat x.code.toNat).toNat : Int) / 4294967296)
         (((UInt64.ofNat x.code.toNat).toNat : Int) % 4294967296)
       else .decimal x) := by
  constructor
  · rfl
  · by_cases hi : kind = "int64"
    · simp [hi, expressionFor, columnFactor]
    · by_cases hu : kind = "uint64" <;> simp [hi, hu, expressionFor, columnFactor]

theorem integer_forwarding (i : Int64) (u : UInt64) :
    columnFactor "int64" ⟨i.toInt, 0⟩ = .int64 i ∧
    columnFactor "uint64" ⟨u.toNat, 0⟩ = .uint64 u := by
  simp [columnFactor]

inductive ColumnError where
  | evaluation | wrongMask | invalidCount | invalidWidth | coefficientCount
  | invalidWideWidth | invalidWidePoint | emptyParameter
  | nonPositiveBusWidth | busBinaryPointTooLarge | excessiveBusWidth
  | negativeMultiplierLatency | negativeAdderLatency | treeRange
  | directDoubleOnSingle | childFailure
  deriving DecidableEq, Repr

inductive ColumnResolved where
  | empty
  | active (config : ColumnConfig)

def invalidCount (p : ColumnParams) : Bool :=
  !p.countAttributes || p.nInputs < 0

def hasWide (p : ColumnParams) : Bool :=
  p.coefficients.any fun x => needsWords (columnFactor p.tags.coeff x)

/-- Validation shared by the active entry and the direct, uncached helper. -/
def activeError (p : ColumnParams) : Option ColumnError :=
  if !p.widthAttributes || p.coeffBitWidth ≤ 0 then some .invalidWidth
  else if !p.vectorAttributes || p.coefficients.isEmpty ||
      (p.coefficients.length : Int) != p.nInputs then some .coefficientCount
  else if hasWide p && p.coeffBitWidth > 4096 then some .invalidWideWidth
  else if hasWide p && !p.pointAttributes then some .invalidWidePoint
  else none

def beforeCache (maskType : String) (p : ColumnParams) : Option ColumnError :=
  if !p.evaluated then some .evaluation
  else if maskType ≠ "fir_col_async" then some .wrongMask
  else if invalidCount p then some .invalidCount
  else if p.nInputs = 0 then none
  else activeError p

/-- Bus expansion and fixed-point operator legality on a drawing attempt. -/
def resolveColumnBody (p : ColumnParams) (policies : ColumnPolicies) :
    Except ColumnError ColumnResolved :=
  if p.busSetting = "on" ∧ p.inputWidth ≤ 0 then .error .nonPositiveBusWidth
  else if p.busSetting = "on" ∧ p.inputWidth < p.inputBinPt then .error .busBinaryPointTooLarge
  else if p.busSetting = "on" ∧ 2 * p.nInputs * p.inputWidth > 9007199254740992 then
    .error .excessiveBusWidth
  else if p.multLatency < 0 then .error .negativeMultiplierLatency
  else if (p.doubleSetting = "on" ∨ 1 < p.nInputs) ∧ p.addLatency < 0 then
    .error .negativeAdderLatency
  else if 1 < p.nInputs ∧ (p.nInputs > 9007199254740992 ∨ p.addLatency > 9007199254740992)
    then .error .treeRange
  else .ok (.active (makeColumnConfig p policies))

def resolveDoubleColumn (p : ColumnParams) (policies : ColumnPolicies) :
    Except ColumnError ColumnResolved :=
  if invalidCount p then .error .invalidCount
  else if p.doubleSetting ≠ "on" then .error .directDoubleOnSingle
  else if let some e := activeError p then .error e
  else resolveColumnBody p policies

def onMiss (p : ColumnParams) (q : ColumnPolicies) : Except ColumnError ColumnResolved :=
  if p.nInputs = 0 then .ok .empty
  else if p.doubleSetting = "on" then resolveDoubleColumn p q
  else resolveColumnBody p q

def resolveColumn (maskType : String) (p : ColumnParams) (policies : ColumnPolicies) :
    Except ColumnError ColumnResolved :=
  if let some e := beforeCache maskType p then .error e
  else if !p.emptyChecks then .error .emptyParameter
  else onMiss p policies

theorem wide_selection (p : ColumnParams) :
    hasWide p = true ↔ ∃ x ∈ p.coefficients, needsWords (columnFactor p.tags.coeff x) = true := by
  simp [hasWide]

theorem active_validation (p : ColumnParams) :
    activeError p =
    if p.widthAttributes = false ∨ p.coeffBitWidth ≤ 0 then some .invalidWidth
    else if p.vectorAttributes = false ∨ p.coefficients = [] ∨
        (p.coefficients.length : Int) ≠ p.nInputs then some .coefficientCount
    else if hasWide p ∧ 4096 < p.coeffBitWidth then some .invalidWideWidth
    else if hasWide p ∧ p.pointAttributes = false then some .invalidWidePoint
    else none := by simp [activeError, or_assoc]

theorem direct_double_partition (p : ColumnParams) (q : ColumnPolicies) :
    resolveDoubleColumn p q =
      if p.countAttributes = false ∨ p.nInputs < 0 then .error .invalidCount
      else if p.doubleSetting ≠ "on" then .error .directDoubleOnSingle
      else match activeError p with
        | some e => .error e
        | none => resolveColumnBody p q := by
  cases h : activeError p <;> simp [resolveDoubleColumn, invalidCount, h]

theorem direct_double_zero_rejected (p : ColumnParams) (q : ColumnPolicies)
    (hd : p.doubleSetting = "on") (hn : p.nInputs = 0) (hc : p.countAttributes)
    (hw : p.widthAttributes) (hp : 0 < p.coeffBitWidth) :
    resolveDoubleColumn p q = .error .coefficientCount := by
  rw [direct_double_partition, active_validation]
  simp [hd, hn, hc, hw, Int.not_le.mpr hp, Classical.em (p.coefficients = [])]

theorem body_partition (p : ColumnParams) (q : ColumnPolicies) :
    resolveColumnBody p q =
      if p.busSetting = "on" ∧ p.inputWidth ≤ 0 then .error .nonPositiveBusWidth
      else if p.busSetting = "on" ∧ p.inputWidth < p.inputBinPt then .error .busBinaryPointTooLarge
      else if p.busSetting = "on" ∧ 2 * p.nInputs * p.inputWidth > 9007199254740992 then
        .error .excessiveBusWidth
      else if p.multLatency < 0 then .error .negativeMultiplierLatency
      else if (p.doubleSetting = "on" ∨ 1 < p.nInputs) ∧ p.addLatency < 0 then .error .negativeAdderLatency
      else if 1 < p.nInputs ∧ (p.nInputs > 9007199254740992 ∨ p.addLatency > 9007199254740992)
        then .error .treeRange
      else .ok (.active (makeColumnConfig p q)) := rfl

theorem before_cache_partition (m : String) (p : ColumnParams) :
    beforeCache m p =
      if p.evaluated = false then some .evaluation
      else if m ≠ "fir_col_async" then some .wrongMask
      else if p.countAttributes = false ∨ p.nInputs < 0 then some .invalidCount
      else if p.nInputs = 0 then none else activeError p := by
  simp [beforeCache, invalidCount]

theorem miss_dispatch (p : ColumnParams) (q : ColumnPolicies) :
    onMiss p q = if p.nInputs = 0 then .ok .empty
      else if p.doubleSetting = "on" then resolveDoubleColumn p q
      else resolveColumnBody p q := rfl

/-- Restated coverage witness. The public call checks the active vector
    before any hit and deletes lines even for an empty redraw. -/
theorem configuration_partition (m : String) (p : ColumnParams) (q : ColumnPolicies) :
    resolveColumn m p q =
      match beforeCache m p with
      | some e => .error e
      | none => if p.emptyChecks = false then .error .emptyParameter
                else if p.nInputs = 0 then .ok .empty else resolveColumnBody p q := by
  unfold resolveColumn
  cases h : beforeCache m p with
  | some e => rfl
  | none =>
    simp only [onMiss]
    by_cases hn : p.nInputs = 0
    · simp [hn]
    have hv : invalidCount p = false ∧ activeError p = none := by
      unfold beforeCache at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      simp_all
    by_cases hd : p.doubleSetting = "on" <;> simp [hd, hn, resolveDoubleColumn, hv.1, hv.2]

theorem zero_inputs_precede_all_body_checks (p : ColumnParams) (q : ColumnPolicies)
    (h : p.nInputs = 0) (he : p.evaluated) (hc : p.countAttributes) (hs : p.emptyChecks) :
    resolveColumn "fir_col_async" p q = .ok .empty := by
  simp [resolveColumn, beforeCache, invalidCount, onMiss, h, he, hc, hs]

theorem mask_mismatch_precedes_empty (m : String) (p : ColumnParams)
    (q : ColumnPolicies) (h : m ≠ "fir_col_async") (he : p.evaluated) :
    resolveColumn m p q = .error .wrongMask := by simp [resolveColumn, beforeCache, h, he]

theorem negative_input_count_rejected (p : ColumnParams) (q : ColumnPolicies)
    (h : p.nInputs < 0) (he : p.evaluated) :
    resolveColumn "fir_col_async" p q = .error .invalidCount := by
  simp [resolveColumn, beforeCache, invalidCount, h, he]

theorem resolved_active_count (m : String) (p : ColumnParams) (q : ColumnPolicies)
    (c : ColumnConfig) (h : resolveColumn m p q = .ok (.active c)) :
    0 < c.size ∧ (c.size : Int) = p.nInputs ∧ 0 < c.coeffFormat.width ∧ c.coeffFormat.signed := by
  rw [configuration_partition] at h
  split at h <;> try contradiction
  next hv =>
    split at h <;> try contradiction
    split at h <;> try cases h
    next hn =>
      rw [before_cache_partition] at hv
      repeat first | split at hv | contradiction
      rw [active_validation] at hv
      split at hv <;> try contradiction
      split at hv <;> try contradiction
      unfold resolveColumnBody at h
      repeat first | split at h | cases h
      all_goals simp_all only [ColumnConfig.size, makeColumnConfig, and_true]
      all_goals omega

def laneFactor (c : ColumnConfig) (i : Nat) : TapFactor :=
  columnFactor c.coeffClass (c.coefficients[i]?.getD (zeroAt c.coeffFormat.point))

def setting (b : Bool) : String := if b then "on" else "off"

/-- Small integers, logical and single become double after mat2str. The
    two 64-bit classes are reconstructed in the original class. -/
def tapRequest (c : ColumnConfig) (i : Nat) : Params :=
  { factor := laneFactor c i
    tags := { factor := if c.coeffClass = "int64" ∨ c.coeffClass = "uint64" then c.coeffClass else "double" }
    addLatency := if c.doubled then c.addLatency else c.requestedAdd.getD c.addLatency, multLatency := c.multLatency
    coeffBitWidth := c.coeffFormat.width, coeffBinPt := c.coeffFormat.point
    asyncSetting := setting c.asyncOps, dblSetting := setting c.doubled }

def columnTapConfig (c : ColumnConfig) (lane : Nat) : Config :=
  makeConfig (tapRequest c lane) c.policies.tap c.doubled

def columnTreeEnable (c : ColumnConfig) (dv : Nat → Bool) (t : Nat) : Bool :=
  !c.asyncOps || dv t

def columnTapEnable (c : ColumnConfig) (dv : Nat → Bool) (t : Nat) : Bool :=
  !c.asyncOps || dv t

def reverseLane (n i : Nat) : Nat := n - 1 - i

def laneNames (n : Nat) (realName imagName : String) : List String :=
  (List.range n).flatMap fun i =>
    [realName ++ toString (i + 1), imagName ++ toString (i + 1)]

def columnInputPorts (c : ColumnConfig) : List String :=
  (if c.busInput then
    if c.doubled then ["dbus_in", "dbus_back_in"] else ["dbus_in"]
   else laneNames c.size "real" "imag" ++
     (if c.doubled then laneNames c.size "real_back" "imag_back" else [])) ++
  (if c.asyncOps then ["dv"] else [])

def columnOutputPorts (c : ColumnConfig) : List String :=
  (if c.busInput then
    if c.doubled then ["dbus_out", "dbus_back_out"] else ["dbus_out"]
   else laneNames c.size "real_out" "imag_out" ++
     (if c.doubled then laneNames c.size "real_back_out" "imag_back_out" else [])) ++
  ["real_sum", "imag_sum"]

def effectiveFirstStageHdl (c : ColumnConfig) : String :=
  if c.adderImplementation = "on" then "on" else c.firstStageHdl

def laterBehavioral (c : ColumnConfig) : Bool := c.adderImplementation == "Behavioral"

def treeHardware (c : ColumnConfig) : String :=
  if c.adderImplementation = "Behavioral" then "Fabric" else c.adderImplementation

theorem defaults_differ_only_input_type (x : Fixed) :
    (maskDefaults x).inputType = "Signed" ∧
    (fallbackDefaults x).inputType = "Unsigned" ∧
    (maskDefaults x).nInputs = 0 ∧ (fallbackDefaults x).nInputs = 0 := by
  simp [maskDefaults, fallbackDefaults]

theorem all_tree_common_enable (c : ColumnConfig) (dv : Nat → Bool) :
    columnTreeEnable c dv = columnTapEnable c dv ∧
    columnTreeEnable c dv = (if c.asyncOps then dv else fun _ => true) := by
  refine ⟨rfl, ?_⟩
  funext t
  cases h : c.asyncOps <;> simp [columnTreeEnable, h]

theorem doubled_tree_common_enable (c : ColumnConfig) (dv : Nat → Bool)
    (_h : c.doubled = true) : columnTreeEnable c dv = columnTapEnable c dv :=
  (all_tree_common_enable c dv).1

theorem tap_enable_matches_child (c : ColumnConfig) (dv : Nat → Bool) (i : Nat) :
    enable (columnTapConfig c i) dv = columnTapEnable c dv := by
  funext t
  cases h : c.asyncOps <;> simp [enable, columnTapConfig, tapRequest, makeConfig, setting, columnTapEnable, h]

theorem reverse_lane_in_range (n i : Nat) (h : i < n) : reverseLane n i < n := by
  simp only [reverseLane]
  omega

theorem reverse_lane_involution (n i : Nat) (h : i < n) :
    reverseLane n (reverseLane n i) = i := by simp only [reverseLane]; omega

theorem reverse_lane_injective (n i j : Nat) (hi : i < n) (hj : j < n)
    (h : reverseLane n i = reverseLane n j) : i = j := by
  simp only [reverseLane] at h
  omega

theorem configured_column_coefficient_range (c : ColumnConfig) (i : Nat) :
    (columnTapConfig c i).coeffFormat.Contains (columnTapConfig c i).coefficient.code ∧
    (columnTapConfig c i).coefficient.point = c.coeffFormat.point :=
  configured_coefficient_range (tapRequest c i) c.policies.tap c.doubled


inductive Arg where
  | num (kind : String) (x : Int)
  | vector (kind : String) (column : Bool) (xs : List Fixed)
  | text (s : String)
  deriving DecidableEq, Repr

abbrev Args := List (String × Arg)

def callbackArgs (p : ColumnParams) : Args :=
  [("n_inputs", .num p.tags.count p.nInputs),
   ("coeff", .vector p.tags.coeff p.tags.columnVector p.coefficients),
   ("add_latency", .num p.tags.add p.addLatency), ("mult_latency", .num p.tags.mult p.multLatency),
   ("coeff_bit_width", .num p.tags.width p.coeffBitWidth), ("coeff_bin_pt", .num p.tags.point p.coeffBinPt),
   ("first_stage_hdl", .text p.firstStageHdl), ("adder_imp", .text p.adderImplementation),
   ("async", .text p.asyncSetting), ("bus_input", .text p.busSetting),
   ("input_width", .num p.tags.busWidth p.inputWidth), ("input_bp", .num p.tags.busPoint p.inputBinPt),
   ("input_type", .text p.inputType), ("dbl", .text p.doubleSetting)]

def defaultArgs : Args :=
  let a := callbackArgs (fallbackDefaults tenth)
  a.take 10 ++ a.drop 13 ++ (a.drop 10).take 3

def columnLookup (direct : Bool) (args : Args) (key : String) : Option Arg :=
  (args.lookup key).orElse fun _ => if direct then none else defaultArgs.lookup key

/-- Ordered cells, including the nested defaults pair and final expression. -/
inductive Cell where
  | defaults (values : Args)
  | value (v : Arg)
  | expression (e : Option (Bool × List CoeffText))
  deriving DecidableEq, Repr

abbrev ColumnKey := List (String × Cell)
abbrev ColumnHash := ColumnKey → Nat

/-- A cache leaf uses the unique odd mantissa and binary point, with one
    representation for zero. This does not change the arithmetic formats. -/
def cacheDyadic (x : Fixed) : Fixed :=
  match Dyadic.ofIntWithPrec x.code x.point with
  | .zero => ⟨0, 0⟩
  | .ofOdd n k _ => ⟨n, k⟩

theorem cache_dyadic_value (x : Fixed) :
    ((cacheDyadic x).code : Rat) * 2 ^ (-(cacheDyadic x).point) =
      (x.code : Rat) * 2 ^ (-x.point) := by
  rw [← Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, ← Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  unfold cacheDyadic
  cases Dyadic.ofIntWithPrec x.code x.point with
  | zero => rfl
  | ofOdd n k h => exact congrArg Dyadic.toRat (Dyadic.ofOdd_eq_ofIntWithPrec (hn := h)).symm

theorem cache_dyadic_iff (x y : Fixed) :
    cacheDyadic x = cacheDyadic y ↔
      (x.code : Rat) * 2 ^ (-x.point) = (y.code : Rat) * 2 ^ (-y.point) := by
  constructor
  · intro h
    rw [← cache_dyadic_value x, ← cache_dyadic_value y, h]
  · rw [← Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, ← Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
        Dyadic.toRat_inj]
    intro h
    unfold cacheDyadic
    rw [h]

theorem cache_vector_iff (xs ys : List Fixed) :
    xs.map cacheDyadic = ys.map cacheDyadic ↔
      xs.map (fun x => (x.code : Rat) * 2 ^ (-x.point)) =
        ys.map (fun y => (y.code : Rat) * 2 ^ (-y.point)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih => cases ys <;> simp [cache_dyadic_iff, ih]

/-- Only floating inputs can have multiple dyadic encodings. Integer and
    logical arrays are supplied in their original class at point zero. -/
def cacheCoefficients (p : ColumnParams) : List Fixed :=
  if p.tags.coeff = "double" ∨ p.tags.coeff = "single" then p.coefficients.map cacheDyadic
  else p.coefficients

def vectorText (p : ColumnParams) : Option (Bool × List CoeffText) :=
  if p.nInputs = 0 then none
  else some (p.tags.columnVector, (cacheCoefficients p).map (expressionFor p.tags.coeff))

def columnKey (p : ColumnParams) : ColumnKey :=
  [("defaults", .defaults defaultArgs), ("fir_draw_version", .value (.num "double" 5))] ++
  (callbackArgs {p with coefficients := cacheCoefficients p}).map (fun kv => (kv.1, .value kv.2)) ++
  [("coeff_text", .expression (vectorText p))]

theorem defaults_complete :
    tenth = ⟨3602879701896397, 55⟩ ∧
    librarySeed = ⟨0, [tenth], 2, 3, 25, 24, "off", "Fabric", "off", "off", "off",
      16, 0, "Signed", {}, true, true, true, true, true, true⟩ ∧
    defaultArgs =
      [("n_inputs", .num "double" 0), ("coeff", .vector "double" false [tenth]),
       ("add_latency", .num "double" 2), ("mult_latency", .num "double" 3),
       ("coeff_bit_width", .num "double" 25), ("coeff_bin_pt", .num "double" 24),
       ("first_stage_hdl", .text "off"), ("adder_imp", .text "Fabric"),
       ("async", .text "off"), ("bus_input", .text "off"), ("dbl", .text "off"),
       ("input_width", .num "double" 16), ("input_bp", .num "double" 0), ("input_type", .text "Unsigned")] :=
  ⟨rfl, rfl, rfl⟩

theorem lookup_contract (direct : Bool) (k name : String) (v : Arg) (tail : Args) :
    columnLookup direct ((name,v)::tail) k =
      (if name = k then some v else columnLookup direct tail k) ∧
    columnLookup false [] k = defaultArgs.lookup k ∧ columnLookup true [] k = none := by
  by_cases h : name = k
  · simp [columnLookup, List.lookup, h]
  · simp [columnLookup, List.lookup, h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem callback_order (p : ColumnParams) :
    callbackArgs p =
      [("n_inputs", .num p.tags.count p.nInputs),
       ("coeff", .vector p.tags.coeff p.tags.columnVector p.coefficients),
       ("add_latency", .num p.tags.add p.addLatency), ("mult_latency", .num p.tags.mult p.multLatency),
       ("coeff_bit_width", .num p.tags.width p.coeffBitWidth), ("coeff_bin_pt", .num p.tags.point p.coeffBinPt),
       ("first_stage_hdl", .text p.firstStageHdl), ("adder_imp", .text p.adderImplementation),
       ("async", .text p.asyncSetting), ("bus_input", .text p.busSetting),
       ("input_width", .num p.tags.busWidth p.inputWidth), ("input_bp", .num p.tags.busPoint p.inputBinPt),
       ("input_type", .text p.inputType), ("dbl", .text p.doubleSetting)] := rfl

theorem ordered_column_key (p : ColumnParams) :
    let xs := if p.tags.coeff = "double" ∨ p.tags.coeff = "single"
      then p.coefficients.map cacheDyadic else p.coefficients
    columnKey p = ("defaults", .defaults defaultArgs) ::
      ("fir_draw_version", .value (.num "double" 5)) ::
      ((callbackArgs {p with coefficients := xs}).map (fun kv => (kv.1, Cell.value kv.2)) ++
      [("coeff_text", .expression (if p.nInputs = 0 then none else
        some (p.tags.columnVector, xs.map (expressionFor p.tags.coeff))))]) := rfl

structure ColumnCache where
  version : Option Nat := none
  state : Option Nat := none
  snapshot : Option ColumnKey := none
  parameters : Option ColumnKey := none
  persistent : Bool := false
  deriving DecidableEq, Repr

def columnHit (hash : ColumnHash) (old : ColumnCache) (p : ColumnParams) : Bool :=
  old.version == some 3 && old.state == some (hash (columnKey p)) &&
    old.snapshot == some (columnKey p) &&
    (old.parameters.bind fun a => a.lookup "coeff_text") == some (.expression (vectorText p))

def saveColumn (hash : ColumnHash) (library : Bool) (p : ColumnParams) : ColumnCache :=
  if library then { parameters := some (columnKey p), persistent := true }
  else ⟨some 3, some (hash (columnKey p)), some (columnKey p), some (columnKey p), true⟩

def expireColumn (old : ColumnCache) : ColumnCache :=
  if old.parameters.isSome && old.state.isSome then {old with state := none} else old

inductive ColumnPlan where
  | reject (e : ColumnError)
  | retain
  | clear
  | rebuild (doubled : Bool) (forwarded : Args)
  deriving DecidableEq, Repr

def planColumn (m : String) (hash : ColumnHash) (old : ColumnCache) (p : ColumnParams) : ColumnPlan :=
  if let some e := beforeCache m p then .reject e
  else if !p.emptyChecks then .reject .emptyParameter
  else if columnHit hash old p then .retain
  else if p.nInputs = 0 then .clear
  else if p.doubleSetting = "on" then .rebuild true (callbackArgs p)
  else .rebuild false (callbackArgs p)

theorem column_hit_iff (hash : ColumnHash) (old : ColumnCache) (p : ColumnParams) :
    columnHit hash old p = true ↔
      old.version = some 3 ∧ old.state = some (hash (columnKey p)) ∧
      old.snapshot = some (columnKey p) ∧
      (old.parameters.bind fun a => a.lookup "coeff_text") = some (.expression (vectorText p)) := by
  simp [columnHit, and_assoc]

theorem column_miss_iff (hash : ColumnHash) (old : ColumnCache) (p : ColumnParams) :
    columnHit hash old p = false ↔
      old.version ≠ some 3 ∨ old.state ≠ some (hash (columnKey p)) ∨
      old.snapshot ≠ some (columnKey p) ∨
      (old.parameters.bind fun a => a.lookup "coeff_text") ≠ some (.expression (vectorText p)) := by
  rw [← Bool.not_eq_true, column_hit_iff]
  simp only [ne_eq, Classical.not_and_iff_not_or_not]

theorem saved_column_contract (hash : ColumnHash) (library : Bool) (p : ColumnParams) :
    saveColumn hash library p =
      (if library then ⟨none, none, none, some (columnKey p), true⟩
       else ⟨some 3, some (hash (columnKey p)), some (columnKey p), some (columnKey p), true⟩) ∧
    columnHit hash (saveColumn hash library p) p = !library := by
  cases library
  · refine ⟨rfl, (column_hit_iff _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨rfl, rfl⟩

theorem expired_column_misses (hash : ColumnHash) (old : ColumnCache) (p : ColumnParams) :
    expireColumn old = (if old.parameters.isSome && old.state.isSome then
      {old with state := none} else old) ∧
    columnHit hash (expireColumn old) p = false := by
  refine ⟨rfl, ?_⟩
  cases old with
  | mk v s a b l => cases b <;> cases s <;> simp [expireColumn, columnHit]

theorem plan_column_contract (m : String) (hash : ColumnHash) (old : ColumnCache) (p : ColumnParams) :
    planColumn m hash old p =
      match beforeCache m p with
      | some e => .reject e
      | none =>
        if p.emptyChecks = false then .reject .emptyParameter
        else if columnHit hash old p then .retain
        else if p.nInputs = 0 then .clear
        else .rebuild (p.doubleSetting == "on") (callbackArgs p) := by
  cases h : beforeCache m p <;> by_cases hd : p.doubleSetting = "on" <;>
    simp [planColumn, h, hd] <;> rw [beq_eq_false_iff_ne.mpr hd]

/-- For the same mask fields and any hash, a saved floating vector hits
    precisely on elementwise value equality, even for a constant hash. -/
theorem floating_vector_cache_iff (hash : ColumnHash) (p : ColumnParams) (ys : List Fixed)
    (kind : p.tags.coeff = "double" ∨ p.tags.coeff = "single") :
    columnHit hash (saveColumn hash false p) {p with coefficients := ys} = true ↔
      p.coefficients.map (fun x => (x.code : Rat) * 2 ^ (-x.point)) =
        ys.map (fun y => (y.code : Rat) * 2 ^ (-y.point)) := by
  rw [← cache_vector_iff, column_hit_iff]
  constructor
  · intro h
    have key : columnKey p = columnKey {p with coefficients := ys} := Option.some.inj h.2.2.1
    have coeff := congrArg (fun k : ColumnKey => k[3]?) key
    simpa [columnKey, callbackArgs, cacheCoefficients, kind] using coeff
  · intro h
    have same : cacheCoefficients p = cacheCoefficients {p with coefficients := ys} := by
      simpa [cacheCoefficients, kind] using h
    have text : vectorText p = vectorText {p with coefficients := ys} := by
      unfold vectorText
      rw [same]
    have key : columnKey p = columnKey {p with coefficients := ys} := by
      unfold columnKey
      rw [same, text]
    rw [← key, ← text]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- A class or orientation change forces a miss even when all represented
    values and the hash coincide. -/
theorem coefficient_metadata_miss (hash : ColumnHash) (p q : ColumnParams)
    (changed : p.tags.coeff ≠ q.tags.coeff ∨ p.tags.columnVector ≠ q.tags.columnVector) :
    columnHit hash (saveColumn hash false p) q = false := by
  rw [← Bool.not_eq_true, column_hit_iff]
  intro h
  have key : columnKey p = columnKey q := Option.some.inj h.2.2.1
  have coeff := congrArg (fun k : ColumnKey => k[3]?) key
  simp [columnKey, callbackArgs] at coeff
  exact changed.elim (fun ne => ne coeff.1) (fun ne => ne coeff.2.1)

/-- Saving 1/2 and evaluating 2/4 retains the drawing. Changing to 3/4
    rebuilds the single column and forwards the original evaluated pairs. -/
theorem dyadic_plan_regression (hash : ColumnHash) :
    let p := {librarySeed with nInputs := 1, coefficients := [⟨1, 1⟩]}
    let equal := {p with coefficients := [⟨2, 2⟩]}
    let other := {p with coefficients := [⟨3, 2⟩]}
    let old := saveColumn hash false p
    columnHit hash old equal = true ∧
    planColumn "fir_col_async" hash old equal = .retain ∧
    columnHit hash old other = false ∧
    planColumn "fir_col_async" hash old other = .rebuild false (callbackArgs other) := by
  let p := {librarySeed with nInputs := 1, coefficients := [⟨1, 1⟩]}
  let equal := {p with coefficients := [⟨2, 2⟩]}
  let other := {p with coefficients := [⟨3, 2⟩]}
  let old := saveColumn hash false p
  have hit : columnHit hash old equal = true :=
    (floating_vector_cache_iff hash p [⟨2, 2⟩] (.inl rfl)).mpr (by rw [← cache_vector_iff]; rfl)
  have miss : columnHit hash old other = false := by
    rw [← Bool.not_eq_true, floating_vector_cache_iff hash p [⟨3, 2⟩] (.inl rfl), ← cache_vector_iff]
    decide
  refine ⟨hit, ?_, miss, ?_⟩
  · change planColumn _ hash old equal = _
    rw [plan_column_contract, hit, show beforeCache "fir_col_async" equal = none by rfl]
    rfl
  · change planColumn _ hash old other = _
    rw [plan_column_contract, miss, show beforeCache "fir_col_async" other = none by rfl]
    rfl

theorem zero_width_before_hit (hash : ColumnHash) (old : ColumnCache) (p : ColumnParams)
    (he : p.evaluated) (hc : p.countAttributes) (hn : 0 < p.nInputs) (hw : p.coeffBitWidth = 0) :
    planColumn "fir_col_async" hash old p = .reject .invalidWidth ∧
    (p.doubleSetting = "on" → ∀ q, resolveDoubleColumn p q = .error .invalidWidth) := by
  have hne : p.nInputs ≠ 0 := by omega
  have hge : ¬p.nInputs < 0 := by omega
  constructor
  · simp [planColumn, beforeCache, invalidCount, activeError, he, hc, hne, hw, hge]
  · intro hd q
    simp [resolveDoubleColumn, invalidCount, hd, hc, hge, activeError, hw]

end CasperLean.FirColAsync
