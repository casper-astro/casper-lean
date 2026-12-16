import CasperLean.Blocks.FirDblTapWitnesses

/-! Evaluated column arguments, validation, editor state and generated connectivity.
Scalar classes and symbolic coefficient expressions use the accepted tap interface. -/
namespace Casper.FirDblCol

open Casper.FirDblTap (Scalar Factor Setting CoeffText Feed TapMask Evaluation Fault
  scalarValue selectFeed coeffText)

structure CoeffArray where
  /-- A column vector has the same linear order but a different printed shape. -/
  column : Bool
  realVector : Bool
  values : List Scalar
  /-- Distinguish invalid shapes/classes and empty arrays in inactive snapshots. -/
  identity : String := ""
  deriving DecidableEq

structure SourceArgs where
  lanes : Setting
  coeff : CoeffArray
  addLatency : Setting
  multLatency : Setting
  width : Setting
  bp : Setting
  firstStageHDL : String
  adderImplementation : String
  deriving DecidableEq

inductive Value
  | field (s : Setting)
  | vector (v : CoeffArray)
  | literal (v : String)
  deriving DecidableEq

abbrev Arguments := List (String × Value)

/-- The rational here is the binary64 evaluation of the decimal 0.1. -/
def fallback : Arguments :=
  [("n_inputs", .field ⟨"double", some 1, ""⟩),
   ("coeff", .vector ⟨false, true, [.floating "double" ⟨3602879701896397,36028797018963968⟩], ""⟩),
   ("add_latency", .field ⟨"double", some 2, ""⟩),
   ("mult_latency", .field ⟨"double", some 3, ""⟩),
   ("coeff_bit_width", .field ⟨"double", some 25, ""⟩),
   ("coeff_bin_pt", .field ⟨"double", some 24, ""⟩),
   ("first_stage_hdl", .literal "off"), ("adder_imp", .literal "Fabric")]

def callback (a : SourceArgs) : Arguments :=
  [("n_inputs", .field a.lanes), ("coeff", .vector a.coeff),
   ("mult_latency", .field a.multLatency), ("add_latency", .field a.addLatency),
   ("coeff_bit_width", .field a.width), ("coeff_bin_pt", .field a.bp),
   ("first_stage_hdl", .literal a.firstStageHDL), ("adder_imp", .literal a.adderImplementation)]

def getVar (xs : Arguments) (key : String) : Option Value :=
  (xs.lookup key).or (fallback.lookup key)

def parse (xs : Arguments) : Option SourceArgs :=
  match getVar xs "n_inputs", getVar xs "coeff", getVar xs "add_latency",
      getVar xs "mult_latency", getVar xs "coeff_bit_width", getVar xs "coeff_bin_pt",
      getVar xs "first_stage_hdl", getVar xs "adder_imp" with
  | some (.field n), some (.vector v), some (.field a), some (.field m),
    some (.field w), some (.field b), some (.literal f), some (.literal i) =>
      some ⟨n,v,a,m,w,b,f,i⟩
  | _, _, _, _, _, _, _, _ => none

theorem lookup_contract (xs : Arguments) (key k : String) (v : Value) :
    getVar ((k,v)::xs) key = (if key = k then some v else getVar xs key) ∧
    getVar [] key = fallback.lookup key := by
  by_cases h : key = k
  · simp [getVar,h]
  · simp [getVar,List.lookup_cons,h,beq_eq_false_iff_ne.mpr h]

theorem parse_contract (xs : Arguments) :
    parse xs =
    match (xs.lookup "n_inputs").or (fallback.lookup "n_inputs"),
          (xs.lookup "coeff").or (fallback.lookup "coeff"),
          (xs.lookup "add_latency").or (fallback.lookup "add_latency"),
          (xs.lookup "mult_latency").or (fallback.lookup "mult_latency"),
          (xs.lookup "coeff_bit_width").or (fallback.lookup "coeff_bit_width"),
          (xs.lookup "coeff_bin_pt").or (fallback.lookup "coeff_bin_pt"),
          (xs.lookup "first_stage_hdl").or (fallback.lookup "first_stage_hdl"),
          (xs.lookup "adder_imp").or (fallback.lookup "adder_imp") with
    | some (.field n), some (.vector v), some (.field a), some (.field m),
      some (.field w), some (.field b), some (.literal f), some (.literal i) =>
        some ⟨n,v,a,m,w,b,f,i⟩
    | _, _, _, _, _, _, _, _ => none := by rfl

theorem fallback_contract :
    parse [] = some ⟨⟨"double", some 1, ""⟩,
      ⟨false,true,[.floating "double" ⟨3602879701896397,36028797018963968⟩],""⟩,
      ⟨"double", some 2, ""⟩, ⟨"double", some 3, ""⟩, ⟨"double", some 25, ""⟩,
      ⟨"double", some 24, ""⟩, "off", "Fabric"⟩ ∧
    fallback.map Prod.fst = ["n_inputs","coeff","add_latency","mult_latency",
      "coeff_bit_width","coeff_bin_pt","first_stage_hdl","adder_imp"] := ⟨rfl,rfl⟩

theorem callback_reads (a : SourceArgs) (extra : Arguments) :
    parse (callback a ++ extra) = some a := rfl

/-- The typed printed expression is interpreted by the tap mask in MATLAB.
Decimal expressions evaluate as double, even for smaller integer classes. -/
def evaluateFactor : CoeffText → Option Scalar
  | .blank => none
  | .decimal x => some (.floating "double" x)
  | .shifted k hi lo =>
      if k = "int64" then some (.int64 (hi * 4294967296 + lo))
      else if k = "uint64" then some (.uint64 (hi * 4294967296 + lo)) else none

def emitted : Scalar → Scalar
  | .int64 n => .int64 n
  | .uint64 n => .uint64 n
  | x => .floating "double" (scalarValue x)

theorem evaluate_factor_contract (k : String) (hi lo : Int) (x : Factor) :
    evaluateFactor .blank = none ∧ evaluateFactor (.decimal x) = some (.floating "double" x) ∧
    evaluateFactor (.shifted k hi lo) =
      if k = "int64" then some (.int64 (hi * 2^32 + lo))
      else if k = "uint64" then some (.uint64 (hi * 2^32 + lo)) else none := ⟨rfl,rfl,rfl⟩

theorem exact_coefficient (x : Scalar) :
    evaluateFactor (coeffText true x) = some (emitted x) ∧
    scalarValue (emitted x) = scalarValue x ∧ selectFeed (emitted x) =
      match x with
      | .int64 n => Casper.FirDblTap.integerFeed n (2^63-1)
      | .uint64 n => Casper.FirDblTap.integerFeed n (2^64-1)
      | _ => .direct := by
  cases x <;> simp [emitted, coeffText, evaluateFactor, scalarValue, selectFeed] <;> omega

def needsSplit (x : Scalar) : Bool :=
  match selectFeed x with
  | .split .. => true
  | _ => false

theorem wide_contract (xs : List Scalar) :
    xs.any needsSplit = true ↔ ∃ x ∈ xs, ∃ hi lo, selectFeed x = .split hi lo := by
  simp only [List.any_eq_true]
  have e (x : Scalar) : needsSplit x = true ↔ ∃ hi lo, selectFeed x = .split hi lo := by
    unfold needsSplit
    cases selectFeed x <;> simp
  simp only [e]

structure SourcePlan where
  laneCount : Nat
  fields : SourceArgs
  deriving DecidableEq

def sourceBuildPlan (a : SourceArgs) : SourcePlan := ⟨a.coeff.values.length,a⟩

def SourcePlanMatches (a : SourceArgs) (p : SourcePlan) : Prop :=
  p.laneCount = a.coeff.values.length ∧ p.fields = a

theorem source_build_plan_matches (a : SourceArgs) :
    SourcePlanMatches a (sourceBuildPlan a) := ⟨rfl,rfl⟩

theorem source_plan_matches_unique (a : SourceArgs) (p : SourcePlan)
    (h : SourcePlanMatches a p) : p = sourceBuildPlan a := by
  cases p
  simp [SourcePlanMatches, sourceBuildPlan] at *
  exact h

inductive SourceResult
  | wrongMaskType | malformed | invalidCount | invalidWidth | coefficientCountError
  | wideWidthError | widePointError | evaluationFailed | emptyMismatch
  | cached | emptyGraph | graphPlan (plan : SourcePlan)
  deriving DecidableEq

/-- A missing number represents a failed scalar real finite integer test.
The lane value denotes the checked count after conversion to double. -/
def sourceResolve (a : SourceArgs) : SourceResult :=
  match a.lanes.number with
  | none => .invalidCount
  | some n =>
    if n < 0 then .invalidCount
    else if n = 0 then .emptyGraph
    else if !a.width.number.any (fun w => 0 < w) then .invalidWidth
    else if !a.coeff.realVector || a.coeff.values.isEmpty || a.coeff.values.length != n.toNat
      then .coefficientCountError
    else if a.coeff.values.any needsSplit then
      if a.width.number.any (fun w => w > 4096) then .wideWidthError
      else if a.bp.number.isNone then .widePointError
      else .graphPlan (sourceBuildPlan a)
    else .graphPlan (sourceBuildPlan a)

/-- Specification uses signed numel equality and separate active width tests. -/
def validationSpec (a : SourceArgs) : SourceResult :=
  match a.lanes.number with
  | none => .invalidCount
  | some n =>
    if n < 0 then .invalidCount
    else if n = 0 then .emptyGraph
    else match a.width.number with
      | none => .invalidWidth
      | some w =>
        if w ≤ 0 then .invalidWidth
        else if a.coeff.realVector = false ∨ (a.coeff.values.length : Int) ≠ n then
          .coefficientCountError
        else if a.coeff.values.any needsSplit = true ∧ 4096 < w then .wideWidthError
        else if a.coeff.values.any needsSplit = true ∧ a.bp.number = none then .widePointError
        else .graphPlan ⟨a.coeff.values.length,a⟩

def SourceExpected (a : SourceArgs) (result : SourceResult) : Prop :=
  result = validationSpec a

theorem source_resolve_complete (a : SourceArgs) : SourceExpected a (sourceResolve a) := by
  unfold SourceExpected sourceResolve validationSpec
  cases a.lanes.number with
  | none => rfl
  | some n =>
    by_cases hn : n < 0
    · simp [hn]
    by_cases hz : n = 0
    · simp [hz]
    have hv : (a.coeff.values.isEmpty || a.coeff.values.length != n.toNat) = true ↔
        (a.coeff.values.length : Int) ≠ n := by
      cases a.coeff.values <;> simp <;> omega
    cases a.width.number with
    | none => simp [hn,hz]
    | some w =>
      by_cases hw : w ≤ 0
      · simp [hn,hz,hw,Int.not_lt.mpr hw]
      cases a.coeff.realVector <;> cases a.coeff.values.any needsSplit <;>
        simp [hn,hz,hw,Int.not_le.mp hw, hv, sourceBuildPlan]

theorem source_expected_exact (a : SourceArgs) (result : SourceResult) :
    SourceExpected a result ↔ result = sourceResolve a := by
  unfold SourceExpected
  rw [show sourceResolve a = validationSpec a from source_resolve_complete a]

theorem source_zero_bypasses_coefficient_count (a : SourceArgs) (h : a.lanes.number = some 0) :
    sourceResolve a = .emptyGraph := by simp [sourceResolve,h]

theorem source_negative_count_rejected (a : SourceArgs) (n : Int)
    (h : a.lanes.number = some n) (hn : n < 0) :
    sourceResolve a = .invalidCount := by simp [sourceResolve,h,hn]

theorem invalid_lane_rejected (a : SourceArgs) (h : a.lanes.number = none) :
    sourceResolve a = .invalidCount := by simp [sourceResolve,h]

theorem active_width_required (a : SourceArgs) (n : Int)
    (hn : a.lanes.number = some n) (pos : 0 < n)
    (hw : a.width.number = none ∨ ∃ w, a.width.number = some w ∧ w ≤ 0) :
    sourceResolve a = .invalidWidth := by
  symm
  apply (source_expected_exact a _).mp
  rcases hw with hw | ⟨w,hw,h⟩ <;> simp_all [SourceExpected,validationSpec,Int.not_lt.mpr
    (Int.le_of_lt pos),Int.ne_of_gt pos]

theorem source_positive_matched_plan (a : SourceArgs) (n : Nat) (w : Int)
    (hn : a.lanes.number = some (n : Int)) (pos : 0 < n)
    (hw : a.width.number = some w) (pw : 0 < w)
    (hv : a.coeff.realVector = true) (hc : a.coeff.values.length = n)
    (wide : a.coeff.values.any needsSplit = true → w ≤ 4096 ∧ a.bp.number ≠ none) :
    sourceResolve a = .graphPlan (sourceBuildPlan a) := by
  rw [show sourceResolve a = validationSpec a from source_resolve_complete a]
  have nl : ¬ (n : Int) < 0 := by omega
  have nz : (n : Int) ≠ 0 := by omega
  simp only [validationSpec, hn, nl, nz, hw, Int.not_le.mpr pw, hv, hc, sourceBuildPlan]
  grind

theorem accepted_plan_width (a : SourceArgs) (p : SourcePlan)
    (h : sourceResolve a = .graphPlan p) :
    0 < p.laneCount ∧ p.fields = a ∧ p.laneCount = a.coeff.values.length ∧
      ∃ w, a.width.number = some w ∧ 0 < w := by
  rw [show sourceResolve a = validationSpec a from source_resolve_complete a] at h
  unfold validationSpec at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp_all
  omega

inductive TextVector
  | blank
  | matrix (column : Bool) (elements : List CoeffText)
  deriving DecidableEq

def expression (a : SourceArgs) : TextVector :=
  if a.lanes.number = some 0 then .blank
  else .matrix a.coeff.column (a.coeff.values.map (coeffText true))

theorem expression_contract (a : SourceArgs) :
    expression a = if a.lanes.number = some 0 then .blank else
      .matrix a.coeff.column (a.coeff.values.map fun x =>
        match x with
        | .int64 n => .shifted "int64" (n / 2^32) (n % 2^32)
        | .uint64 n => .shifted "uint64" (n / 2^32) (n % 2^32)
        | .small _ n => .decimal ⟨n,1⟩
        | .logical b => .decimal ⟨if b then 1 else 0,1⟩
        | .floating _ f => .decimal f) := by
  unfold expression
  split
  · rfl
  congr 2
  funext x
  cases x <;> rfl

inductive KeyValue
  | defaults (xs : Arguments)
  | version (n : Nat)
  | raw (v : Value)
  | text (v : TextVector)
  deriving DecidableEq

abbrev Key := List (String × KeyValue)
abbrev HashFn := Key → Nat

def stateArgs (xs : Arguments) (a : SourceArgs) : Key :=
  [("defaults",.defaults fallback),("fir_draw_version",.version 4)] ++
    xs.map (fun kv => (kv.1, .raw kv.2)) ++ [("coeff_text",.text (expression a))]

theorem ordered_key (xs : Arguments) (a : SourceArgs) :
    stateArgs xs a = ("defaults",.defaults fallback) :: ("fir_draw_version",.version 4) ::
      (xs.map (fun kv => (kv.1, KeyValue.raw kv.2)) ++
        [("coeff_text",.text (expression a))]) := rfl

theorem callback_key (a : SourceArgs) :
    stateArgs (callback a) a =
      [("defaults",.defaults fallback),("fir_draw_version",.version 4),
       ("n_inputs",.raw (.field a.lanes)),("coeff",.raw (.vector a.coeff)),
       ("mult_latency",.raw (.field a.multLatency)),("add_latency",.raw (.field a.addLatency)),
       ("coeff_bit_width",.raw (.field a.width)),("coeff_bin_pt",.raw (.field a.bp)),
       ("first_stage_hdl",.raw (.literal a.firstStageHDL)),
       ("adder_imp",.raw (.literal a.adderImplementation)),("coeff_text",.text (expression a))] := rfl

/-- Parameters are recorded as an assignment log. Reading the last assignment
also handles duplicate user keys before the appended coefficient text. -/
structure Saved where
  version : Option Nat
  state : Option Nat
  snapshot : Option Key
  parameters : Option Key
  persistent : Bool

def cacheHit (hash : HashFn) (s : Saved) (xs : Arguments) (a : SourceArgs) : Bool :=
  s.version == some 3 && s.state == some (hash (stateArgs xs a)) &&
  s.snapshot == some (stateArgs xs a) &&
  s.parameters.bind (fun ps => ps.reverse.lookup "coeff_text") == some (.text (expression a))

theorem cache_iff (hash : HashFn) (s : Saved) (xs : Arguments) (a : SourceArgs) :
    cacheHit hash s xs a = true ↔
    s.version = some 3 ∧ s.state = some (hash (stateArgs xs a)) ∧
    s.snapshot = some (stateArgs xs a) ∧
    s.parameters.bind (fun ps => ps.reverse.lookup "coeff_text") = some (.text (expression a)) := by
  simp [cacheHit, and_assoc]

def saveColumn (hash : HashFn) (library : Bool) (xs : Arguments) (a : SourceArgs) : Saved :=
  let key := stateArgs xs a
  if library then ⟨none,none,none,some key,true⟩
  else ⟨some 3,some (hash key),some key,some key,true⟩

def expire (s : Saved) : Saved :=
  if s.parameters.isSome && s.state.isSome then {s with state := none} else s

theorem save_contract (hash : HashFn) (xs : Arguments) (a : SourceArgs) :
    saveColumn hash false xs a = ⟨some 3,some (hash (stateArgs xs a)),
      some (stateArgs xs a),some (stateArgs xs a),true⟩ ∧
    saveColumn hash true xs a = ⟨none,none,none,some (stateArgs xs a),true⟩ ∧
    cacheHit hash (saveColumn hash false xs a) xs a = true ∧
    cacheHit hash (saveColumn hash true xs a) xs a = false := by
  refine ⟨rfl,rfl,?_,rfl⟩
  rw [cache_iff]
  simp [saveColumn,stateArgs]

theorem expired_misses (hash : HashFn) (s : Saved) (xs : Arguments) (a : SourceArgs) :
    cacheHit hash (expire s) xs a = false ∧ (expire s).parameters = s.parameters ∧
    (expire s).snapshot = s.snapshot ∧ (expire s).version = s.version ∧
    (expire s).persistent = s.persistent ∧
    (expire s).state = if s.parameters.isSome then none else s.state := by
  cases s with
  | mk v st snap ps p =>
    cases st <;> cases ps <;> simp [expire, cacheHit]

theorem collision_misses (hash : HashFn) (a b : SourceArgs) (h : a ≠ b) :
    cacheHit hash (saveColumn hash false (callback a) a) (callback b) b = false := by
  have ne : stateArgs (callback a) a ≠ stateArgs (callback b) b := by
    rw [callback_key, callback_key]
    cases a
    cases b
    simp at *
    grind
  simp [cacheHit,saveColumn,ne]

structure SourceControl where
  maskType : String
  hash : HashFn
  saved : Saved
  evaluation : Evaluation
  library : Bool
  fault : Fault

def checkedReuse (c : SourceControl) (xs : Arguments) (a : SourceArgs)
    (ready : SourceResult) : SourceResult :=
  match c.evaluation with
  | .failed => .evaluationFailed
  | .inconsistent => .emptyMismatch
  | _ => if cacheHit c.hash c.saved xs a then .cached else ready

def sourceDispatch (c : SourceControl) (xs : Arguments) : SourceResult :=
  if c.maskType != "fir_dbl_col" then .wrongMaskType else
  match parse xs with
  | none => .malformed
  | some a =>
    match sourceResolve a with
    | .emptyGraph => checkedReuse c xs a .emptyGraph
    | .graphPlan p => checkedReuse c xs a (.graphPlan p)
    | error => error

def SourceControlExpected (c : SourceControl) (xs : Arguments) (result : SourceResult) : Prop :=
  result = if c.maskType = "fir_dbl_col" then
    match parse xs with
    | none => .malformed
    | some a =>
      let r := validationSpec a
      match r with
      | .emptyGraph | .graphPlan _ =>
        if c.evaluation = .failed then .evaluationFailed
        else if c.evaluation = .inconsistent then .emptyMismatch
        else if cacheHit c.hash c.saved xs a = true then .cached else r
      | _ => r
    else .wrongMaskType

theorem source_complete (c : SourceControl) (xs : Arguments) :
    SourceControlExpected c xs (sourceDispatch c xs) := by
  unfold SourceControlExpected sourceDispatch
  by_cases h : c.maskType = "fir_dbl_col"
  · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases parse xs with
    | none => rfl
    | some a =>
      dsimp only
      rw [show sourceResolve a = validationSpec a from source_resolve_complete a]
      cases validationSpec a <;> try rfl
      all_goals unfold checkedReuse; cases c.evaluation <;> rfl
  · simp [h]

theorem source_control_expected_exact (c : SourceControl) (xs : Arguments) (r : SourceResult) :
    SourceControlExpected c xs r ↔ r = sourceDispatch c xs := by
  have e := source_complete c xs
  unfold SourceControlExpected at *
  rw [e]

theorem source_mask_precedes_cache (c : SourceControl) (xs : Arguments)
    (h : c.maskType ≠ "fir_dbl_col") : sourceDispatch c xs = .wrongMaskType := by
  simp [sourceDispatch,h]

theorem zero_width_before_cache (c : SourceControl) (a : SourceArgs) (n : Int)
    (hm : c.maskType = "fir_dbl_col") (hn : a.lanes.number = some n)
    (hp : 0 < n) (hw : a.width.number = some 0) :
    sourceDispatch c (callback a) = .invalidWidth := by
  have r := active_width_required a n hn hp (.inr ⟨0,hw,by decide⟩)
  have p := callback_reads a []
  rw [List.append_nil] at p
  simp [sourceDispatch,hm,p,r]

theorem source_cache_precedes_rebuild (c : SourceControl) (xs : Arguments) (a : SourceArgs)
    (m : c.maskType = "fir_dbl_col") (pa : parse xs = some a)
    (ready : sourceResolve a = .emptyGraph ∨ ∃ p, sourceResolve a = .graphPlan p)
    (ev : c.evaluation = .ok ∨ c.evaluation = .emptyAgain)
    (hit : cacheHit c.hash c.saved xs a = true) : sourceDispatch c xs = .cached := by
  rcases ready with r | ⟨p,r⟩ <;> rcases ev with e | e <;> simp [sourceDispatch,m,pa,r,checkedReuse,e,hit]

/-- Literal keys supplied to each tree, excluding editor-only Position. -/
def source_tree_keys : List String :=
  ["n_inputs", "csp_latency", "first_stage_hdl", "adder_imp"]

/-- Exact parameter names of adder_tree SID 414 in the pinned misc SLX. -/
def source_tree_mask_keys : List String :=
  ["n_inputs", "csp_latency", "adder_imp", "first_stage_hdl", "floating_point",
   "dvalid_en", "float_type", "frac_width", "exp_width"]

def sourceUnknownKeys (requested available : List String) : List String :=
  requested.filter fun key => !available.contains key

theorem source_latency_key_absent : "latency" ∉ source_tree_mask_keys := by
  decide

theorem source_csp_latency_key_present : "csp_latency" ∈ source_tree_mask_keys := by
  decide

/-- Whether a literal generated plan uses the tree branch. -/
def sourcePlanTreeKeys (p : SourcePlan) : List String :=
  if 1 < p.laneCount then source_tree_keys else []

theorem source_single_lane_avoids_tree (p : SourcePlan) (hn : p.laneCount = 1) :
    sourcePlanTreeKeys p = [] := by
  simp [sourcePlanTreeKeys, hn]

/-- A checked named-parameter interface accepts precisely requests with no
unknown key.  This is an executable interface check, not a claim that MATLAB
has been executed or that a particular error occurs at a particular time. -/
def sourceCheckedInterfaceAccepts (requested available : List String) : Bool :=
  (sourceUnknownKeys requested available).isEmpty


theorem source_multilane_checked_interface_accepts (p : SourcePlan) (hn : 1 < p.laneCount) :
    sourcePlanTreeKeys p = ["n_inputs","csp_latency","first_stage_hdl","adder_imp"] ∧
    sourceUnknownKeys (sourcePlanTreeKeys p) source_tree_mask_keys = [] ∧
    sourceCheckedInterfaceAccepts (sourcePlanTreeKeys p) source_tree_mask_keys = true := by
  rw [sourcePlanTreeKeys, ite_eq_left hn]
  decide

def sourceTapPortCounts (p : SourcePlan) : Nat × Nat :=
  if p.fields.width.number = some 0 then (0, 0) else (4, 6)

theorem source_zero_width_child_empty (p : SourcePlan)
    (hw : p.fields.width.number = some 0) : sourceTapPortCounts p = (0, 0) := by
  simp [sourceTapPortCounts, hw]

theorem source_nonzero_width_tap_shape (p : SourcePlan)
    (hw : p.fields.width.number ≠ some 0) : sourceTapPortCounts p = (4, 6) := by
  simp [sourceTapPortCounts, hw]

theorem planned_taps_have_ports (a : SourceArgs) (p : SourcePlan)
    (h : sourceResolve a = .graphPlan p) :
    sourceTapPortCounts p = (4,6) := by
  obtain ⟨_,e,_,w,hw,hp⟩ := accepted_plan_width a p h
  apply source_nonzero_width_tap_shape
  simp [e,hw,Int.ne_of_gt hp]

/-- Source input/output shape after successful nonempty graph generation. -/
def sourceInputCount (n : Nat) : Nat := 4 * n

def sourceOutputCount (n : Nat) : Nat := if n = 0 then 0 else 4 * n + 2

theorem source_single_lane_shape : sourceInputCount 1 = 4 ∧ sourceOutputCount 1 = 6 := by
  decide

theorem source_single_lane_plan_shape (p : SourcePlan) (hn : p.laneCount = 1)
    (hw : p.fields.width.number ≠ some 0) :
    sourceTapPortCounts p = (4, 6) ∧
    sourcePlanTreeKeys p = [] ∧
    sourceInputCount p.laneCount = 4 ∧ sourceOutputCount p.laneCount = 6 := by
  simp [sourceTapPortCounts, sourcePlanTreeKeys, sourceInputCount,
    sourceOutputCount, hn, hw]

theorem source_empty_shape : sourceInputCount 0 = 0 ∧ sourceOutputCount 0 = 0 := by
  decide

theorem source_positive_shape (n : Nat) (hn : 0 < n) :
    sourceInputCount n = 4 * n ∧ sourceOutputCount n = 4 * n + 2 := by
  have hz : n ≠ 0 := by omega
  simp [sourceInputCount, sourceOutputCount, hz]

/-- Zero-based representation of the literal one-based `n_inputs+1-i` route. -/
def sourceBackLane {n : Nat} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by have := i.isLt; omega⟩

theorem source_back_involution {n : Nat} (i : Fin n) :
    sourceBackLane (sourceBackLane i) = i := by
  apply Fin.ext
  simp only [sourceBackLane]
  have := i.isLt
  omega

theorem source_back_injective {n : Nat} (i j : Fin n)
    (h : sourceBackLane i = sourceBackLane j) : i = j := by
  have h' := congrArg sourceBackLane h
  simpa only [source_back_involution] using h'

theorem source_back_surjective {n : Nat} (j : Fin n) :
    ∃ i : Fin n, sourceBackLane i = j := by
  exact ⟨sourceBackLane j, source_back_involution j⟩

theorem source_back_bijection {n : Nat} (j : Fin n) :
    ∃ i : Fin n, sourceBackLane i = j ∧
      ∀ k : Fin n, sourceBackLane k = j → k = i := by
  refine ⟨sourceBackLane j, source_back_involution j, ?_⟩
  intro k hk
  apply source_back_injective
  simpa only [source_back_involution] using hk

def sourceFrontRealPort {n : Nat} (i : Fin n) : Nat := 2 * i.val + 1
def sourceFrontImagPort {n : Nat} (i : Fin n) : Nat := 2 * i.val + 2
def sourceBackRealPort {n : Nat} (i : Fin n) : Nat := 2 * n + 2 * i.val + 1
def sourceBackImagPort {n : Nat} (i : Fin n) : Nat := 2 * n + 2 * i.val + 2
def sourceRealSumPort (n : Nat) : Nat := 4 * n + 1
def sourceImagSumPort (n : Nat) : Nat := 4 * n + 2

theorem source_front_real_port_bounds {n : Nat} (i : Fin n) :
    1 ≤ sourceFrontRealPort i ∧ sourceFrontRealPort i ≤ 2 * n := by
  simp only [sourceFrontRealPort]
  have := i.isLt
  omega

theorem source_front_imag_port_bounds {n : Nat} (i : Fin n) :
    1 ≤ sourceFrontImagPort i ∧ sourceFrontImagPort i ≤ 2 * n := by
  simp only [sourceFrontImagPort]
  have := i.isLt
  omega

theorem source_back_real_port_bounds {n : Nat} (i : Fin n) :
    2 * n < sourceBackRealPort i ∧ sourceBackRealPort i ≤ 4 * n := by
  simp only [sourceBackRealPort]
  have := i.isLt
  omega

theorem source_back_imag_port_bounds {n : Nat} (i : Fin n) :
    2 * n < sourceBackImagPort i ∧ sourceBackImagPort i ≤ 4 * n := by
  simp only [sourceBackImagPort]
  have := i.isLt
  omega

theorem source_real_imag_ports_distinct {n : Nat} (i j : Fin n) :
    sourceFrontRealPort i ≠ sourceFrontImagPort j := by
  simp only [sourceFrontRealPort, sourceFrontImagPort]
  omega

theorem source_front_real_port_injective {n : Nat} (i j : Fin n)
    (h : sourceFrontRealPort i = sourceFrontRealPort j) : i = j := by
  apply Fin.ext
  simp only [sourceFrontRealPort] at h
  omega

theorem source_back_passthrough_restores_lane {n : Nat} (i : Fin n) :
    sourceBackRealPort (sourceBackLane (sourceBackLane i)) = sourceBackRealPort i ∧
    sourceBackImagPort (sourceBackLane (sourceBackLane i)) = sourceBackImagPort i := by
  simp only [source_back_involution, and_self]

theorem source_two_lane_distinguishing_pair :
    (sourceBackLane (⟨0, by decide⟩ : Fin 2)).val = 1 ∧
    (sourceBackLane (⟨1, by decide⟩ : Fin 2)).val = 0 := by
  decide

def sourceTapMaskKeys : List String :=
  ["factor", "add_latency", "mult_latency", "coeff_bit_width", "coeff_bin_pt"]

def sourceColumnMaskKeys : List String :=
  ["n_inputs", "coeff", "add_latency", "mult_latency", "coeff_bit_width",
   "coeff_bin_pt", "first_stage_hdl", "adder_imp"]

def sourceLibraryDefaults : List (String × String) :=
  [("n_inputs", "0"), ("coeff", "0.10000000000000000555111512312578"),
   ("add_latency", "2"), ("mult_latency", "3"), ("coeff_bit_width", "25"),
   ("coeff_bin_pt", "24"), ("first_stage_hdl", "off"), ("adder_imp", "Fabric")]

def sourceFallbackDefaults : List (String × String) :=
  [("n_inputs", "1"), ("coeff", "0.1"), ("add_latency", "2"),
   ("mult_latency", "3"), ("coeff_bit_width", "25"), ("coeff_bin_pt", "24"),
   ("first_stage_hdl", "off"), ("adder_imp", "Fabric")]

theorem source_default_count_distinction :
    sourceLibraryDefaults.head? = some ("n_inputs", "0") ∧
    sourceFallbackDefaults.head? = some ("n_inputs", "1") := by
  decide

theorem source_all_mask_parameters_accounted :
    sourceLibraryDefaults.map Prod.fst = sourceColumnMaskKeys ∧
    sourceFallbackDefaults.map Prod.fst = sourceColumnMaskKeys := by
  decide

def catalog : Casper.FirDblTap.Catalog :=
  ⟨"casper_library/Downconverter/fir_dbl_col", "casper_library_downconverter/fir_dbl_col",
   "casper_library_downconverter_initialize", "casper_library_downconverter",
   "UseLocalSettings", false, "fir_dbl_col", true,
   "n_inputs=@1;coeff=@2;add_latency=@3;mult_latency=@4;coeff_bit_width=@5;coeff_bin_pt=@6;first_stage_hdl=&7;adder_imp=&8;",
   String.intercalate "|" (sourceLibraryDefaults.map Prod.snd),
   List.replicate 6 "edit" ++ ["checkbox","popup(Behavioral|Fabric|DSP48)"],
   List.replicate 8 true, List.replicate 8 true, List.replicate 8 "", none⟩

theorem generated_mask_contract :
    catalog = ⟨"casper_library/Downconverter/fir_dbl_col", "casper_library_downconverter/fir_dbl_col",
      "casper_library_downconverter_initialize","casper_library_downconverter",
      "UseLocalSettings",false,"fir_dbl_col",true,
      "n_inputs=@1;coeff=@2;add_latency=@3;mult_latency=@4;coeff_bit_width=@5;coeff_bin_pt=@6;first_stage_hdl=&7;adder_imp=&8;",
      "0|0.10000000000000000555111512312578|2|3|25|24|off|Fabric",
      ["edit","edit","edit","edit","edit","edit","checkbox","popup(Behavioral|Fabric|DSP48)"],
      [true,true,true,true,true,true,true,true], [true,true,true,true,true,true,true,true],
      ["","","","","","","",""],none⟩ ∧
    sourceColumnMaskKeys = ["n_inputs","coeff","add_latency","mult_latency","coeff_bit_width",
      "coeff_bin_pt","first_stage_hdl","adder_imp"] ∧
    sourceLibraryDefaults.map Prod.snd =
      ["0","0.10000000000000000555111512312578","2","3","25","24","off","Fabric"] ∧
    sourceFallbackDefaults.map Prod.snd = ["1","0.1","2","3","25","24","off","Fabric"] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- SID 414 entries in XML order. Values, evaluation, enable, and presence of a
parameter callback include the inherited MaskDefaults. -/
def savedTreeMask : List (String × String × Bool × Bool × Bool) :=
  [("n_inputs","2",true,true,false),("csp_latency","1",true,true,false),
   ("adder_imp","Fabric",false,true,false),("first_stage_hdl","on",false,true,false),
   ("floating_point","off",true,true,true),("dvalid_en","off",true,true,false),
   ("float_type","single",true,false,true),("frac_width","0",true,false,false),
   ("exp_width","0",true,false,false)]

theorem saved_tree_contract :
    savedTreeMask.map Prod.fst = source_tree_mask_keys ∧
    source_tree_mask_keys = ["n_inputs","csp_latency","adder_imp","first_stage_hdl",
      "floating_point","dvalid_en","float_type","frac_width","exp_width"] ∧
    savedTreeMask.map (fun row => row.2.1) = ["2","1","Fabric","on","off","off","single","0","0"] ∧
    savedTreeMask.map (fun row => row.2.2.1) = [true,true,false,false,true,true,true,true,true] ∧
    savedTreeMask.map (fun row => row.2.2.2.1) = [true,true,true,true,true,true,false,false,false] ∧
    savedTreeMask.map (fun row => row.2.2.2.2) = [false,false,false,false,true,false,true,false,false] := by
  decide

inductive Binding
  | literal (s : String)
  | factor (expr : CoeffText)
  | count (n : Nat)
  | latency (v : Setting)

abbrev Parameters := List (String × Binding)

def sourceTapParameters (x : Scalar) : Parameters :=
  [("mult_latency",.literal "mult_latency"),("add_latency",.literal "add_latency"),
   ("factor",.factor (coeffText true x)),("coeff_bit_width",.literal "coeff_bit_width"),
   ("coeff_bin_pt",.literal "coeff_bin_pt")]

def tapMask (p : SourcePlan) (x : Scalar) : TapMask :=
  ⟨emitted x,p.fields.addLatency,p.fields.multLatency,p.fields.width,p.fields.bp⟩

theorem source_tap_parameter_keys_valid (x : Scalar) :
    sourceUnknownKeys ((sourceTapParameters x).map Prod.fst) sourceTapMaskKeys = [] ∧
    sourceTapMaskKeys = ["factor","add_latency","mult_latency","coeff_bit_width","coeff_bin_pt"] := by
  simp [sourceUnknownKeys,sourceTapParameters,sourceTapMaskKeys]

theorem tap_binding (p : SourcePlan) (x : Scalar) :
    sourceTapParameters x =
      [("mult_latency",.literal "mult_latency"),("add_latency",.literal "add_latency"),
       ("factor",.factor (coeffText true x)),("coeff_bit_width",.literal "coeff_bit_width"),
       ("coeff_bin_pt",.literal "coeff_bin_pt")] ∧
    evaluateFactor (coeffText true x) = some (tapMask p x).factor ∧
    Casper.FirDblTap.maskArgs (tapMask p x) =
      [("factor",.factor (emitted x)),("add_latency",.field p.fields.addLatency),
       ("mult_latency",.field p.fields.multLatency),("coeff_bit_width",.field p.fields.width),
       ("coeff_bin_pt",.field p.fields.bp)] := ⟨rfl,(exact_coefficient x).1,rfl⟩

def treeParameters (p : SourcePlan) : Parameters :=
  [("n_inputs",.count p.laneCount),("csp_latency",.latency p.fields.addLatency),
   ("first_stage_hdl",.literal p.fields.firstStageHDL),("adder_imp",.literal p.fields.adderImplementation)]

def syncParameters : Parameters :=
  [("gui_display_data_type",.literal "Fixed-point"),("arith_type",.literal "Unsigned"),
   ("const",.literal "1"),("n_bits",.literal "1"),("bin_pt",.literal "0"),
   ("explicit_period",.literal "on")]

inductive BlockKind
  | input (port : Nat)
  | output (port : Nat)
  | tap (params : Parameters)
  | tree (params : Parameters)
  | constant (params : Parameters)
  | terminator

structure Block where
  name : String
  kind : BlockKind
  rect : List Nat

structure Wire where
  src : String
  pin : Nat
  dst : String
  slot : Nat

def front (j : Nat) (x : Scalar) : List Block :=
  let i := j+1
  [⟨"real" ++ toString i, .input (2*i-1), [30,i*80,60,15+80*i]⟩,
   ⟨"imag" ++ toString i, .input (2*i), [30,i*80+30,60,45+80*i]⟩,
   ⟨"real_out" ++ toString i, .output (2*i-1), [350,i*80,380,15+80*i]⟩,
   ⟨"imag_out" ++ toString i, .output (2*i), [350,i*80+30,380,45+80*i]⟩,
   ⟨"fir_dbl_tap" ++ toString i, .tap (sourceTapParameters x), [180,i*160-70,230,50+160*i]⟩]

def back (n j : Nat) : List Block :=
  let i := j+1
  let y := n*80
  [⟨"real_back" ++ toString i, .input (2*i-1+2*n), [30,y+i*80,60,y+15+80*i]⟩,
   ⟨"imag_back" ++ toString i, .input (2*i+2*n), [30,y+i*80+30,60,y+45+80*i]⟩,
   ⟨"real_back_out" ++ toString i, .output (2*i-1+2*n), [350,y+i*80,380,y+15+80*i]⟩,
   ⟨"imag_back_out" ++ toString i, .output (2*i+2*n), [350,y+i*80+30,380,y+45+80*i]⟩]

theorem lane_geometry {n : Nat} (j : Fin n) (x : Scalar) :
    let i := j.val+1
    front j.val x =
      [⟨"real" ++ toString i,.input (sourceFrontRealPort j),[30,i*80,60,15+80*i]⟩,
       ⟨"imag" ++ toString i,.input (sourceFrontImagPort j),[30,i*80+30,60,45+80*i]⟩,
       ⟨"real_out" ++ toString i,.output (sourceFrontRealPort j),[350,i*80,380,15+80*i]⟩,
       ⟨"imag_out" ++ toString i,.output (sourceFrontImagPort j),[350,i*80+30,380,45+80*i]⟩,
       ⟨"fir_dbl_tap" ++ toString i,.tap (sourceTapParameters x),[180,i*160-70,230,50+160*i]⟩] ∧
    back n j.val =
      [⟨"real_back" ++ toString i,.input (sourceBackRealPort j),[30,n*80+i*80,60,n*80+15+80*i]⟩,
       ⟨"imag_back" ++ toString i,.input (sourceBackImagPort j),[30,n*80+i*80+30,60,n*80+45+80*i]⟩,
       ⟨"real_back_out" ++ toString i,.output (sourceBackRealPort j),[350,n*80+i*80,380,n*80+15+80*i]⟩,
       ⟨"imag_back_out" ++ toString i,.output (sourceBackImagPort j),[350,n*80+i*80+30,380,n*80+45+80*i]⟩] := by
  have a : sourceFrontRealPort j = 2*(j.val+1)-1 := by unfold sourceFrontRealPort; omega
  have b : sourceFrontImagPort j = 2*(j.val+1) := by unfold sourceFrontImagPort; omega
  have c : sourceBackRealPort j = 2*(j.val+1)-1+2*n := by unfold sourceBackRealPort; omega
  have d : sourceBackImagPort j = 2*(j.val+1)+2*n := by unfold sourceBackImagPort; omega
  simp only [a,b,c,d,front,back,and_self]

def reducers (p : SourcePlan) : List Block :=
  let h := 20*p.laneCount
  [⟨"adder_tree1",.tree (treeParameters p),[500,100,550,100+h]⟩,
   ⟨"adder_tree2",.tree (treeParameters p),[500,200+h,550,200+h+h]⟩,
   ⟨"c1",.constant syncParameters,[450,100,480,110]⟩,
   ⟨"c2",.constant syncParameters,[450,200+h,480,210+h]⟩,
   ⟨"term1",.terminator,[600,100,615,115]⟩,
   ⟨"term2",.terminator,[600,200+h,615,215+h]⟩]

theorem tree_geometry (p : SourcePlan) :
    let n := p.laneCount
    let params : Parameters := [("n_inputs",.count n),("csp_latency",.latency p.fields.addLatency),
      ("first_stage_hdl",.literal p.fields.firstStageHDL),("adder_imp",.literal p.fields.adderImplementation)]
    let sync : Parameters := [("gui_display_data_type",.literal "Fixed-point"),
      ("arith_type",.literal "Unsigned"),("const",.literal "1"),("n_bits",.literal "1"),
      ("bin_pt",.literal "0"),("explicit_period",.literal "on")]
    (treeParameters p).map Prod.fst = source_tree_keys ∧
    reducers p =
      [⟨"adder_tree1",.tree params,[500,100,550,100+20*n]⟩,
       ⟨"adder_tree2",.tree params,[500,200+20*n,550,200+20*n+20*n]⟩,
       ⟨"c1",.constant sync,[450,100,480,110]⟩,
       ⟨"c2",.constant sync,[450,200+20*n,480,210+20*n]⟩,
       ⟨"term1",.terminator,[600,100,615,115]⟩,
       ⟨"term2",.terminator,[600,200+20*n,615,215+20*n]⟩] := ⟨rfl,rfl⟩

def generatedNodes (p : SourcePlan) : List Block :=
  let n := p.laneCount
  if n = 0 then [] else
  p.fields.coeff.values.zipIdx.flatMap (fun e => front e.2 e.1) ++
  (List.range n).flatMap (back n) ++
  [⟨"real_sum",.output (sourceRealSumPort n),[600,10+20*n,630,30+20*n]⟩,
   ⟨"imag_sum",.output (sourceImagSumPort n),[600,110+20*n,630,130+20*n]⟩] ++
  if n > 1 then reducers p else []

def treeWires : List Wire :=
  [⟨"adder_tree1",1,"term1",1⟩,⟨"adder_tree2",1,"term2",1⟩,
   ⟨"c1",1,"adder_tree1",1⟩,⟨"c2",1,"adder_tree2",1⟩,
   ⟨"adder_tree1",2,"real_sum",1⟩,⟨"adder_tree2",2,"imag_sum",1⟩]

def laneWires (n j : Nat) : List Wire :=
  let i := toString (j+1)
  let k := toString (n-j)
  let t := "fir_dbl_tap" ++ i
  [⟨"real" ++ i,1,t,1⟩,⟨"imag" ++ i,1,t,2⟩,
   ⟨"real_back" ++ k,1,t,3⟩,⟨"imag_back" ++ k,1,t,4⟩,
   ⟨t,1,"real_out" ++ i,1⟩,⟨t,2,"imag_out" ++ i,1⟩,
   ⟨t,3,"real_back_out" ++ k,1⟩,⟨t,4,"imag_back_out" ++ k,1⟩] ++
  if n > 1 then [⟨t,5,"adder_tree1",j+2⟩,⟨t,6,"adder_tree2",j+2⟩]
  else [⟨t,5,"real_sum",1⟩,⟨t,6,"imag_sum",1⟩]

def generatedWires (p : SourcePlan) : List Wire :=
  (if p.laneCount > 1 then treeWires else []) ++
    (List.range p.laneCount).flatMap (laneWires p.laneCount)

theorem wiring_contract {n : Nat} (j : Fin n) :
    let i := toString (j.val+1)
    let k := toString ((sourceBackLane j).val+1)
    let t := "fir_dbl_tap" ++ i
    laneWires n j.val =
      [⟨"real" ++ i,1,t,1⟩,⟨"imag" ++ i,1,t,2⟩,
       ⟨"real_back" ++ k,1,t,3⟩,⟨"imag_back" ++ k,1,t,4⟩,
       ⟨t,1,"real_out" ++ i,1⟩,⟨t,2,"imag_out" ++ i,1⟩,
       ⟨t,3,"real_back_out" ++ k,1⟩,⟨t,4,"imag_back_out" ++ k,1⟩,
       ⟨t,5,if n > 1 then "adder_tree1" else "real_sum",if n > 1 then j.val+2 else 1⟩,
       ⟨t,6,if n > 1 then "adder_tree2" else "imag_sum",if n > 1 then j.val+2 else 1⟩] := by
  have e : (sourceBackLane j).val+1 = n-j.val := by
    simp only [sourceBackLane]
    have := j.isLt
    omega
  by_cases h : n > 1 <;> simp [laneWires,h,e]

theorem generated_graph (p : SourcePlan) :
    let n := p.laneCount
    generatedNodes p = (if n = 0 then [] else
      p.fields.coeff.values.zipIdx.flatMap (fun e => front e.2 e.1) ++
      (List.range n).flatMap (back n) ++
      [⟨"real_sum",.output (4*n+1),[600,10+20*n,630,30+20*n]⟩,
       ⟨"imag_sum",.output (4*n+2),[600,110+20*n,630,130+20*n]⟩] ++
      if n > 1 then reducers p else []) ∧
    generatedWires p = (if n > 1 then
      [⟨"adder_tree1",1,"term1",1⟩,⟨"adder_tree2",1,"term2",1⟩,
       ⟨"c1",1,"adder_tree1",1⟩,⟨"c2",1,"adder_tree2",1⟩,
       ⟨"adder_tree1",2,"real_sum",1⟩,⟨"adder_tree2",2,"imag_sum",1⟩] else []) ++
      (List.range n).flatMap (laneWires n) := ⟨rfl,rfl⟩

/-- Both tree handles are probed before either reuse_block call. -/
def stale (names : Option (List String)) : Bool :=
  names.any fun ks => !ks.contains "csp_latency"

def pruneTrees (n : Nat) (left right : Option (List String)) : List String :=
  if n > 1 then
    (if stale left then ["adder_tree1"] else []) ++
    (if stale right then ["adder_tree2"] else [])
  else []

theorem prune_contract (n : Nat) (left right : Option (List String)) :
    pruneTrees n left right =
    if 1 < n then
      (match left with
       | none => []
       | some keys => if "csp_latency" ∈ keys then [] else ["adder_tree1"]) ++
      (match right with
       | none => []
       | some keys => if "csp_latency" ∈ keys then [] else ["adder_tree2"])
    else [] := by
  cases left <;> cases right <;> simp [pruneTrees,stale]

/-- The direct-child search is the same helper used by the accepted tap. -/
def reuseTree (names : Option (List String)) (parent : String)
    (hits : List (String × Nat)) (compatible : Nat → Bool) (force : Bool) :
    Casper.FirDblTap.Reuse :=
  if stale names then .create else Casper.FirDblTap.reuseChild parent hits compatible force

theorem tree_reuse_contract (names : Option (List String)) (parent : String)
    (hits : List (String × Nat)) (compatible : Nat → Bool) (force : Bool) :
    reuseTree names parent hits compatible force =
    if stale names then .create else
    match ((hits.filter (·.1 == parent)).map Prod.snd).eraseDups with
    | [] => .create
    | [id] => if compatible id then .reuse id else if force then .force id else .replace id
    | _ => .multiple := by
  unfold reuseTree Casper.FirDblTap.reuseChild
  split
  · rfl
  generalize ((hits.filter (·.1 == parent)).map Prod.snd).eraseDups = ids
  cases ids with
  | nil => rfl
  | cons _ xs => cases xs <;> rfl

/-- Child callbacks can be skipped for retained blocks. A fresh drawing gets
the library seed. A parent cache miss never implies a child cache miss. -/
def childTap (p : SourcePlan) (x : Scalar) (hash : Casper.FirDblTap.HashFn)
    (seed : Casper.FirDblTap.Saved) (old : Option Casper.FirDblTap.Saved) (invoke : Bool)
    (r : Casper.FirDblTap.Resolution) (ctx : Casper.FirDblTap.Context) :
    Option Casper.FirDblTap.Action × Casper.FirDblTap.Saved :=
  let s := old.getD seed
  if old.isSome && !invoke then (none,s) else
    let out := Casper.FirDblTap.runTap hash s (tapMask p x) r ctx
    (some out.1,out.2)

theorem child_tap_contract (p : SourcePlan) (x : Scalar) (hash : Casper.FirDblTap.HashFn)
    (seed s : Casper.FirDblTap.Saved) (invoke : Bool) (r : Casper.FirDblTap.Resolution)
    (ctx : Casper.FirDblTap.Context) :
    let run := fun state => Prod.map some id (Casper.FirDblTap.runTap hash state
      ⟨emitted x,p.fields.addLatency,p.fields.multLatency,p.fields.width,p.fields.bp⟩ r ctx)
    childTap p x hash seed none invoke r ctx = run seed ∧
    childTap p x hash seed (some s) false r ctx = (none,s) ∧
    childTap p x hash seed (some s) true r ctx = run s := ⟨rfl,rfl,rfl⟩

/-- Fixed-point tree with DV off. The callback order differs from XML order
and from the initializer defaults. Numeric/literal values denote evaluated fields. -/
def treeDefaults : Arguments :=
  [("n_inputs",.field ⟨"double",some 3,""⟩),("csp_latency",.field ⟨"double",some 1,""⟩),
   ("first_stage_hdl",.literal "off"),("adder_imp",.literal "Fabric"),("dvalid_en",.literal "off"),
   ("floating_point",.literal "off"),("float_type",.literal "single"),
   ("exp_width",.field ⟨"double",some 8,""⟩),("frac_width",.field ⟨"double",some 24,""⟩)]

def treeKey (p : SourcePlan) (latency : Int) (dv fp ft exp frac : Setting) : Key :=
  [("defaults",.defaults treeDefaults),("adder_tree_draw_version",.version 5),("draw_version",.version 3),
   ("n_inputs",.raw (.field ⟨"double",some p.laneCount,""⟩)),
   ("csp_latency",.raw (.field ⟨"double",some latency,""⟩)),
   ("adder_imp",.raw (.literal p.fields.adderImplementation)),("dvalid_en",.raw (.field dv)),
   ("floating_point",.raw (.field fp)),("float_type",.raw (.field ft)),
   ("exp_width",.raw (.field exp)),("frac_width",.raw (.field frac)),
   ("first_stage_hdl",.raw (.literal p.fields.firstStageHDL))]

theorem tree_key_contract (p : SourcePlan) (latency : Int) (dv fp ft exp frac : Setting) :
    treeKey p latency dv fp ft exp frac =
    [("defaults",.defaults
       [("n_inputs",.field ⟨"double",some 3,""⟩),("csp_latency",.field ⟨"double",some 1,""⟩),
        ("first_stage_hdl",.literal "off"),("adder_imp",.literal "Fabric"),
        ("dvalid_en",.literal "off"),("floating_point",.literal "off"),("float_type",.literal "single"),
        ("exp_width",.field ⟨"double",some 8,""⟩),("frac_width",.field ⟨"double",some 24,""⟩)]),
     ("adder_tree_draw_version",.version 5),("draw_version",.version 3),
     ("n_inputs",.raw (.field ⟨"double",some p.laneCount,""⟩)),
     ("csp_latency",.raw (.field ⟨"double",some latency,""⟩)),
     ("adder_imp",.raw (.literal p.fields.adderImplementation)),("dvalid_en",.raw (.field dv)),
     ("floating_point",.raw (.field fp)),("float_type",.raw (.field ft)),
     ("exp_width",.raw (.field exp)),("frac_width",.raw (.field frac)),
     ("first_stage_hdl",.raw (.literal p.fields.firstStageHDL))] := rfl

inductive TreeAction | retained | invalidCount | invalidLatency | cached | redraw

def childTree (n : Nat) (latency : Option Int) (invoke : Bool) (s : Option Saved)
    (hash : HashFn) (key : Key) : TreeAction :=
  if s.isSome && !invoke then .retained
  else if n = 0 ∨ n > 9007199254740992 then .invalidCount
  else if !latency.any (fun t => 0 ≤ t && t ≤ 9007199254740992) then .invalidLatency
  else if s.any (fun old => old.version == some 3 && old.state == some (hash key) &&
      old.snapshot == some key) then .cached else .redraw

theorem child_tree_contract (n : Nat) (latency : Option Int) (invoke : Bool) (s : Option Saved)
    (hash : HashFn) (key : Key) :
    childTree n latency invoke s hash key =
    if s ≠ none ∧ invoke = false then .retained
    else if n = 0 ∨ 2^53 < n then .invalidCount
    else match latency with
    | none => .invalidLatency
    | some t =>
      if t < 0 ∨ 2^53 < t then .invalidLatency else
      match s with
      | none => .redraw
      | some old => if old.version = some 3 ∧ old.state = some (hash key) ∧
          old.snapshot = some key then .cached else .redraw := by
  cases s <;> cases invoke <;> cases latency <;>
    simp [childTree, and_assoc, Int.not_le]

/-- One stage in the fixed tree, numbered from one. A missing second driver
is a retimed delay, including when the requested latency is zero. -/
structure Cell where
  name : String
  left : String
  right : Option String
  latency : Nat
  rect : List Nat
  hdl : String
  hardware : String

def stageCell (p : SourcePlan) (stage offset latency : Nat) (prev : List String) (j : Nat) : Cell :=
  let add := j < prev.length / 2
  let f := p.fields.adderImplementation
  let hdl := if stage = 1 then (if f = "on" then "on" else p.fields.firstStageHDL)
             else if f = "Behavioral" then "on" else "off"
  ⟨(if add then "addr" else "dly") ++ toString (offset+j+1), prev[2*j]?.getD "",
   if add then prev[2*j+1]? else none, latency,
   [30+stage*100,(j+1)*80-40,70+stage*100,(j+1)*80+20],
   if add then hdl else "", if add then (if f = "Behavioral" then "Fabric" else f) else ""⟩

theorem stage_cell_contract (p : SourcePlan) (stage offset latency : Nat) (prev : List String)
    (j : Nat) :
    let f := p.fields.adderImplementation
    let rect := [30+stage*100,(j+1)*80-40,70+stage*100,(j+1)*80+20]
    stageCell p stage offset latency prev j =
    if 2*j+1 < prev.length then
      ⟨"addr" ++ toString (offset+j+1),prev[2*j]?.getD "",prev[2*j+1]?,latency,rect,
       if stage = 1 then (if f = "on" then "on" else p.fields.firstStageHDL)
       else if f = "Behavioral" then "on" else "off", if f = "Behavioral" then "Fabric" else f⟩
    else ⟨"dly" ++ toString (offset+j+1),prev[2*j]?.getD "",none,latency,rect,"",""⟩ := by
  have e : j < prev.length / 2 ↔ 2*j+1 < prev.length := by omega
  by_cases h : 2*j+1 < prev.length <;> simp [stageCell,e,h]

def levels (p : SourcePlan) (latency : Nat) : Nat → Nat → Nat → List String → List Cell
  | 0, _, _, _ => []
  | k+1, stage, offset, prev =>
    let row := (List.range (prev.length / 2 + prev.length % 2)).map
      (stageCell p stage offset latency prev)
    row ++ levels p latency k (stage+1) (offset+row.length) (row.map Cell.name)

theorem level_contract (p : SourcePlan) (latency k stage offset : Nat) (prev : List String) :
    let row := (List.range ((prev.length+1)/2)).map (stageCell p stage offset latency prev)
    levels p latency 0 stage offset prev = [] ∧
    levels p latency (k+1) stage offset prev =
      row ++ levels p latency k (stage+1) (offset+row.length) (row.map Cell.name) := by
  have e : prev.length / 2 + prev.length % 2 = (prev.length + 1)/2 := by omega
  simp only [levels,e,and_self]

def depth (n : Nat) : Nat := if n ≤ 1 then 0 else (n-1).log2 + 1

structure TreeGraph where
  inputs : List String
  cells : List Cell
  syncDelay : Option Nat
  sync : List Wire
  output : Wire

def fixedTree (p : SourcePlan) (latency : Nat) : TreeGraph :=
  let data := (List.range p.laneCount).map fun i => "din" ++ toString (i+1)
  let d := depth p.laneCount
  let row := levels p latency d 1 0 data
  let total := d*latency
  ⟨"sync"::data, row, if total = 0 then none else some total,
   if total = 0 then [⟨"sync",1,"sync_out",1⟩]
   else [⟨"sync",1,"sync_delay",1⟩,⟨"sync_delay",1,"sync_out",1⟩],
   ⟨(row.getLast?.map Cell.name).getD "din1",1,"dout",1⟩⟩

theorem fixed_tree_contract (p : SourcePlan) (latency : Nat) :
    let d := if p.laneCount ≤ 1 then 0 else (p.laneCount-1).log2 + 1
    let data := (List.range p.laneCount).map fun i => "din" ++ toString (i+1)
    let cells := levels p latency d 1 0 data
    fixedTree p latency =
      ⟨"sync"::data,cells,if d*latency = 0 then none else some (d*latency),
       if d*latency = 0 then [⟨"sync",1,"sync_out",1⟩]
       else [⟨"sync",1,"sync_delay",1⟩,⟨"sync_delay",1,"sync_out",1⟩],
       ⟨(cells.getLast?.map Cell.name).getD "din1",1,"dout",1⟩⟩ := rfl

inductive Action
  | stop (reason : SourceResult)
  | interrupted (reason : Fault)
  | cleared
  | drawn (obsolete : List String) (nodes : List Block) (wires : List Wire)

abbrev Outcome := Action × Saved

def redraw (c : SourceControl) (xs : Arguments) (a : SourceArgs)
    (left right : Option (List String)) (plan : Option SourcePlan) : Outcome :=
  let final := saveColumn c.hash c.library xs a
  let done : Outcome := match plan with
    | none => (.cleared,final)
    | some p => (.drawn (pruneTrees p.laneCount left right) (generatedNodes p) (generatedWires p),final)
  match c.fault with
  | .beforeExpiry => (.interrupted c.fault,c.saved)
  | .none => done
  | .children | .wiring => if plan.isNone then done else (.interrupted c.fault,expire c.saved)
  | _ => (.interrupted c.fault,expire c.saved)

def runColumn (c : SourceControl) (xs : Arguments) (left right : Option (List String)) : Outcome :=
  match parse xs, sourceDispatch c xs with
  | some a, .emptyGraph => redraw c xs a left right none
  | some a, .graphPlan p => redraw c xs a left right (some p)
  | _, reason => (.stop reason,c.saved)

theorem redraw_contract (c : SourceControl) (xs : Arguments) (a : SourceArgs)
    (left right : Option (List String)) (plan : Option SourcePlan) :
    redraw c xs a left right plan =
    if c.fault = .beforeExpiry then (.interrupted .beforeExpiry,c.saved)
    else if c.fault = .none ∨ (plan = none ∧ (c.fault = .children ∨ c.fault = .wiring)) then
      match plan with
      | none => (.cleared,saveColumn c.hash c.library xs a)
      | some p => (.drawn (pruneTrees p.laneCount left right) (generatedNodes p) (generatedWires p),
          saveColumn c.hash c.library xs a)
    else (.interrupted c.fault,expire c.saved) := by
  cases c with
  | mk _ _ _ _ _ fault => cases fault <;> cases plan <;> rfl

theorem run_contract (c : SourceControl) (xs : Arguments) (left right : Option (List String)) :
    runColumn c xs left right =
    match sourceDispatch c xs, parse xs with
    | .emptyGraph, some a => redraw c xs a left right none
    | .graphPlan p, some a => redraw c xs a left right (some p)
    | reason, _ => (.stop reason,c.saved) := by
  unfold runColumn
  cases parse xs <;> cases sourceDispatch c xs <;> rfl

theorem draw_on_miss (c : SourceControl) (xs : Arguments) (a : SourceArgs)
    (left right : Option (List String)) (p : SourcePlan)
    (hm : c.maskType = "fir_dbl_col") (pa : parse xs = some a)
    (h : sourceResolve a = .graphPlan p) (ev : c.evaluation = .ok)
    (miss : cacheHit c.hash c.saved xs a = false) (ok : c.fault = .none) :
    runColumn c xs left right =
      (.drawn (pruneTrees p.laneCount left right) (generatedNodes p) (generatedWires p),
       saveColumn c.hash c.library xs a) ∧ sourceTapPortCounts p = (4,6) := by
  refine ⟨?_,planned_taps_have_ports a p h⟩
  simp [runColumn,sourceDispatch,hm,pa,h,checkedReuse,ev,miss,redraw,ok]

end Casper.FirDblCol
