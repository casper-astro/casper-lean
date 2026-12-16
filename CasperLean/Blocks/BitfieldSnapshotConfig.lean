import CasperLean.Blocks.SnapshotFamilyConfig

/-!
# Bitfield snapshot: resolved mask validation and generated structure

The exact catalog identity is `casper_library_scopes/bitfield_snapshot`; its
initializer is `casper_library/bitsnap_init.m`, not a same-named initializer.
Sources are pinned at `399af2dbf3766648359443b6389f79f72bb1368b`.

`RawFields` contains already evaluated integer vectors. MATLAB expression
evaluation, noninteger/NaN/complex values, and Simulink name resolution are
external boundaries. Negative integers remain represented. `sourceResolution`
records the actual maskcheck order; `vendorIssue` is a separate typed-model
domain diagnostic and does not invent source validation.

Port requests preserve the distinction between explicit ordinals, the arm
port's implicit allocation, and circ's queried final input count. Existing
block history and Simulink port insertion/renumbering are not assumed away.
-/

namespace Casper.Blocks.BitfieldSnapshot

structure RawFields where
  names : List String := []
  widths : List Int := []
  bps : List Int := []
  types : List Int := []
  deriving DecidableEq, Repr

def primaryMaskDefaults : RawFields :=
  { names := ["a", "b"], widths := [16, 1], bps := [14, 0], types := [0, 2] }

def extraMaskDefaults : RawFields :=
  { names := ["c", "d"], widths := [30, 2], bps := [0, 0], types := [0, 0] }

/-- The wrapper reads its mask, with no general initializer fallback defaults. -/
structure RawConfig where
  snapshot : SnapshotFamily.RawConfig := SnapshotFamily.libraryMaskDefaults
  delay : Int := 2
  legacy : Bool := false
  libraryContext : Bool := false
  primary : RawFields := primaryMaskDefaults
  extra : RawFields := extraMaskDefaults
  showFormat : Bool := true
  deriving DecidableEq, Repr

def maskDefaults : RawConfig := {}

/-- The legacy catch disables both external controls; outputs are always off. -/
def childRaw (c : RawConfig) : SnapshotFamily.RawConfig :=
  { c.snapshot with
    extArm := !c.legacy && c.snapshot.extArm
    extCirc := !c.legacy && c.snapshot.extCirc
    circap := c.snapshot.circap || (!c.legacy && c.snapshot.extCirc)
    provideOutputs := false }

/-- Nonpositive wrapper delay bypasses pipeline construction, including negatives. -/
def effectiveDelay (c : RawConfig) : Nat :=
  if c.delay > 0 then c.delay.toNat else 0

/-- Callback side effect; unknown storage strings leave the width unchanged. -/
def storageCallback (c : RawConfig) : RawConfig :=
  if c.snapshot.storage == "dram" then
    { c with snapshot := { c.snapshot with dataWidth := 64 } }
  else c

def scalarOrLength (n : Nat) (xs : List Int) : Bool :=
  xs.length == 1 || xs.length == n

/-- Singleton broadcast also applies to zero names, producing an empty vector. -/
def normalize (n : Nat) (xs : List Int) : List Int :=
  if xs.length = 1 then List.replicate n (xs.headD 0) else xs

structure Fields where
  names : List String
  widths : List Int
  bps : List Int
  types : List Int
  deriving DecidableEq, Repr

def normalized (f : RawFields) : Fields :=
  { names := f.names
    widths := normalize f.names.length f.widths
    bps := normalize f.names.length f.bps
    types := normalize f.names.length f.types }

def fieldWidth (f : Fields) : Int := f.widths.foldr (· + ·) 0

def firstBadType : List Int → Option Int
  | [] => none
  | t :: ts => if t < 0 ∨ 2 < t then some t else firstBadType ts

inductive FieldError where
  | emptyFields
  | nonpositiveWidth (value : Int)
  | booleanWidth (value : Int)
  | duplicateNames
  | widthLength
  | typeLength
  | binaryPointLength
  | arithmeticType (value : Int)
  | tooWide (actual limit : Int)
  deriving DecidableEq, Repr

/-- The fixed helper validates each resolved integer width before the total. -/
def firstWidthIssue : List Int → List Int → Option FieldError
  | w :: ws, t :: ts =>
      if w ≤ 0 then some (.nonpositiveWidth w)
      else if t = 2 ∧ w ≠ 1 then some (.booleanWidth w)
      else firstWidthIssue ws ts
  | _, _ => none

def checkNormalized (limit : Int) (f : Fields) : Except FieldError Fields :=
  match firstBadType f.types with
  | some t => .error (.arithmeticType t)
  | none => match firstWidthIssue f.widths f.types with
    | some e => .error e
    | none => if fieldWidth f > limit then .error (.tooWide (fieldWidth f) limit)
      else .ok f

/-- Snapshot groups reject empty names before vector evaluation and broadcasting. -/
def checkFields (limit : Int) (f : RawFields) : Except FieldError Fields :=
  if f.names.isEmpty then .error .emptyFields
  else if !(scalarOrLength f.names.length f.widths) then .error .widthLength
  else if !(scalarOrLength f.names.length f.types) then .error .typeLength
  else if !(scalarOrLength f.names.length f.bps) then .error .binaryPointLength
  else checkNormalized limit (normalized f)

/-- bitsnap_init validates generated names after the shared mask checker. -/
def checkNamedFields (limit : Int) (f : RawFields) : Except FieldError Fields :=
  match checkFields limit f with
  | .error e => .error e
  | .ok fields => if fields.names.Nodup then .ok fields else .error .duplicateNames

inductive FieldGroup where
  | primary
  | extra
  deriving DecidableEq, Repr

inductive Resolution where
  | libraryNoop
  | dramUnsupported
  | sourceError (group : FieldGroup) (error : FieldError)
  | resolved (primary : Fields) (extra : Option Fields)
  deriving DecidableEq, Repr

def resolveExtra (c : RawConfig) (primary : Fields) : Resolution :=
  if c.snapshot.value then
    match checkNamedFields 32 c.extra with
    | .error e => .sourceError .extra e
    | .ok extra => .resolved primary (some extra)
  else .resolved primary none

/-- Library early return, primary checking, then conditional extra checking. -/
def sourceResolution (c : RawConfig) : Resolution :=
  if c.libraryContext then .libraryNoop
  else if SnapshotFamily.isDram c.snapshot then .dramUnsupported
  else match checkNamedFields c.snapshot.dataWidth c.primary with
    | .error e => .sourceError .primary e
    | .ok primary => resolveExtra c primary

inductive VendorIssue where
  | emptyFields
  | duplicateNames
  | nonpositiveWidth
  | booleanFormat
  deriving DecidableEq, Repr

def badBooleanFormat : List Int → List Int → List Int → Bool
  | w :: ws, b :: bs, t :: ts =>
      (t == 2 && (w != 1 || b != 0)) || badBooleanFormat ws bs ts
  | _, _, _ => false

/-- Typed realizability, separate from source errors. Arbitrary integer bps remain. -/
def vendorIssue (f : Fields) : Option VendorIssue :=
  if f.names.isEmpty then some .emptyFields
  else if !decide f.names.Nodup then some .duplicateNames
  else if f.widths.any (fun w => decide (w ≤ 0)) then some .nonpositiveWidth
  else if badBooleanFormat f.widths f.bps f.types then some .booleanFormat
  else none

inductive PortIndexRequest where
  | explicit (index : Nat)
  | implicit
  | observedInputCount
  deriving DecidableEq, Repr

structure PortRequest where
  name : String
  index : PortIndexRequest
  deriving DecidableEq, Repr

def numberedPorts (stem : String) : List String → Nat → List PortRequest
  | [], _ => []
  | name :: names, start =>
      { name := stem ++ name, index := .explicit start } ::
        numberedPorts stem names (start + 1)

def boolNat (b : Bool) : Nat := if b then 1 else 0

def wrapperCircular (c : RawConfig) : Bool := (childRaw c).circap

def controlRequests (c : RawConfig) : List PortRequest :=
  [{name := "we", index := .explicit (c.primary.names.length + 1)},
   {name := "trig", index := .explicit (c.primary.names.length + 2)}] ++
  (if wrapperCircular c then
    [{name := "stop", index := .explicit (c.primary.names.length + 3)}] else [])

def extraRequests (c : RawConfig) : List PortRequest :=
  if c.snapshot.value then numberedPorts "extra_" c.extra.names
    (c.primary.names.length + 3 + boolNat (wrapperCircular c))
  else []

def externalRequests (c : RawConfig) : List PortRequest :=
  (if (childRaw c).extArm then [{name := "arm", index := .implicit}] else []) ++
  (if (childRaw c).extCirc then
    [{name := "circ", index := .observedInputCount}] else [])

/-- Source creation order; arm allocation and circ queried count stay explicit. -/
def inputRequests (c : RawConfig) : List PortRequest :=
  numberedPorts "in_" c.primary.names 1 ++ controlRequests c ++
    extraRequests c ++ externalRequests c

structure ChildRoute where
  signal : String
  port : Nat
  latency : Nat
  deriving DecidableEq, Repr

def dataRoutes (c : RawConfig) : List ChildRoute :=
  [{signal := "packed_primary", port := 1, latency := effectiveDelay c},
   {signal := "we", port := 2, latency := effectiveDelay c},
   {signal := "trig", port := 3, latency := effectiveDelay c}] ++
  (if wrapperCircular c then
    [{signal := "stop", port := 4, latency := effectiveDelay c}] else []) ++
  (if c.snapshot.value then
    [{signal := "packed_extra", port := 4 + boolNat (wrapperCircular c),
      latency := effectiveDelay c}] else [])

def externalRoutes (c : RawConfig) : List ChildRoute :=
  (if (childRaw c).extArm then
    [{signal := "arm", port := 4 + boolNat (wrapperCircular c) + boolNat c.snapshot.value,
      latency := 0}] else []) ++
  (if (childRaw c).extCirc then
    [{signal := "circ", port := 4 + boolNat (wrapperCircular c) +
      boolNat c.snapshot.value + boolNat (childRaw c).extArm, latency := 0}] else [])

structure Plan where
  raw : RawConfig
  resolution : Resolution
  child : SnapshotFamily.Plan
  inputs : List PortRequest
  routes : List ChildRoute
  output : String
  outputChildPort : Nat
  extraCastWidth : Nat
  extraCastLatency : Nat
  deriving DecidableEq, Repr

/-- A plan is diagnostic even for library-noop, source-error, or vendor-invalid inputs. -/
def plan (c : RawConfig) : Plan :=
  { raw := c, resolution := sourceResolution c,
    child := SnapshotFamily.plan (childRaw c), inputs := inputRequests c,
    routes := dataRoutes c ++ externalRoutes c,
    output := "arm_out", outputChildPort :=
      ((SnapshotFamily.outputRequests (childRaw c)).find? (fun p => p.name == "arm_out")).map
        SnapshotFamily.PortRequest.index |>.getD 0,
    extraCastWidth := 32, extraCastLatency := 0 }

/-- A stored default block has a stale extra Convert latency of one clock. -/
def storedExtraCastLatency : Nat := 1

/-- Regeneration explicitly writes this value in bitsnap_init.m:250. -/
def regeneratedExtraCastLatency : Nat := 0

theorem normalized_singleton (n : Nat) (v : Int) :
    normalize n [v] = List.replicate n v := by simp [normalize]

theorem normalized_length (n : Nat) (xs : List Int)
    (h : scalarOrLength n xs = true) : (normalize n xs).length = n := by
  simp [scalarOrLength] at h
  unfold normalize
  split <;> simp_all

theorem firstBadType_none_iff (ts : List Int) :
    firstBadType ts = none ↔ ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 2 := by
  induction ts with
  | nil => simp [firstBadType]
  | cons t ts ih =>
    by_cases h : t < 0 ∨ 2 < t
    · have hbad : ¬ (0 ≤ t ∧ t ≤ 2) := by omega
      simp [firstBadType, h, hbad]
    · have hgood : 0 ≤ t ∧ t ≤ 2 := by omega
      simp [firstBadType, h, ih, hgood]

theorem empty_fields_rejected (limit : Int) (f : RawFields) (h : f.names = []) :
    checkFields limit f = .error .emptyFields := by simp [checkFields, h]

/-- Width length failure wins after the new nonempty-name guard. -/
theorem width_error_priority (limit : Int) (f : RawFields)
    (hn : f.names.isEmpty = false)
    (h : scalarOrLength f.names.length f.widths = false) :
    checkFields limit f = .error .widthLength := by simp [checkFields, hn, h]

theorem type_error_priority (limit : Int) (f : RawFields)
    (hn : f.names.isEmpty = false)
    (hw : scalarOrLength f.names.length f.widths = true)
    (ht : scalarOrLength f.names.length f.types = false) :
    checkFields limit f = .error .typeLength := by simp [checkFields, hn, hw, ht]

theorem binary_point_error_priority (limit : Int) (f : RawFields)
    (hn : f.names.isEmpty = false)
    (hw : scalarOrLength f.names.length f.widths = true)
    (ht : scalarOrLength f.names.length f.types = true)
    (hb : scalarOrLength f.names.length f.bps = false) :
    checkFields limit f = .error .binaryPointLength := by simp [checkFields, hn, hw, ht, hb]

theorem check_fields_success (limit : Int) (f : RawFields)
    (hn : f.names.isEmpty = false)
    (hw : scalarOrLength f.names.length f.widths = true)
    (ht : scalarOrLength f.names.length f.types = true)
    (hb : scalarOrLength f.names.length f.bps = true)
    (hr : firstBadType (normalized f).types = none)
    (hi : firstWidthIssue (normalized f).widths (normalized f).types = none)
    (hs : fieldWidth (normalized f) ≤ limit) :
    checkFields limit f = .ok (normalized f) := by
  have hle : ¬ fieldWidth (normalized f) > limit := by omega
  simp [checkFields, hn, hw, ht, hb, checkNormalized, hr, hi, hle]

theorem check_normalized_bound (limit : Int) (input f : Fields)
    (h : checkNormalized limit input = .ok f) : fieldWidth f ≤ limit := by
  unfold checkNormalized at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · injection h with hf
        rw [← hf]
        omega

theorem check_fields_bound (limit : Int) (raw : RawFields) (f : Fields)
    (h : checkFields limit raw = .ok f) : fieldWidth f ≤ limit := by
  unfold checkFields at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact check_normalized_bound limit (normalized raw) f h

theorem check_named_fields_properties (limit : Int) (raw : RawFields) (f : Fields)
    (h : checkNamedFields limit raw = .ok f) :
    fieldWidth f ≤ limit ∧ f.names.Nodup := by
  unfold checkNamedFields at h
  cases hc : checkFields limit raw with
  | error e => simp [hc] at h
  | ok fields =>
    simp only [hc] at h
    split at h
    · injection h with hf
      subst f
      exact ⟨check_fields_bound limit raw fields hc, by assumption⟩
    · cases h

theorem resolution_primary_bound (c : RawConfig) (p : Fields) (e : Option Fields)
    (h : sourceResolution c = .resolved p e) : fieldWidth p ≤ c.snapshot.dataWidth := by
  unfold sourceResolution at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hp : checkNamedFields c.snapshot.dataWidth c.primary with
      | error err => simp [hp] at h
      | ok fields =>
        simp only [hp] at h
        have hb := (check_named_fields_properties c.snapshot.dataWidth c.primary fields hp).1
        unfold resolveExtra at h
        split at h
        · cases he : checkNamedFields 32 c.extra with
          | error err => simp [he] at h
          | ok extra =>
            simp only [he] at h
            injection h with hf hExtra
            rw [← hf]
            exact hb
        · injection h with hf hExtra
          rw [← hf]
          exact hb

theorem resolution_extra_bound (c : RawConfig) (p e : Fields)
    (h : sourceResolution c = .resolved p (some e)) : fieldWidth e ≤ 32 := by
  unfold sourceResolution at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hp : checkNamedFields c.snapshot.dataWidth c.primary with
      | error err => simp [hp] at h
      | ok fields =>
        simp only [hp] at h
        unfold resolveExtra at h
        split at h
        · cases he : checkNamedFields 32 c.extra with
          | error err => simp [he] at h
          | ok extra =>
            simp only [he] at h
            injection h with hf hExtra
            injection hExtra with heq
            rw [← heq]
            exact (check_named_fields_properties 32 c.extra extra he).1
        · injection h with hf hExtra
          cases hExtra

theorem primary_error_priority (c : RawConfig) (e : FieldError)
    (hl : c.libraryContext = false) (hd : SnapshotFamily.isDram c.snapshot = false)
    (hp : checkNamedFields c.snapshot.dataWidth c.primary = .error e) :
    sourceResolution c = .sourceError .primary e := by simp [sourceResolution, hl, hd, hp]

theorem extra_disabled_skips_validation (c : RawConfig) (f : Fields)
    (h : c.snapshot.value = false) : resolveExtra c f = .resolved f none := by simp [resolveExtra, h]

theorem library_early_return (c : RawConfig) (h : c.libraryContext = true) :
    sourceResolution c = .libraryNoop := by simp [sourceResolution, h]

theorem source_dram_rejected (c : RawConfig) (hl : c.libraryContext = false)
    (hd : SnapshotFamily.isDram c.snapshot = true) :
    sourceResolution c = .dramUnsupported := by simp [sourceResolution, hl, hd]

theorem resolved_not_dram (c : RawConfig) (p : Fields) (e : Option Fields)
    (h : sourceResolution c = .resolved p e) : SnapshotFamily.isDram c.snapshot = false := by
  cases hl : c.libraryContext <;> cases hd : SnapshotFamily.isDram c.snapshot <;>
    simp_all [sourceResolution]

theorem configurations_exhaustive (c : RawConfig) :
    sourceResolution c = .libraryNoop ∨ sourceResolution c = .dramUnsupported ∨
    (∃ e, sourceResolution c = .sourceError .primary e) ∨
    (∃ e, sourceResolution c = .sourceError .extra e) ∨
    (∃ p e, sourceResolution c = .resolved p e) := by
  cases h : sourceResolution c with
  | libraryNoop => exact Or.inl rfl
  | dramUnsupported => exact Or.inr (Or.inl rfl)
  | sourceError group error =>
    cases group with
    | primary => exact Or.inr (Or.inr (Or.inl ⟨error, rfl⟩))
    | extra => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨error, rfl⟩)))
  | resolved primary extra => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨primary, extra, rfl⟩)))

theorem child_outputs_forced_off (c : RawConfig) :
    (childRaw c).provideOutputs = false := rfl

theorem legacy_disables_external_controls (c : RawConfig) (h : c.legacy = true) :
    (childRaw c).extArm = false ∧ (childRaw c).extCirc = false ∧
      (childRaw c).circap = c.snapshot.circap := by simp [childRaw, h]

theorem external_circular_forces_stop (c : RawConfig)
    (hl : c.legacy = false) (hc : c.snapshot.extCirc = true) :
    wrapperCircular c = true := by simp [wrapperCircular, childRaw, hl, hc]

theorem negative_delay_bypasses (c : RawConfig) (h : c.delay ≤ 0) :
    effectiveDelay c = 0 := by
  have hn : ¬ 0 < c.delay := by omega
  simp [effectiveDelay, hn]

theorem positive_delay_exact (c : RawConfig) (h : 0 < c.delay) :
    effectiveDelay c = c.delay.toNat := by simp [effectiveDelay, h]

theorem numbered_ports_length (stem : String) (names : List String) (start : Nat) :
    (numberedPorts stem names start).length = names.length := by
  induction names generalizing start with
  | nil => rfl
  | cons name names ih => simp [numberedPorts, ih]

theorem planner_child_closed (c : RawConfig) :
    SnapshotFamily.PlanContract (childRaw c) (plan c).child :=
  SnapshotFamily.plan_contract (childRaw c)

theorem planner_public_interface (c : RawConfig) :
    (plan c).output = "arm_out" ∧ (plan c).outputChildPort = 1 ∧
    (plan c).child.hasOutputs = false ∧ (plan c).extraCastWidth = 32 ∧
    (plan c).extraCastLatency = 0 := by simp [plan, SnapshotFamily.plan, childRaw, SnapshotFamily.outputRequests]

theorem planner_retains_raw (c : RawConfig) : (plan c).raw = c := rfl

theorem dram_callback_width (c : RawConfig) (h : c.snapshot.storage = "dram") :
    (storageCallback c).snapshot.dataWidth = 64 := by simp [storageCallback, h]

theorem stored_extra_latency_discrepancy :
    storedExtraCastLatency = regeneratedExtraCastLatency + 1 := rfl

theorem stored_extra_lags (delay : Nat) :
    delay + storedExtraCastLatency = (delay + regeneratedExtraCastLatency) + 1 := by
  simp [storedExtraCastLatency, regeneratedExtraCastLatency]

theorem default_field_witness :
    checkFields 32 primaryMaskDefaults = .ok (normalized primaryMaskDefaults) ∧
    checkFields 32 extraMaskDefaults = .ok (normalized extraMaskDefaults) ∧
    vendorIssue (normalized primaryMaskDefaults) = none ∧
    vendorIssue (normalized extraMaskDefaults) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every positive represented width and every integer binary point has an unsigned case. -/
theorem singleton_field_witness (width bp : Int) (hw : 0 < width) :
    checkFields width { names := ["sample"], widths := [width], bps := [bp], types := [0] } =
      .ok { names := ["sample"], widths := [width], bps := [bp], types := [0] } ∧
    vendorIssue { names := ["sample"], widths := [width], bps := [bp], types := [0] } = none := by
  have hn : ¬ width ≤ 0 := by omega
  simp [checkFields, scalarOrLength, checkNormalized, normalized, normalize,
    firstBadType, firstWidthIssue, fieldWidth, vendorIssue, badBooleanFormat, hn]

theorem firstBadType_zeros (n : Nat) :
    firstBadType (List.replicate n 0) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, firstBadType, ih]

theorem one_bit_field_sum (n : Nat) :
    (List.replicate n (1 : Int)).foldr (· + ·) 0 = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, Int.add_comm]

theorem firstWidthIssue_ones (n : Nat) :
    firstWidthIssue (List.replicate n 1) (List.replicate n 0) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, firstWidthIssue, ih]

/-- Every nonempty, distinct-name scalar-broadcast family passes actual name validation. -/
theorem arbitrary_distinct_field_count_witness (names : List String)
    (hn : names ≠ []) (hd : names.Nodup) :
    checkNamedFields (names.length : Int)
      { names := names, widths := [1], bps := [0], types := [0] } =
      .ok (normalized { names := names, widths := [1], bps := [0], types := [0] }) := by
  have he : names.isEmpty = false := by cases names <;> simp_all
  have hc : checkFields (names.length : Int)
      { names := names, widths := [1], bps := [0], types := [0] } =
      .ok (normalized { names := names, widths := [1], bps := [0], types := [0] }) := by
    apply check_fields_success
    · exact he
    · simp [scalarOrLength]
    · simp [scalarOrLength]
    · simp [scalarOrLength]
    · simp [normalized, normalize, firstBadType_zeros]
    · simp [normalized, normalize, firstWidthIssue_ones]
    · simp [fieldWidth, normalized, normalize, one_bit_field_sum]
  simp [checkNamedFields, hc, normalized, hd]

theorem one_bit_fields_positive (n : Nat) :
    (List.replicate n (1 : Int)).any (fun w => decide (w ≤ 0)) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem unsigned_fields_have_no_boolean_fault (n : Nat) :
    badBooleanFormat (List.replicate n 1) (List.replicate n 0)
      (List.replicate n 0) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, badBooleanFormat, ih]

/-- Nonempty distinct names give a typed field layout for every positive size. -/
theorem arbitrary_field_count_typed (names : List String)
    (hn : names ≠ []) (hd : names.Nodup) :
    vendorIssue (normalized
      { names := names, widths := [1], bps := [0], types := [0] }) = none := by
  have he : names.isEmpty = false := by cases names <;> simp_all
  simp [vendorIssue, normalized, normalize, he, hd,
    unsigned_fields_have_no_boolean_fault]

/-- All snapshot and enabled extra groups reject an empty field list. -/
theorem empty_fields_are_rejected :
    checkFields 32 ({} : RawFields) = .error .emptyFields := rfl

theorem negative_width_is_source_rejection :
    checkFields 32 { names := ["x"], widths := [-1], bps := [0], types := [0] } =
      .error (.nonpositiveWidth (-1)) := rfl

theorem boolean_width_is_source_rejection :
    checkFields 32 { names := ["x"], widths := [2], bps := [1], types := [2] } =
      .error (.booleanWidth 2) := rfl

theorem duplicate_names_rejected :
    checkNamedFields 32 { names := ["x", "x"], widths := [1], bps := [0], types := [0] } =
      .error .duplicateNames := rfl

/-- All nodes and wires of the regenerated wrapper; child internals are composed
through the separately proved snapshot contract. Endpoint ports are one-based. -/
abbrev WrapperWire := String × Nat × String × Nat

structure WrapperGraph where
  nodes : List String
  wires : List WrapperWire
  deriving DecidableEq, Repr

def fieldNodes (inputPrefix assertPrefix : String) (names : List String) : List String :=
  names.flatMap (fun name => [inputPrefix ++ name, assertPrefix ++ name])

def fieldWires (inputPrefix assertPrefix bus : String) : List String → Nat → List WrapperWire
  | [], _ => []
  | name :: names, port =>
      (inputPrefix ++ name, 1, assertPrefix ++ name, 1) ::
      (assertPrefix ++ name, 1, bus, port) :: fieldWires inputPrefix assertPrefix bus names (port + 1)

def routedWires (delayed : Bool) (source delayNode target : String) (port : Nat) : List WrapperWire :=
  if delayed then [(source, 1, delayNode, 1), (delayNode, 1, target, port)]
  else [(source, 1, target, port)]

def generatedGraph (c : RawConfig) : WrapperGraph where
  nodes := ["ss", "arm_out", "buscreate", "we", "trig"] ++
    fieldNodes "in_" "assert_" c.primary.names ++
    (if c.delay > 0 then ["io_delay", "we_delay", "trig_delay"] else []) ++
    (if wrapperCircular c then ["stop"] ++ (if c.delay > 0 then ["stop_delay"] else []) else []) ++
    (if c.snapshot.value then ["extracreate", "extracast"] ++
      fieldNodes "extra_" "assextra_" c.extra.names ++
      (if c.delay > 0 then ["extraval_delay"] else []) else []) ++
    (if (childRaw c).extArm then ["arm"] ++ (if c.delay > 0 then ["arm_delay"] else []) else []) ++
    (if (childRaw c).extCirc then ["circ"] ++ (if c.delay > 0 then ["circ_delay"] else []) else [])
  wires := [("ss", (plan c).outputChildPort, "arm_out", 1)] ++
    fieldWires "in_" "assert_" "buscreate" c.primary.names 1 ++
    routedWires (decide (c.delay > 0)) "buscreate" "io_delay" "ss" 1 ++
    routedWires (decide (c.delay > 0)) "we" "we_delay" "ss" 2 ++
    routedWires (decide (c.delay > 0)) "trig" "trig_delay" "ss" 3 ++
    (if wrapperCircular c then routedWires (decide (c.delay > 0)) "stop" "stop_delay" "ss" 4 else []) ++
    (if c.snapshot.value then fieldWires "extra_" "assextra_" "extracreate" c.extra.names 1 ++
      routedWires (decide (c.delay > 0)) "extracreate" "extraval_delay" "extracast" 1 ++
      [("extracast", 1, "ss", 4 + boolNat (wrapperCircular c))] else []) ++
    (if (childRaw c).extArm then routedWires (decide (c.delay > 0)) "arm" "arm_delay" "ss"
      (4 + boolNat (wrapperCircular c) + boolNat c.snapshot.value) else []) ++
    (if (childRaw c).extCirc then routedWires (decide (c.delay > 0)) "circ" "circ_delay" "ss"
      (4 + boolNat (wrapperCircular c) + boolNat c.snapshot.value + boolNat (childRaw c).extArm) else [])

/-- Each input goes through its Assert and into its unique bus-create lane. -/
theorem field_wire_connectivity (ip ap bus name : String) (names : List String) (port : Nat) :
    fieldWires ip ap bus (name :: names) port =
      [(ip ++ name, 1, ap ++ name, 1), (ap ++ name, 1, bus, port)] ++
        fieldWires ip ap bus names (port + 1) := rfl

theorem field_node_connectivity (ip ap name : String) (names : List String) :
    fieldNodes ip ap (name :: names) = [ip ++ name, ap ++ name] ++ fieldNodes ip ap names := rfl

theorem pipeline_wire_connectivity (d : Bool) (src stage dst : String) (p : Nat) :
    routedWires d src stage dst p =
      if d then [(src, 1, stage, 1), (stage, 1, dst, p)] else [(src, 1, dst, p)] := rfl

/-- Literal whole-graph obligations, independent of the generatedGraph fields.
Emptying either field or disconnecting an internal helper edge breaks a proof. -/
theorem full_generated_nodes (c : RawConfig) :
    (generatedGraph c).nodes =
      ["ss", "arm_out", "buscreate", "we", "trig"] ++
      fieldNodes "in_" "assert_" c.primary.names ++
      (if c.delay > 0 then ["io_delay", "we_delay", "trig_delay"] else []) ++
      (if wrapperCircular c then ["stop"] ++ (if c.delay > 0 then ["stop_delay"] else []) else []) ++
      (if c.snapshot.value then ["extracreate", "extracast"] ++
        fieldNodes "extra_" "assextra_" c.extra.names ++
        (if c.delay > 0 then ["extraval_delay"] else []) else []) ++
      (if (childRaw c).extArm then ["arm"] ++ (if c.delay > 0 then ["arm_delay"] else []) else []) ++
      (if (childRaw c).extCirc then ["circ"] ++ (if c.delay > 0 then ["circ_delay"] else []) else []) := rfl

theorem full_generated_wires (c : RawConfig) :
    (generatedGraph c).wires =
      [("ss", (plan c).outputChildPort, "arm_out", 1)] ++
      fieldWires "in_" "assert_" "buscreate" c.primary.names 1 ++
      routedWires (decide (c.delay > 0)) "buscreate" "io_delay" "ss" 1 ++
      routedWires (decide (c.delay > 0)) "we" "we_delay" "ss" 2 ++
      routedWires (decide (c.delay > 0)) "trig" "trig_delay" "ss" 3 ++
      (if wrapperCircular c then routedWires (decide (c.delay > 0)) "stop" "stop_delay" "ss" 4 else []) ++
      (if c.snapshot.value then fieldWires "extra_" "assextra_" "extracreate" c.extra.names 1 ++
        routedWires (decide (c.delay > 0)) "extracreate" "extraval_delay" "extracast" 1 ++
        [("extracast", 1, "ss", 4 + boolNat (wrapperCircular c))] else []) ++
      (if (childRaw c).extArm then routedWires (decide (c.delay > 0)) "arm" "arm_delay" "ss"
        (4 + boolNat (wrapperCircular c) + boolNat c.snapshot.value) else []) ++
      (if (childRaw c).extCirc then routedWires (decide (c.delay > 0)) "circ" "circ_delay" "ss"
        (4 + boolNat (wrapperCircular c) + boolNat c.snapshot.value + boolNat (childRaw c).extArm) else []) := rfl

end Casper.Blocks.BitfieldSnapshot
