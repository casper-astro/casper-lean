import CasperLean.Mathlib
import CasperLean.Blocks.AdderTreeSource

namespace Casper.BusAdderTree

def sourceRevision : String := "ae0a1f9e9c6024a59410d6ca41f0443e9f646898"
def catalogEntry : String := "casper_library_bus/bus_adder_tree"

inductive RawFlag where
  | text (value : String)
  | numeric (values : List Int)
  deriving DecidableEq, Repr

/-- The parent uses strcmp(...,'on') OR all(... == 1), including all([]).
    For character vectors the second arm compares character codes. -/
def RawFlag.enabled : RawFlag → Bool
  | .text s => (s == "on") || s.toList.all (fun c => c.toNat == 1)
  | .numeric xs => xs.all (fun x => x == 1)

structure Config where
  nBusses : Int := 0
  widths : List Int := [8]
  binPts : List Int := [0]
  dtypes : List Int := [0]
  floatFlag : RawFlag := .numeric [0]
  floatType : Int := 1
  expWidth : Int := 0
  fracWidth : Int := 0
  numFloatVec : Int := 1
  addLatency : Int := 1
  firstStageHdl : Bool := true
  adderImp : String := "Behavioral"
  misc : Bool := false
  vectors : Bool := true
  deriving DecidableEq, Repr

def maskDefaults : Config := {}

/-- The literal fallback float_type 'single' is represented after external
    radio resolution as 1. This does not prove MATLAB expression evaluation. -/
def fallbackDefaults : Config :=
  { nBusses := 5, widths := [8, 7, 3, 4], binPts := [6, 6, 2, 2]
    dtypes := [0, 1, 0, 1], floatFlag := .text "off", expWidth := 8, fracWidth := 24
    firstStageHdl := false, adderImp := "Fabric", misc := true }

/-- Flattened descriptors retain the source isvector result separately.
The empty row from repmat is a vector, unlike the 0-by-0 empty matrix. -/
structure Normalized where
  widths : List Int
  binPts : List Int
  dtypes : List Int
  vectors : Bool
  floating : Bool
  exponent : Int
  fraction : Int
  custom : Bool
  deriving DecidableEq, Repr

def normalized (p : Config) : Normalized :=
  if p.floatFlag.enabled then
    let custom := p.floatType == 2
    let e := if custom then p.expWidth else 8
    let f := if custom then p.fracWidth else 24
    ⟨List.replicate p.numFloatVec.toNat (e + f), [0], [0], true, true, e, f, custom⟩
  else ⟨p.widths, p.binPts, p.dtypes, p.vectors, false, 8, 24, false⟩

def componentCount (n : Normalized) : Nat :=
  max n.widths.length (max n.binPts.length n.dtypes.length)

/-- Equivalent resolved vector criterion: all three lengths equal their
    maximum or 1. All-zero lengths pass this guard, exactly as in MATLAB. -/
def compatibleLengths (w b d : Nat) : Prop :=
  let k := max w (max b d)
  (w = k ∨ w = 1) ∧ (b = k ∨ b = 1) ∧ (d = k ∨ d = 1)

instance (w b d : Nat) : Decidable (compatibleLengths w b d) :=
  inferInstanceAs (Decidable
    ((w = max w (max b d) ∨ w = 1) ∧
      (b = max w (max b d) ∨ b = 1) ∧
      (d = max w (max b d) ∨ d = 1)))

/-- Scalar replication; a non-scalar accepted vector already has length k. -/
def broadcast (k : Nat) : List Int → List Int
  | [x] => List.replicate k x
  | xs => xs

def laneAt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => laneAt xs i

structure Lane where
  width : Int
  bp : Int
  dtype : Int
  deriving DecidableEq, Repr

def Lane.Valid (a : Lane) : Prop :=
  0 < a.width ∧ a.bp ≤ a.width ∧
    (a.dtype = 0 ∨ a.dtype = 1 ∨ a.dtype = 2 ∨ a.dtype = 9) ∧
    (a.dtype = 2 → a.width = 1 ∧ a.bp = 0)

instance (a : Lane) : Decidable a.Valid := inferInstanceAs (Decidable
  (0 < a.width ∧ a.bp ≤ a.width ∧
    (a.dtype = 0 ∨ a.dtype = 1 ∨ a.dtype = 2 ∨ a.dtype = 9) ∧
    (a.dtype = 2 → a.width = 1 ∧ a.bp = 0)))

def Lane.Operational (a : Lane) : Prop := a.Valid ∧ a.dtype ≠ 9

inductive LaneError where
  | totalWidth
  | nonpositiveWidth
  | binaryPointAboveWidth
  | invalidArithmeticType
  | invalidBooleanFormat
  deriving DecidableEq, Repr

/-- Child validation order from bus_expand_init.m, after the running width check. -/
def laneError (a : Lane) : Option LaneError :=
  if a.width ≤ 0 then some .nonpositiveWidth
  else if a.width < a.bp then some .binaryPointAboveWidth
  else if ¬ (a.dtype = 0 ∨ a.dtype = 1 ∨ a.dtype = 2 ∨ a.dtype = 9) then
    some .invalidArithmeticType
  else if a.dtype = 2 ∧ (a.width ≠ 1 ∨ a.bp ≠ 0) then some .invalidBooleanFormat
  else none


def firstLaneError (i used : Nat) : List Lane → Option (Nat × LaneError)
  | [] => none
  | a :: rest =>
      let next := used + a.width.toNat
      if 2^53 < next then some (i, .totalWidth)
      else match laneError a with
        | some err => some (i, err)
        | none => firstLaneError (i + 1) next rest

def makeLanes (n : Normalized) (k : Nat) : List Lane :=
  (List.range k).map fun i =>
    ⟨laneAt (broadcast k n.widths) i, laneAt (broadcast k n.binPts) i,
      laneAt (broadcast k n.dtypes) i⟩

structure Resolved where
  nBusses : Nat
  lanes : List Lane
  latency : Nat
  floating : Bool
  exponent : Int
  fraction : Int
  firstStageHdl : Bool
  adderImp : String
  misc : Bool
  custom : Bool := false
  deriving DecidableEq, Repr

/-- Resolved child arithmetic and timing parameters. dvalid is not exposed by
the parent and is explicitly disabled in this fresh-child model. Fixed-mode
float fields do not influence any drawn data node. -/
def childConfig (r : Resolved) : Casper.Blocks.AdderTreeFamily.SourceConfig :=
  { nInputs := r.nBusses, latency := r.latency,
    firstStageHdl := r.firstStageHdl, adderImp := r.adderImp,
    dvalidEn := false, floatingPoint := r.floating,
    floatType := if r.custom then 2 else 1,
    expWidth := r.exponent, fracWidth := r.fraction }


structure Resolved.Valid (r : Resolved) : Prop where
  count : 2 ≤ r.nBusses
  nonempty : r.lanes ≠ []
  lanesOK : ∀ a ∈ r.lanes, a.Operational
  child : Casper.Blocks.AdderTreeFamily.validation (childConfig r) = none
  format : r.floating = true →
    2 ≤ r.exponent ∧ 2 ≤ r.fraction ∧
    (∀ a ∈ r.lanes, a.width = r.exponent + r.fraction ∧ a.bp = 0 ∧ a.dtype = 0) ∧
    (r.custom = false → r.exponent = 8 ∧ r.fraction = 24)

inductive ParentError where
  | exponent | fraction | nonvector | emptyRepetition
  | dtype (oneBasedLane : Nat) (value : Int)
  | shape (w b d : Nat)
  deriving DecidableEq, Repr

inductive Outcome where
  | rejected (reason : ParentError)
  | empty
  | negativeBusCount
  | childError (lane : Nat) (reason : LaneError)
  | adderError (reason : Casper.Blocks.AdderTreeFamily.DrawError)
  | ready (circuit : Resolved)
  deriving DecidableEq, Repr

def invalidType (d : Int) : Bool := !(d == 0 || d == 1 || d == 2)

def checkDescriptors (n : Normalized) : Option ParentError :=
  if !n.vectors then some .nonvector
  else if let some d := n.dtypes.find? invalidType then
    some (.dtype (n.dtypes.findIdx invalidType + 1) d)
  else if ¬ compatibleLengths n.widths.length n.binPts.length n.dtypes.length then
    some (.shape n.widths.length n.binPts.length n.dtypes.length)
  else if componentCount n = 0 then some .emptyRepetition
  else none

def precheck (p : Config) : Option ParentError :=
  let n := normalized p
  if n.custom ∧ n.exponent ≤ 0 then some .exponent
  else if n.custom ∧ n.fraction ≤ 0 then some .fraction
  else if p.nBusses = 0 ∨ p.nBusses = 1 then none
  else checkDescriptors n

def makeResolved (p : Config) (n : Normalized) (lanes : List Lane) : Resolved :=
  { nBusses := p.nBusses.toNat, lanes := lanes, latency := p.addLatency.toNat
    floating := n.floating, exponent := n.exponent, fraction := n.fraction
    firstStageHdl := p.firstStageHdl, adderImp := p.adderImp, misc := p.misc
    custom := n.custom }


/-- The signed checks precede conversion to the natural counts in a circuit. -/
def finish (p : Config) (n : Normalized) (lanes : List Lane) : Outcome :=
  if p.nBusses < 0 then .negativeBusCount
  else if let some err := firstLaneError 0 0 lanes then .childError err.1 err.2
  else if p.addLatency < 0 ∧ p.nBusses ≤ 2^53 then .adderError .latency
  else
    let r := makeResolved p n lanes
    if let some err := Casper.Blocks.AdderTreeFamily.validation (childConfig r)
      then .adderError err
    else .ready r

def resolve (p : Config) : Outcome :=
  if let some err := precheck p then .rejected err
  else if p.nBusses = 0 ∨ p.nBusses = 1 then .empty
  else finish p (normalized p) (makeLanes (normalized p) (componentCount (normalized p)))

@[simp] theorem flag_on : RawFlag.enabled (.text "on") = true := rfl
@[simp] theorem flag_off : RawFlag.enabled (.text "off") = false := rfl
@[simp] theorem numeric_zero_disabled : RawFlag.enabled (.numeric [0]) = false := rfl
@[simp] theorem numeric_empty_enabled : RawFlag.enabled (.numeric []) = true := rfl

theorem text_empty_enabled : RawFlag.enabled (.text "") = true := by decide

theorem text_control_enabled :
    RawFlag.enabled (.text (String.ofList [Char.ofNat 1, Char.ofNat 1])) = true := by
  decide

theorem text_enabled_iff (s : String) :
    RawFlag.enabled (.text s) = true ↔
      s = "on" ∨ ∀ c ∈ s.toList, c.toNat = 1 := by
  simp [RawFlag.enabled]

theorem numeric_enabled_iff (xs : List Int) :
    RawFlag.enabled (.numeric xs) = true ↔ ∀ x ∈ xs, x = 1 := by
  simp [RawFlag.enabled]


theorem fixed_normalization (p : Config) (h : p.floatFlag.enabled = false) :
    normalized p = ⟨p.widths, p.binPts, p.dtypes, p.vectors, false, 8, 24, false⟩ := by
  simp [normalized, h]

theorem single_normalization (p : Config) (h : p.floatFlag.enabled = true) (ht : p.floatType ≠ 2) :
    normalized p = ⟨List.replicate p.numFloatVec.toNat 32, [0], [0], true, true, 8, 24, false⟩ := by
  simp [normalized, h, ht]

theorem custom_normalization (p : Config) (h : p.floatFlag.enabled = true) (ht : p.floatType = 2) :
    normalized p = ⟨List.replicate p.numFloatVec.toNat (p.expWidth + p.fracWidth),
      [0], [0], true, true, p.expWidth, p.fracWidth, true⟩ := by
  simp [normalized, h, ht]

theorem floating_nonpositive_repetition_empty (p : Config)
    (hf : p.floatFlag.enabled = true) (hn : p.numFloatVec ≤ 0) :
    (normalized p).widths = [] := by
  simp [normalized, hf, Int.toNat_eq_zero.mpr hn]

theorem precheck_order (p : Config) :
    precheck p =
      if p.floatFlag.enabled = true ∧ p.floatType = 2 ∧ p.expWidth ≤ 0 then some .exponent
      else if p.floatFlag.enabled = true ∧ p.floatType = 2 ∧ p.fracWidth ≤ 0 then some .fraction
      else if p.nBusses ∈ ([0,1] : List Int) then none
      else checkDescriptors (normalized p) := by
  by_cases h : p.floatType = 2 <;> cases f : p.floatFlag.enabled <;>
    simp [precheck, normalized, h, f]

theorem descriptor_order (n : Normalized) :
    checkDescriptors n =
      if n.vectors = false then some .nonvector
      else match n.dtypes.find? (fun d => decide (d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2)) with
        | some d => some (.dtype (n.dtypes.findIdx (fun x => decide (x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2)) + 1) d)
        | none =>
          if compatibleLengths n.widths.length n.binPts.length n.dtypes.length then
            if componentCount n = 0 then some .emptyRepetition else none
          else some (.shape n.widths.length n.binPts.length n.dtypes.length) := by
  have eq : invalidType = (fun d => decide (d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2)) := by
    funext d
    simp [invalidType, Bool.beq_eq_decide_eq, Bool.and_assoc]
  simp only [checkDescriptors, eq, Bool.not_eq_true', ite_not]
  split
  · rfl
  cases n.dtypes.find? (fun d => decide (d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2)) <;> rfl

theorem empty_priority (p : Config) (hb : p.nBusses = 0 ∨ p.nBusses = 1)
    (h : (normalized p).custom = true →
      0 < (normalized p).exponent ∧ 0 < (normalized p).fraction) : resolve p = .empty := by
  have he : ¬ ((normalized p).custom = true ∧ (normalized p).exponent ≤ 0) :=
    fun ⟨hc,hl⟩ => (not_le.mpr (h hc).1) hl
  have hf : ¬ ((normalized p).custom = true ∧ (normalized p).fraction ≤ 0) :=
    fun ⟨hc,hl⟩ => (not_le.mpr (h hc).2) hl
  simp [resolve, precheck, he, hf, hb]

theorem type_nine_rejected (p : Config) (hf : p.floatFlag.enabled = false)
    (hb : ¬ (p.nBusses = 0 ∨ p.nBusses = 1)) (hv : p.vectors = true) (h : 9 ∈ p.dtypes) :
    ∃ i d, resolve p = .rejected (.dtype i d) := by
  have hne : p.dtypes.find? invalidType ≠ none := by
    intro he
    have := List.find?_eq_none.mp he 9 h
    contradiction
  obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨p.dtypes.findIdx invalidType + 1, d, by
    simp [resolve, precheck, fixed_normalization p hf, hb, checkDescriptors, hv, hd]⟩

theorem equal_lengths_compatible (k : Nat) : compatibleLengths k k k := by
  simp [compatibleLengths]

theorem laneAt_replicate (x : Int) (k i : Nat) (hi : i < k) :
    laneAt (List.replicate k x) i = x := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

theorem broadcast_scalar (k : Nat) (x : Int) :
    broadcast k [x] = List.replicate k x := rfl

theorem broadcast_nonscalar (k : Nat) (xs : List Int) (h : xs.length ≠ 1) :
    broadcast k xs = xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys => rfl

theorem broadcast_length (k : Nat) (xs : List Int)
    (h : xs.length = k ∨ xs.length = 1) : (broadcast k xs).length = k := by
  by_cases h1 : xs.length = 1
  · cases xs with
    | nil => simp at h1
    | cons x xs =>
      have hx : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys => simp at h1
      subst xs
      simp [broadcast]
  · rw [broadcast_nonscalar k xs h1]
    exact h.resolve_right h1


theorem makeLanes_length (n : Normalized) (k : Nat) :
    (makeLanes n k).length = k := by simp [makeLanes]

theorem lanes_exact (n : Normalized) (k : Nat) :
    makeLanes n k = (List.range k).map (fun i =>
      ⟨laneAt (broadcast k n.widths) i, laneAt (broadcast k n.binPts) i,
       laneAt (broadcast k n.dtypes) i⟩) := rfl

theorem laneError_none_iff (a : Lane) : laneError a = none ↔ a.Valid := by
  simp only [laneError, Lane.Valid]
  split_ifs <;> simp_all
  omega


theorem expansion_ok (xs : List Lane) (i used : Nat) (h : firstLaneError i used xs = none) :
    ∀ a ∈ xs, a.Valid := by
  induction xs generalizing i used with
  | nil => simp
  | cons a xs ih =>
    simp only [firstLaneError] at h
    split at h
    · contradiction
    split at h
    · contradiction
    next ha => exact List.forall_mem_cons.mpr ⟨(laneError_none_iff _).mp ha, ih _ _ h⟩

theorem broadcast_replicate (k : Nat) (x : Int) :
    broadcast k (List.replicate k x) = List.replicate k x := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => rfl

theorem map_constant {α β : Type} (xs : List α) (f : α → β) (a : β)
    (h : ∀ x ∈ xs, f x = a) : xs.map f = List.replicate xs.length a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]


theorem floating_lanes (p : Config) (hf : (normalized p).floating = true)
    (hk : 0 < p.numFloatVec.toNat) :
    componentCount (normalized p) = p.numFloatVec.toNat ∧
    makeLanes (normalized p) p.numFloatVec.toNat = List.replicate p.numFloatVec.toNat
      ⟨(normalized p).exponent + (normalized p).fraction, 0, 0⟩ := by
  have h : p.floatFlag.enabled = true := by
    cases he : p.floatFlag.enabled <;> simp [normalized, he] at hf ⊢
  constructor
  · simp [componentCount, normalized, h, Nat.max_eq_left hk]
  · unfold makeLanes
    have hw : (normalized p).widths =
        List.replicate p.numFloatVec.toNat ((normalized p).exponent + (normalized p).fraction) := by
      simp [normalized, h]
    have hb : (normalized p).binPts = [0] := by simp [normalized,h]
    have hd : (normalized p).dtypes = [0] := by simp [normalized,h]
    rw [hw, hb, hd, broadcast_replicate, broadcast_scalar]
    conv => rhs; lhs; rw [← List.length_range (n := p.numFloatVec.toNat)]
    apply map_constant
    intro i hi
    simp only [laneAt_replicate _ _ _ (List.mem_range.mp hi)]

private theorem no_some {α : Type} {x : Option α} (h : ∀ v, x = some v → False) :
    x = none := by cases x <;> simp_all

theorem descriptor_success (n : Normalized) (h : checkDescriptors n = none) :
    n.vectors = true ∧ (∀ d ∈ n.dtypes, d ≠ 9) ∧
    compatibleLengths n.widths.length n.binPts.length n.dtypes.length ∧
    0 < componentCount n := by
  unfold checkDescriptors at h
  split at h
  · contradiction
  next hv =>
    split at h
    · contradiction
    next hd =>
      split_ifs at h with hs hz
      refine ⟨by simpa using hv, ?_, hs, Nat.pos_of_ne_zero hz⟩
      rintro d hmem rfl
      have := List.find?_eq_none.mp (no_some hd) 9 hmem
      contradiction

theorem no_omitted_lanes (n : Normalized) (h : checkDescriptors n = none) (a : Lane)
    (ha : a ∈ makeLanes n (componentCount n)) : a.dtype ≠ 9 := by
  obtain ⟨_,hd,_,_⟩ := descriptor_success n h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  have safe (xs : List Int) (i : Nat) (hx : ∀ d ∈ xs, d ≠ 9) : laneAt xs i ≠ 9 := by
    induction xs generalizing i with
    | nil => simp [laneAt]
    | cons x xs ih =>
      cases i with
      | zero => exact hx x (by simp)
      | succ j => exact ih j (fun d hm => hx d (by simp [hm]))
  apply safe
  by_cases hd1 : n.dtypes.length = 1
  · obtain ⟨d,eq⟩ := List.length_eq_one_iff.mp hd1
    rw [eq, broadcast_scalar]
    intro v hv
    exact hd v (by simp [eq, (List.mem_replicate.mp hv).2])
  · rw [broadcast_nonscalar _ _ hd1]
    exact hd

theorem resolved_valid (p : Config) (r : Resolved) (h : resolve p = .ready r) :
    r.Valid := by
  unfold resolve at h
  split at h
  · contradiction
  next hp =>
    split at h
    · contradiction
    next hb =>
      have hd : checkDescriptors (normalized p) = none := by
        unfold precheck at hp
        dsimp only at hp
        split_ifs at hp <;> first | contradiction | exact no_some hp
      have hk := (descriptor_success _ hd).2.2.2
      unfold finish at h
      split at h
      · contradiction
      next hn =>
        split at h
        · contradiction
        next hl =>
          split at h
          · contradiction
          dsimp only at h
          split at h
          · contradiction
          next hc =>
            cases h
            have hcount : 2 ≤ p.nBusses.toNat := by omega
            refine ⟨hcount, ?_, fun a ha => ⟨expansion_ok _ _ _ (no_some hl) a ha,
              no_omitted_lanes _ hd a ha⟩, no_some hc, ?_⟩
            · simp only [makeResolved, ← List.length_pos_iff, makeLanes_length, hk]
            · simp only [makeResolved]
              intro hf
              have hf' : p.floatFlag.enabled = true := by
                cases he : p.floatFlag.enabled <;> simp [normalized, he] at hf ⊢
              have hpos : 0 < p.numFloatVec.toNat := by
                have hs := (descriptor_success _ hd).2.2.1
                by_contra! he
                simp [normalized, hf', Nat.eq_zero_of_le_zero he, compatibleLengths] at hs
              obtain ⟨heq,lanes⟩ := floating_lanes p hf hpos
              have single : (normalized p).custom = false →
                  (normalized p).exponent = 8 ∧ (normalized p).fraction = 24 := by
                by_cases ht : p.floatType = 2
                · simp [custom_normalization p hf' ht]
                · simp [single_normalization p hf' ht]
              have bounds : 2 ≤ (normalized p).exponent ∧ 2 ≤ (normalized p).fraction := by
                cases ht : (normalized p).custom with
                | false => simp [(single ht).1, (single ht).2]
                | true =>
                  have hv := (Casper.Blocks.AdderTreeFamily.validation_exact _).mp (no_some hc)
                  simp only [childConfig, makeResolved, ht, hf, ↓reduceIte] at hv
                  have := ((hv.2.2.2.2 trivial trivial).2.2.2.2 (by omega))
                  omega
              refine ⟨bounds.1, bounds.2, ?_, single⟩
              rw [heq, lanes]
              intro a ha
              rw [(List.mem_replicate.mp ha).2]
              exact ⟨rfl,rfl,rfl⟩

def ConfigurationPartition (p : Config) : Prop :=
  resolve p = .empty ∨ (∃ e, resolve p = .rejected e) ∨
  resolve p = .negativeBusCount ∨ (∃ i e, resolve p = .childError i e) ∨
  (∃ e, resolve p = .adderError e) ∨ (∃ r, resolve p = .ready r ∧ r.Valid)

theorem full_configuration_partition (p : Config) : ConfigurationPartition p := by
  unfold ConfigurationPartition
  cases h : resolve p with
  | ready r => exact .inr (.inr (.inr (.inr (.inr ⟨r, rfl, resolved_valid p r h⟩))))
  | _ => simp

/-- Parent block identifiers are independent of physical Simulink handles. -/
inductive Node where
  | dataIn (bus : Nat)
  | expand (bus : Nat)
  | zeroSync
  | adder (lane : Nat)
  | miscIn
  | miscDelay
  | pack
  | dataOut
  | miscOut
  deriving DecidableEq, Repr

structure Wire where
  src : Node
  srcPort : Nat
  dst : Node
  dstPort : Nat
  deriving DecidableEq, Repr

def dataInputNodes (r : Resolved) : List Node := (List.range r.nBusses).map Node.dataIn
def inputNodes (r : Resolved) : List Node :=
  dataInputNodes r ++ if r.misc then [.miscIn] else []
def outputNodes (r : Resolved) : List Node :=
  [.dataOut] ++ if r.misc then [.miscOut] else []

structure ExpandRequest where
  bus : Nat
  lanes : List Lane
  arbitraryDivisions : Bool := true
  showFormat : Bool := true
  toWorkspace : Bool := false
  toModel : Bool := true
  deriving DecidableEq, Repr

/-- Literal attributes of the Boolean constant driving every child sync. -/
structure ConstantRequest where
  value : Int
  guiDisplayDataType : String
  arithType : String
  explicitPeriod : Bool
  period : Nat
  deriving DecidableEq, Repr

def constantRequest : ConstantRequest := ⟨0, "Boolean", "Boolean", true, 1⟩

structure PackRequest where
  inputNum : Nat
  deriving DecidableEq, Repr

def packRequest (r : Resolved) : PackRequest := ⟨r.lanes.length⟩

structure MiscDelayRequest where
  latency : Nat
  regRetiming : Bool
  deriving DecidableEq, Repr

/-- The source assigns add_latency * ceil(log2(n_busses)); the accepted
    child's sourceStages is the same resolved stage count. -/
def miscDelayRequest (r : Resolved) : MiscDelayRequest :=
  ⟨r.latency * Casper.Blocks.AdderTreeFamily.sourceStages r.nBusses, true⟩

def miscDelayRequests (r : Resolved) : List MiscDelayRequest :=
  if r.misc then [miscDelayRequest r] else []

theorem constant_request_attributes :
    constantRequest.value = 0 ∧
    constantRequest.guiDisplayDataType = "Boolean" ∧
    constantRequest.arithType = "Boolean" ∧
    constantRequest.explicitPeriod = true ∧
    constantRequest.period = 1 := by
  simp [constantRequest]

theorem pack_request_input_count (r : Resolved) :
    (packRequest r).inputNum = r.lanes.length := rfl

theorem misc_delay_request_attributes (r : Resolved) :
    (miscDelayRequest r).latency =
      r.latency * Casper.Blocks.AdderTreeFamily.sourceStages r.nBusses ∧
    (miscDelayRequest r).regRetiming = true := ⟨rfl, rfl⟩

theorem misc_delay_request_count (r : Resolved) :
    (miscDelayRequests r).length = (if r.misc then 1 else 0) := by
  cases h : r.misc <;> simp [miscDelayRequests, h]

structure ChildRequest where
  lane : Nat
  nInputs : Nat
  latency : Nat
  firstStageHdl : Bool
  adderImp : String
  floatingAssignment : Option Bool
  floatTypeAssignment : Option String
  exponentAssignment : Option Int
  fractionAssignment : Option Int
  dvalidAssignment : Option Bool := none
  deriving DecidableEq, Repr

def expandRequests (r : Resolved) : List ExpandRequest :=
  (List.range r.nBusses).map fun i => ⟨i, r.lanes, true, true, false, true⟩

def childRequest (r : Resolved) (lane : Nat) : ChildRequest :=
  { lane := lane, nInputs := r.nBusses, latency := r.latency
    firstStageHdl := r.firstStageHdl, adderImp := r.adderImp
    floatingAssignment := some r.floating
    floatTypeAssignment := if r.floating then some (if r.custom then "custom" else "single") else none
    exponentAssignment := if r.floating then some r.exponent else none
    fractionAssignment := if r.floating then some r.fraction else none }

/-- Each request retains the parent's exact selected single/custom spelling. -/
def childRequests (r : Resolved) : List ChildRequest :=
  (List.range r.lanes.length).map (childRequest r)

def expandWires (r : Resolved) : List Wire :=
  (List.range r.nBusses).map fun bus => ⟨.dataIn bus, 1, .expand bus, 1⟩
def syncWires (r : Resolved) : List Wire :=
  (List.range r.lanes.length).map fun lane => ⟨.zeroSync, 1, .adder lane, 1⟩
def dataWires (r : Resolved) : List Wire :=
  (List.range r.lanes.length).flatMap fun lane =>
    (List.range r.nBusses).map fun bus => ⟨.expand bus, lane + 1, .adder lane, bus + 2⟩
def packWires (r : Resolved) : List Wire :=
  (List.range r.lanes.length).map fun lane => ⟨.adder lane, 2, .pack, lane + 1⟩
def miscWires (r : Resolved) : List Wire :=
  if r.misc then [⟨.miscIn, 1, .miscDelay, 1⟩, ⟨.miscDelay, 1, .miscOut, 1⟩] else []
def wires (r : Resolved) : List Wire :=
  expandWires r ++ syncWires r ++ dataWires r ++ packWires r ++
    [⟨.pack, 1, .dataOut, 1⟩] ++ miscWires r

theorem public_port_counts (r : Resolved) :
    (inputNodes r).length = r.nBusses + (if r.misc then 1 else 0) ∧
    (outputNodes r).length = 1 + (if r.misc then 1 else 0) := by
  cases h : r.misc <;> simp [inputNodes, dataInputNodes, outputNodes, h]

theorem every_input_expanded (r : Resolved) (i : Nat) (hi : i < r.nBusses) :
    (⟨.dataIn i, 1, .expand i, 1⟩ : Wire) ∈ expandWires r := by
  simp [expandWires, hi]

theorem every_component_connected (r : Resolved) (bus lane : Nat)
    (hb : bus < r.nBusses) (hl : lane < r.lanes.length) :
    (⟨.expand bus, lane + 1, .adder lane, bus + 2⟩ : Wire) ∈ dataWires r := by
  apply List.mem_flatMap.mpr
  refine ⟨lane, by simpa using hl, ?_⟩
  apply List.mem_map.mpr
  exact ⟨bus, by simpa using hb, rfl⟩

theorem every_component_packed (r : Resolved) (lane : Nat)
    (hl : lane < r.lanes.length) :
    (⟨.adder lane, 2, .pack, lane + 1⟩ : Wire) ∈ packWires r := by
  simp [packWires, hl]

theorem child_sync_is_constant (r : Resolved) (lane : Nat)
    (hl : lane < r.lanes.length) :
    (⟨.zeroSync, 1, .adder lane, 1⟩ : Wire) ∈ syncWires r := by
  simp [syncWires, hl]

theorem child_dvalid_omitted (r : Resolved) (i : Nat) :
    (childRequest r i).dvalidAssignment = none := rfl


theorem child_request_exact (r : Resolved) (i : Nat) :
    childRequest r i = ⟨i, r.nBusses, r.latency, r.firstStageHdl, r.adderImp,
      some r.floating,
      if r.floating then some (if r.custom then "custom" else "single") else none,
      if r.floating then some r.exponent else none,
      if r.floating then some r.fraction else none, none⟩ := rfl

def retainedFloating (previous : Bool) (r : Resolved) (lane : Nat) : Bool :=
  (childRequest r lane).floatingAssignment.getD previous

theorem fixed_child_clears_mode (r : Resolved) (hf : r.floating = false) (old : Bool) (i : Nat) :
    (childRequest r i).floatingAssignment = some false ∧
    retainedFloating old r i = false := by simp [retainedFloating, childRequest, hf]

theorem floating_child_float_enabled (r : Resolved) (hf : r.floating = true) (i : Nat) :
    (childRequest r i).floatingAssignment = some true := by simp [childRequest, hf]

/-! ## Evaluated mask and direct argument lists -/

/-- Canonical MATLAB values at the resolved boundary. Numeric arrays carry
their class and shape, with elements in column-major order. Other payloads
use canonical isequaln representatives (e.g. typed NaNs in disabled fields). -/
inductive Value where
  | numbers (cls : String) (rows cols : Nat) (data : List Int)
  | text (s : String)
  | other (cls : String) (shape : List Nat) (payload : String)
  deriving DecidableEq, Repr

abbrev Args := List (String × Value)

def scalar (x : Int) : Value := .numbers "double" 1 1 [x]

def Value.isequalNumber (v : Value) (x : Int) : Bool :=
  match v with
  | .numbers _ 1 1 [i] => i == x
  | .text s => s.toList.map (fun c => (c.toNat : Int)) == [x]
  | _ => false

theorem isequal_number_exact (v : Value) (x : Int) :
    v.isequalNumber x = true ↔ (∃ cls, v = .numbers cls 1 1 [x]) ∨
      ∃ s : String, v = .text s ∧ s.toList.map (fun c => (c.toNat : Int)) = [x] := by
  cases v with
  | numbers c r k l =>
    simp only [Value.isequalNumber]
    split <;> simp_all
  | _ => simp [Value.isequalNumber]

def Value.selector (v : Value) : Int :=
  if v.isequalNumber 2 || v == .text "custom" then 2 else 1

def Value.int : Value → Int
  | .numbers _ 1 1 [i] => i
  | _ => -1

def Value.flag : Value → RawFlag
  | .numbers _ _ _ xs => .numeric xs
  | .text s => .text s
  | _ => .numeric [0]

def Value.vector : Value → Bool
  | .numbers _ r c _ => r == 1 || c == 1
  | _ => false

def Value.data : Value → List Int
  | .numbers _ _ _ xs => xs
  | _ => []

def Value.string : Value → String
  | .text s => s
  | _ => ""

theorem parse_values (v : Value) :
    v.selector = (if v.isequalNumber 2 = true ∨ v = .text "custom" then 2 else 1) ∧
    v.int = (match v with | .numbers _ 1 1 [i] => i | _ => -1) ∧
    v.flag = (match v with | .text s => .text s | .numbers _ _ _ xs => .numeric xs
                           | _ => .numeric [0]) ∧
    v.vector = (match v with | .numbers _ r c _ => decide (r = 1 ∨ c = 1) | _ => false) ∧
    v.data = (match v with | .numbers _ _ _ xs => xs | _ => []) ∧
    v.string = (match v with | .text s => s | _ => "") := by
  cases v <;> simp [Value.selector, Value.int, Value.flag, Value.vector, Value.data,
    Value.string, Bool.beq_eq_decide_eq]

def defaults : Args :=
  [("drawing_revision", scalar 3), ("n_busses", scalar 5),
   ("n_bits", .numbers "double" 1 4 [8,7,3,4]), ("bin_pts", .numbers "double" 1 4 [6,6,2,2]),
   ("dtypes", .numbers "double" 1 4 [0,1,0,1]), ("floating_point", .text "off"),
   ("float_type", .text "single"), ("exp_width", scalar 8), ("frac_width", scalar 24),
   ("num_float_vec", scalar 1), ("add_latency", scalar 1), ("first_stage_hdl", .text "off"),
   ("adder_imp", .text "Fabric"), ("misc", .text "on")]

def firstArg (k : String) (a : Args) : Option Value :=
  (a.find? (fun kv => kv.1 == k)).map Prod.snd

theorem lookup_first (k name : String) (v : Value) (a : Args) :
    firstArg name ((k,v)::a) = (if k = name then some v else firstArg name a) ∧
    firstArg name [] = none := by
  by_cases h : k = name <;> simp [firstArg,h]

def field (a : Args) (k : String) : Value :=
  ((firstArg k a).or (firstArg k defaults)).getD (.other "double" [1,1] "NaN")

def readConfig (a : Args) : Config :=
  let get := field a
  { nBusses := (get "n_busses").int, widths := (get "n_bits").data,
    binPts := (get "bin_pts").data, dtypes := (get "dtypes").data,
    floatFlag := (get "floating_point").flag, floatType := (get "float_type").selector,
    expWidth := (get "exp_width").int, fracWidth := (get "frac_width").int,
    numFloatVec := (get "num_float_vec").int, addLatency := (get "add_latency").int,
    firstStageHdl := get "first_stage_hdl" == .text "on", adderImp := (get "adder_imp").string,
    misc := get "misc" == .text "on",
    vectors := (get "n_bits").vector && (get "bin_pts").vector && (get "dtypes").vector }

theorem read_config_exact (a : Args) :
    let get := fun k v => (firstArg k a).getD v
    let w := get "n_bits" (.numbers "double" 1 4 [8,7,3,4])
    let b := get "bin_pts" (.numbers "double" 1 4 [6,6,2,2])
    let d := get "dtypes" (.numbers "double" 1 4 [0,1,0,1])
    readConfig a =
      ⟨(get "n_busses" (scalar 5)).int, w.data, b.data, d.data,
        (get "floating_point" (.text "off")).flag, (get "float_type" (.text "single")).selector,
        (get "exp_width" (scalar 8)).int, (get "frac_width" (scalar 24)).int,
        (get "num_float_vec" (scalar 1)).int, (get "add_latency" (scalar 1)).int,
        decide (get "first_stage_hdl" (.text "off") = .text "on"),
        (get "adder_imp" (.text "Fabric")).string,
        decide (get "misc" (.text "on") = .text "on"), w.vector && b.vector && d.vector⟩ := by
  have d (k : String) (v : Value) (h : firstArg k defaults = some v) :
      field a k = (firstArg k a).getD v := by
    unfold field
    rw [h]
    cases firstArg k a <;> rfl
  unfold readConfig
  dsimp only
  rw [d "n_busses" (scalar 5) (by decide), d "n_bits" (.numbers "double" 1 4 [8,7,3,4]) (by decide),
    d "bin_pts" (.numbers "double" 1 4 [6,6,2,2]) (by decide),
    d "dtypes" (.numbers "double" 1 4 [0,1,0,1]) (by decide),
    d "floating_point" (.text "off") (by decide), d "float_type" (.text "single") (by decide),
    d "exp_width" (scalar 8) (by decide), d "frac_width" (scalar 24) (by decide),
    d "num_float_vec" (scalar 1) (by decide), d "add_latency" (scalar 1) (by decide),
    d "first_stage_hdl" (.text "off") (by decide), d "adder_imp" (.text "Fabric") (by decide),
    d "misc" (.text "on") (by decide)]
  simp only [Bool.beq_eq_decide_eq]

/-- Mask entries in dialog order with literal values, evaluation and enable bits. -/
def maskTable : List (String × String × Bool × Bool) :=
  [("n_busses","0",true,true), ("n_bits","8",true,true), ("num_float_vec","1",true,true),
   ("bin_pts","0",true,true), ("dtypes","0",true,true), ("misc","off",false,true),
   ("floating_point","off",true,true), ("float_type","single",true,false),
   ("frac_width","0",true,false), ("exp_width","0",true,false), ("add_latency","1",true,true),
   ("first_stage_hdl","on",false,true), ("adder_imp","Behavioral",false,true)]

def maskCall (v : String → Value) : Args :=
  ["n_busses","n_bits","bin_pts","dtypes","add_latency","floating_point","float_type",
   "exp_width","frac_width","num_float_vec","first_stage_hdl","adder_imp","misc"].map
    fun k => (k, v k)

theorem callback_order (v : String → Value) :
    maskCall v =
      [("n_busses",v "n_busses"), ("n_bits",v "n_bits"), ("bin_pts",v "bin_pts"),
       ("dtypes",v "dtypes"), ("add_latency",v "add_latency"), ("floating_point",v "floating_point"),
       ("float_type",v "float_type"), ("exp_width",v "exp_width"), ("frac_width",v "frac_width"),
       ("num_float_vec",v "num_float_vec"), ("first_stage_hdl",v "first_stage_hdl"),
       ("adder_imp",v "adder_imp"), ("misc",v "misc")] := rfl

def evaluatedMask : String → Value
  | "n_bits" => scalar 8
  | "num_float_vec" | "float_type" | "add_latency" => scalar 1
  | "misc" => .text "off"
  | "floating_point" => .numbers "logical" 1 1 [0]
  | "first_stage_hdl" => .text "on"
  | "adder_imp" => .text "Behavioral"
  | _ => scalar 0

/-- The cache snapshot retains each evaluated argument before readConfig
normalizes the checkbox and radio selector. -/
theorem evaluated_mask_call_exact :
    maskCall evaluatedMask =
      [("n_busses", .numbers "double" 1 1 [0]),
       ("n_bits", .numbers "double" 1 1 [8]),
       ("bin_pts", .numbers "double" 1 1 [0]),
       ("dtypes", .numbers "double" 1 1 [0]),
       ("add_latency", .numbers "double" 1 1 [1]),
       ("floating_point", .numbers "logical" 1 1 [0]),
       ("float_type", .numbers "double" 1 1 [1]),
       ("exp_width", .numbers "double" 1 1 [0]),
       ("frac_width", .numbers "double" 1 1 [0]),
       ("num_float_vec", .numbers "double" 1 1 [1]),
       ("first_stage_hdl", .text "on"),
       ("adder_imp", .text "Behavioral"),
       ("misc", .text "off")] := rfl

theorem source_defaults_distinct :
    readConfig [] = fallbackDefaults ∧ readConfig (maskCall evaluatedMask) = maskDefaults ∧
    maskDefaults = ⟨0,[8],[0],[0],.numeric [0],1,0,0,1,1,true,"Behavioral",false,true⟩ ∧
    fallbackDefaults = ⟨5,[8,7,3,4],[6,6,2,2],[0,1,0,1],.text "off",1,8,24,1,1,
      false,"Fabric",true,true⟩ := by decide

def callbackWrites (modeChanged : Bool) (fp ft : String) : List (String × Bool) :=
  let custom := ft == "custom"
  let widths := [("exp_width",custom),("frac_width",custom)]
  if modeChanged then
    let onFlag := fp == "on"
    (if onFlag then [("float_type",true),("num_float_vec",true)] ++ widths
     else [("float_type",false),("exp_width",false),("frac_width",false),("num_float_vec",false)]) ++
      [("n_bits",!onFlag),("bin_pts",!onFlag),("dtypes",!onFlag)]
  else widths

theorem callbacks_exact (modeChanged : Bool) (fp ft : String) :
    callbackWrites modeChanged fp ft =
      if modeChanged then
        if fp = "on" then [("float_type",true),("num_float_vec",true),
          ("exp_width",decide (ft = "custom")),("frac_width",decide (ft = "custom")),
          ("n_bits",false),("bin_pts",false),("dtypes",false)]
        else [("float_type",false),("exp_width",false),("frac_width",false),("num_float_vec",false),
          ("n_bits",true),("bin_pts",true),("dtypes",true)]
      else [("exp_width",decide (ft = "custom")),("frac_width",decide (ft = "custom"))] := by
  cases modeChanged <;> by_cases h : fp = "on" <;> simp [callbackWrites,h,Bool.beq_eq_decide_eq]

abbrev Key := (String × Args) × Args

def stateArgs (a : Args) : Key := (("defaults", defaults), a)

theorem state_args_exact (a : Args) :
    stateArgs a = (("defaults",
      [("drawing_revision", .numbers "double" 1 1 [3]), ("n_busses", .numbers "double" 1 1 [5]),
       ("n_bits", .numbers "double" 1 4 [8,7,3,4]), ("bin_pts", .numbers "double" 1 4 [6,6,2,2]),
       ("dtypes", .numbers "double" 1 4 [0,1,0,1]), ("floating_point", .text "off"),
       ("float_type", .text "single"), ("exp_width", .numbers "double" 1 1 [8]),
       ("frac_width", .numbers "double" 1 1 [24]), ("num_float_vec", .numbers "double" 1 1 [1]),
       ("add_latency", .numbers "double" 1 1 [1]), ("first_stage_hdl", .text "off"),
       ("adder_imp", .text "Fabric"), ("misc", .text "on")]), a) := rfl

structure Cache where
  version : Value
  state : Option Nat
  snapshot : Option Key
  deriving DecidableEq, Repr

def sameState (hash : Key → Nat) (old : Option Cache) (a : Args) : Bool :=
  match old with
  | none => false
  | some c => c.version.isequalNumber 3 && c.state == some (hash (stateArgs a)) &&
      c.snapshot == some (stateArgs a)

theorem cache_exact (hash : Key → Nat) (old : Option Cache) (a : Args) :
    sameState hash old a = true ↔
      ∃ v, v.isequalNumber 3 = true ∧
        old = some ⟨v, some (hash (stateArgs a)), some (stateArgs a)⟩ := by
  rcases old with _ | ⟨⟨v,s,k⟩⟩ <;> simp [sameState, and_assoc, and_left_comm, and_comm]

theorem collision_miss (hash : Key → Nat) (v : Value) (k : Key) (a : Args) (h : k ≠ stateArgs a) :
    sameState hash (some ⟨v, some (hash (stateArgs a)), some k⟩) a = false := by
  simp [sameState, h]

theorem argument_change_misses (hash : Key → Nat) (v : Value) (a b : Args) (h : a ≠ b) :
    sameState hash (some ⟨v, some (hash (stateArgs a)), some (stateArgs b)⟩) a = false :=
  collision_miss _ _ _ _ (by simp [stateArgs,Ne.symm h])

theorem typed_snapshot_examples :
    (Value.text (String.singleton (Char.ofNat 2))).selector = 2 ∧
    (Value.numbers "uint8" 1 1 [2]).selector = 2 ∧
    (Value.numbers "double" 1 2 [2,2]).selector = 1 ∧
    sameState (fun _ => 7) (some ⟨.text (String.singleton (Char.ofNat 3)), some 7,
      some (stateArgs [])⟩) [] = true ∧
    sameState (fun _ => 7) (some ⟨.numbers "int16" 1 1 [3], some 7,
      some (stateArgs [("n_bits", .numbers "int16" 1 1 [8])])⟩) [("n_bits", scalar 8)] = false ∧
    sameState (fun _ => 7) (some ⟨scalar 3, some 7,
      some (stateArgs [("n_bits", .numbers "double" 2 1 [8,7])])⟩)
        [("n_bits", .numbers "double" 1 2 [8,7])] = false := by decide

/-- Empty edit resolution reuses the accepted helper on each evaluated slot. -/
structure Check where
  empty : Bool
  evaluated : Bool
  hasText : Bool
  edit : Bool
  resolvedEmpty : Option Bool

def checkEmpty (c : Check) : Option Casper.Blocks.AdderTreeFamily.DrawError :=
  Casper.Blocks.AdderTreeFamily.emptyCheck c.empty c.evaluated c.hasText c.edit c.resolvedEmpty

theorem empty_check_order (c : Check) :
    checkEmpty c =
      if c.empty = true ∧ c.evaluated = true ∧ c.hasText = true then
        if c.edit = true ∧ c.resolvedEmpty = none then some .unresolved
        else if c.edit = true ∧ c.resolvedEmpty = some true then none else some .empty
      else none := Casper.Blocks.AdderTreeFamily.empty_exact _ _ _ _ _

/-- A saved parameters record is represented by its writes in source order. -/
structure Drawing where
  graph : Option Resolved
  cache : Option Cache
  parameters : Option Key
  deriving DecidableEq, Repr

inductive Event where
  | maskError | rejected (reason : ParentError)
  | check (key : Key) | checkError | hit | clear | munge (a : Args) | delete
  | draw (r : Resolved) | failed (reason : Outcome) | clean | save (key : Key)
  deriving DecidableEq, Repr

def invalidate (old : Drawing) : Drawing :=
  { old with cache := old.cache.map fun c => { c with state := none } }

def save (hash : Key → Nat) (lib : Bool) (a : Args) (g : Option Resolved) : Drawing :=
  ⟨g, if lib then none else some ⟨scalar 3, some (hash (stateArgs a)), some (stateArgs a)⟩,
    some (stateArgs a)⟩

def redraw (hash : Key → Nat) (lib : Bool) (a : Args) (old : Drawing) (outcome : Outcome) :
    List Event × Drawing :=
  let start := [Event.clear, .munge a, .delete]
  match outcome with
  | .empty => (start ++ [.clean, .save (stateArgs a)], save hash lib a none)
  | .ready r => (start ++ [.draw r, .clean, .save (stateArgs a)], save hash lib a (some r))
  | e => (start ++ [.failed e], { invalidate old with graph := none })

/-- Traces stop on a failed precondition. A failed drawing has no complete
graph in the model. Simulink may have a partial graph at that point. -/
def invoke (hash : Key → Nat) (lib maskOK : Bool) (checks : List Check)
    (a : Args) (old : Drawing) : List Event × Drawing :=
  if !maskOK then ([.maskError], old)
  else if let some e := precheck (readConfig a) then ([.rejected e], old)
  else
    let check := Event.check (stateArgs a)
    if checks.any (fun c => (checkEmpty c).isSome) then ([check, .checkError], old)
    else if sameState hash old.cache a then ([check, .hit], old)
    else
      let result := redraw hash lib a old (resolve (readConfig a))
      (check :: result.1, result.2)

theorem mask_first (h : Key → Nat) (lib : Bool) (cs : List Check) (a : Args) (old : Drawing) :
    invoke h lib false cs a old = ([.maskError],old) := rfl

theorem precheck_preserves (h : Key → Nat) (lib : Bool) (cs : List Check) (a : Args)
    (old : Drawing) (e : ParentError) (he : precheck (readConfig a) = some e) :
    invoke h lib true cs a old = ([.rejected e], old) ∧
    resolve (readConfig a) = .rejected e := by simp [invoke, he, resolve]

theorem empty_check_preserves (h : Key → Nat) (lib : Bool) (cs : List Check) (a : Args)
    (old : Drawing) (hp : precheck (readConfig a) = none)
    (he : ∃ c ∈ cs, (checkEmpty c).isSome) :
    invoke h lib true cs a old = ([.check (stateArgs a), .checkError], old) := by
  simp [invoke, hp, he]

theorem hit_preserves (h : Key → Nat) (lib : Bool) (cs : List Check) (a : Args) (old : Drawing)
    (hp : precheck (readConfig a) = none) (hc : ∀ c ∈ cs, checkEmpty c = none)
    (hit : sameState h old.cache a = true) :
    invoke h lib true cs a old = ([.check (stateArgs a), .hit], old) := by
  have ok : cs.any (fun c => (checkEmpty c).isSome) = false := by simpa using hc
  simp only [invoke, hp, ok, hit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem miss_redraw_order (h : Key → Nat) (lib : Bool) (cs : List Check) (a : Args) (old : Drawing)
    (hp : precheck (readConfig a) = none) (hc : ∀ c ∈ cs, checkEmpty c = none)
    (miss : sameState h old.cache a = false) :
    invoke h lib true cs a old =
      let start := [Event.check (stateArgs a), .clear, .munge a, .delete]
      match resolve (readConfig a) with
      | .empty => (start ++ [.clean, .save (stateArgs a)], save h lib a none)
      | .ready r => (start ++ [.draw r, .clean, .save (stateArgs a)], save h lib a (some r))
      | e => (start ++ [.failed e], ⟨none, old.cache.map (fun c => ⟨c.version,none,c.snapshot⟩),
          old.parameters⟩) := by
  have ok : cs.any (fun c => (checkEmpty c).isSome) = false := by simpa using hc
  unfold invoke
  simp only [hp, ok, miss, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases resolve (readConfig a) <;> rfl

theorem save_exact (h : Key → Nat) (a : Args) (g : Option Resolved) :
    save h false a g = ⟨g, some ⟨.numbers "double" 1 1 [3], some (h (stateArgs a)),
      some (stateArgs a)⟩, some (stateArgs a)⟩ ∧
    save h true a g = ⟨g, none, some (stateArgs a)⟩ ∧
    sameState h (save h false a g).cache a = true ∧
    sameState h (save h true a g).cache a = false := by
  simp [save, sameState, scalar, Value.isequalNumber]

theorem invalidated_misses (h : Key → Nat) (a : Args) (old : Drawing) :
    sameState h (invalidate old).cache a = false ∧
    (invalidate old).parameters = old.parameters ∧ (invalidate old).graph = old.graph := by
  cases hc : old.cache <;> simp [invalidate, sameState, hc]

theorem mask_table_exact :
    maskTable.map (fun t => (t.1,t.2.1)) =
      [("n_busses","0"),("n_bits","8"),("num_float_vec","1"),("bin_pts","0"),
       ("dtypes","0"),("misc","off"),("floating_point","off"),("float_type","single"),
       ("frac_width","0"),("exp_width","0"),("add_latency","1"),("first_stage_hdl","on"),
       ("adder_imp","Behavioral")] ∧
    (maskTable.filter fun t => !t.2.2.1).map Prod.fst = ["misc","first_stage_hdl","adder_imp"] ∧
    (maskTable.filter fun t => !t.2.2.2).map Prod.fst = ["float_type","frac_width","exp_width"] :=
  by decide

theorem expansion_step (i used : Nat) (a : Lane) (xs : List Lane) :
    firstLaneError i used (a :: xs) =
      if 9007199254740992 < used + a.width.toNat then some (i,.totalWidth)
      else if a.width ≤ 0 then some (i,.nonpositiveWidth)
      else if a.width < a.bp then some (i,.binaryPointAboveWidth)
      else if ¬ (a.dtype = 0 ∨ a.dtype = 1 ∨ a.dtype = 2 ∨ a.dtype = 9) then
        some (i,.invalidArithmeticType)
      else if a.dtype = 2 ∧ (a.width ≠ 1 ∨ a.bp ≠ 0) then some (i,.invalidBooleanFormat)
      else firstLaneError (i+1) (used + a.width.toNat) xs := by
  simp only [firstLaneError,laneError,show (2:Nat)^53 = 9007199254740992 by decide]
  split_ifs <;> rfl

theorem resolved_fields (p : Config) (n : Normalized) (xs : List Lane) :
    makeResolved p n xs = ⟨p.nBusses.toNat, xs, p.addLatency.toNat, n.floating, n.exponent,
      n.fraction, p.firstStageHdl, p.adderImp, p.misc, n.custom⟩ := rfl

theorem resolution_order (p : Config) :
    resolve p =
      match precheck p with
      | some err => .rejected err
      | none =>
        if p.nBusses = 0 ∨ p.nBusses = 1 then .empty
        else finish p (normalized p) (makeLanes (normalized p) (componentCount (normalized p))) := by
  unfold resolve
  cases precheck p <;> rfl

theorem child_validation_order (p : Config) (n : Normalized) (xs : List Lane) :
    finish p n xs =
      if p.nBusses < 0 then .negativeBusCount
      else match firstLaneError 0 0 xs with
      | some (i,e) => .childError i e
      | none =>
        if p.addLatency < 0 ∧ p.nBusses ≤ 9007199254740992 then .adderError .latency
        else match Casper.Blocks.AdderTreeFamily.validation (childConfig (makeResolved p n xs)) with
          | some e => .adderError e
          | none => .ready (makeResolved p n xs) := by
  unfold finish
  rw [show (2:Int)^53 = 9007199254740992 by decide]
  split
  · rfl
  cases firstLaneError 0 0 xs with
  | some e => rfl
  | none =>
    dsimp only
    split
    · rfl
    cases Casper.Blocks.AdderTreeFamily.validation (childConfig (makeResolved p n xs)) <;> rfl

theorem child_config_exact (r : Resolved) :
    childConfig r = ⟨r.nBusses, r.latency, r.firstStageHdl, r.adderImp, false, r.floating,
      if r.custom then 2 else 1, r.exponent, r.fraction⟩ := rfl

theorem no_missing_expansion_port (r : Resolved) (hr : r.Valid) :
    r.lanes.filter (fun a => a.dtype != 9) = r.lanes ∧
    ∀ bus < r.nBusses, ∀ j < r.lanes.length,
      (⟨.expand bus, j+1, .adder j, bus+2⟩ : Wire) ∈ dataWires r := by
  exact ⟨List.filter_eq_self.mpr (fun a ha => by simp [(hr.lanesOK a ha).2]),
    fun bus hb j hj => every_component_connected r bus j hb hj⟩

theorem requests_exact (r : Resolved) :
    expandRequests r = (List.range r.nBusses).map (fun i => ⟨i,r.lanes,true,true,false,true⟩) ∧
    childRequests r = (List.range r.lanes.length).map (childRequest r) ∧
    inputNodes r = (List.range r.nBusses).map Node.dataIn ++ (if r.misc then [.miscIn] else []) ∧
    outputNodes r = [.dataOut] ++ (if r.misc then [.miscOut] else []) ∧
    miscDelayRequests r = (if r.misc then [miscDelayRequest r] else []) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem wires_exact (r : Resolved) :
    wires r =
      (List.range r.nBusses).map (fun b => ⟨.dataIn b,1,.expand b,1⟩) ++
      (List.range r.lanes.length).map (fun j => ⟨.zeroSync,1,.adder j,1⟩) ++
      (List.range r.lanes.length).flatMap (fun j =>
        (List.range r.nBusses).map (fun b => ⟨.expand b,j+1,.adder j,b+2⟩)) ++
      (List.range r.lanes.length).map (fun j => ⟨.adder j,2,.pack,j+1⟩) ++
      [⟨.pack,1,.dataOut,1⟩] ++
      (if r.misc then [⟨.miscIn,1,.miscDelay,1⟩,⟨.miscDelay,1,.miscOut,1⟩] else []) := rfl

theorem disabled_descriptors_ignored (p : Config) (hf : p.floatFlag.enabled = true)
    (w b d : List Int) (vectors : Bool) :
    resolve {p with widths := w, binPts := b, dtypes := d, vectors := vectors} = resolve p := by
  have hn : normalized {p with widths := w, binPts := b, dtypes := d, vectors := vectors} =
      normalized p := by simp [normalized, hf]
  simp only [resolve, precheck, hn, finish, makeResolved]

theorem mask_default_empty : resolve maskDefaults = .empty := by decide
theorem one_bus_not_identity : resolve { maskDefaults with nBusses := 1 } = .empty := by decide

theorem rejected_examples :
    resolve {maskDefaults with floatFlag := .text "on", floatType := 2} = .rejected .exponent ∧
    resolve {maskDefaults with nBusses := 1, floatFlag := .text "on", floatType := 2, expWidth := 4} = .rejected .fraction ∧
    resolve {maskDefaults with nBusses := 2, vectors := false, dtypes := [9]} = .rejected .nonvector ∧
    resolve {maskDefaults with nBusses := 3, widths := [0,1,2], dtypes := [0,9]} =
      .rejected (.dtype 2 9) ∧
    resolve {maskDefaults with nBusses := 2, widths := [8,8], binPts := [0,0,0]} =
      .rejected (.shape 2 3 1) ∧
    resolve {maskDefaults with nBusses := 2, widths := [], binPts := [], dtypes := []} =
      .rejected .emptyRepetition ∧
    resolve {maskDefaults with floatFlag := .text "on", numFloatVec := -1} = .empty ∧
    resolve {maskDefaults with nBusses := 2, floatFlag := .text "on", numFloatVec := -1} =
      .rejected (.shape 0 1 1) := by decide

theorem child_error_examples :
    resolve {maskDefaults with nBusses := -1} = .negativeBusCount ∧
    resolve {maskDefaults with nBusses := 2, addLatency := -1} = .adderError .latency ∧
    resolve {maskDefaults with nBusses := 2, widths := [1,9007199254740992]} =
      .childError 1 .totalWidth ∧
    resolve {maskDefaults with nBusses := 2, widths := [0]} = .childError 0 .nonpositiveWidth ∧
    resolve {maskDefaults with nBusses := 2, binPts := [9]} = .childError 0 .binaryPointAboveWidth ∧
    resolve {maskDefaults with nBusses := 2, dtypes := [2]} = .childError 0 .invalidBooleanFormat ∧
    resolve {maskDefaults with nBusses := 2, floatFlag := .text "on", floatType := 2, expWidth := 4, fracWidth := 24} = .adderError .normalize := by decide

theorem fixed_configuration_witness :
    resolve fallbackDefaults = .ready ⟨5,[⟨8,6,0⟩,⟨7,6,1⟩,⟨3,2,0⟩,⟨4,2,1⟩],
      1,false,8,24,false,"Fabric",true,false⟩ ∧
    resolve {maskDefaults with nBusses := 2, widths := [1,4], dtypes := [2,0], addLatency := 0} =
      .ready ⟨2,[⟨1,0,2⟩,⟨4,0,0⟩],0,false,8,24,true,"Behavioral",false,false⟩ := by decide

theorem floating_configuration_witness :
    resolve {maskDefaults with nBusses := 3, floatFlag := .text "on", numFloatVec := 2, dtypes := [9,9,9], vectors := false} =
      .ready ⟨3,[⟨32,0,0⟩,⟨32,0,0⟩],1,true,8,24,true,"Behavioral",false,false⟩ ∧
    resolve {maskDefaults with nBusses := 4, floatFlag := .text "on", floatType := 2, expWidth := 5, fracWidth := 11, addLatency := 0, misc := true} =
      .ready ⟨4,[⟨16,0,0⟩],0,true,5,11,true,"Behavioral",true,true⟩ := by decide

/-- The child's offset accumulator includes every preceding width. -/
theorem expansion_success_iff (xs : List Lane) (i used : Nat) (hu : used ≤ 2^53) :
    firstLaneError i used xs = none ↔
      (∀ a ∈ xs, a.Valid) ∧ used + (xs.map (fun a => a.width.toNat)).sum ≤ 2^53 := by
  induction xs generalizing i used with
  | nil => simpa [firstLaneError] using hu
  | cons a xs ih =>
    simp only [firstLaneError, List.forall_mem_cons, List.map_cons, List.sum_cons]
    split
    · simp only [reduceCtorEq, false_iff]
      omega
    next h =>
      cases ha : laneError a with
      | some e =>
        have he : ¬ a.Valid := by rw [← laneError_none_iff, ha]; simp
        simp [he]
      | none =>
        have hv := (laneError_none_iff a).mp ha
        simp [ih _ _ (le_of_not_gt h), hv, Nat.add_assoc]

/-- Arbitrary mixed lanes and counts. The inherited adder bounds are on
the requested width pair, independently of the numerical specification. -/
theorem ready_of_parameters (p : Config) (hn : 2 ≤ p.nBusses) (hu : p.nBusses ≤ 2^53)
    (hl : 0 ≤ p.addLatency) (ht : p.addLatency ≤ 2^53)
    (hp : precheck p = none)
    (hf : (normalized p).custom = true →
      4 ≤ p.expWidth ∧ p.expWidth ≤ 16 ∧ 4 ≤ p.fracWidth ∧ p.fracWidth ≤ 64 ∧
      p.fracWidth.toNat + 3 ≤ 2 ^ (p.expWidth.toNat - 1))
    (hv : ∀ a ∈ makeLanes (normalized p) (componentCount (normalized p)), a.Valid)
    (hw : ((makeLanes (normalized p) (componentCount (normalized p))).map
      (fun a => a.width.toNat)).sum ≤ 2^53) :
    resolve p = .ready (makeResolved p (normalized p)
      (makeLanes (normalized p) (componentCount (normalized p)))) := by
  have he := (expansion_success_iff _ 0 0 (by decide)).mpr ⟨hv, by simpa using hw⟩
  have hc (xs : List Lane) : Casper.Blocks.AdderTreeFamily.validation
      (childConfig (makeResolved p (normalized p) xs)) = none := by
    rw [Casper.Blocks.AdderTreeFamily.validation_exact]
    simp only [childConfig, makeResolved, Int.toNat_of_nonneg (by omega : 0 ≤ p.nBusses),
      Int.toNat_of_nonneg hl]
    refine ⟨by omega, by omega, hl, by omega, ?_⟩
    intro hflo hc
    have ht' : (normalized p).custom = true := by
      cases eq : (normalized p).custom <;> simp [eq] at hc ⊢
    have hh := hf ht'
    have hm : p.floatFlag.enabled = true ∧ p.floatType = 2 := by
      cases h : p.floatFlag.enabled <;> simp [normalized,h] at ht' ⊢
      exact ht'
    rw [custom_normalization p hm.1 hm.2]
    exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, fun _ => hh⟩
  simp [resolve, hp, show ¬(p.nBusses = 0 ∨ p.nBusses = 1) by omega, finish, he, hc,
    show ¬ p.nBusses < 0 by omega, not_lt.mpr hl]

theorem cache_round_trip (h : Key → Nat) (a : Args) (old : Drawing) (r : Resolved)
    (hr : resolve (readConfig a) = .ready r) (miss : sameState h old.cache a = false) :
    (invoke h false true [] a old).2 = save h false a (some r) ∧
    invoke h false true [] a (invoke h false true [] a old).2 =
      ([.check (stateArgs a), .hit], save h false a (some r)) := by
  have hp : precheck (readConfig a) = none := by
    cases he : precheck (readConfig a) with
    | none => rfl
    | some e => simp [resolve, he] at hr
  rw [miss_redraw_order h false [] a old hp (by simp) miss]
  simp only [hr]
  exact ⟨trivial, hit_preserves _ _ _ _ _ hp (by simp) (save_exact h a (some r)).2.2.1⟩

theorem selector_examples :
    (Value.text "custom").selector = 2 ∧ (Value.text "single").selector = 1 ∧
    (Value.text "2").selector = 1 ∧ (Value.text "Custom").selector = 1 ∧
    (Value.other "double" [1,1] "NaN").selector = 1 := by decide

theorem shape_exact (w b d : Nat) :
    compatibleLengths w b d ↔
      let k := max w (max b d)
      (w = 1 ∨ w = k) ∧ (b = 1 ∨ b = k) ∧ (d = 1 ∨ d = k) := by
  simp only [compatibleLengths, or_comm]

theorem child_reuse (parent : String) (found : List (String × Nat)) (sameRef force : Bool) :
    Casper.Blocks.AdderTreeFamily.childAction parent found sameRef force =
      match ((found.filter (fun c => decide (c.1 = parent))).map Prod.snd).eraseDups with
      | [] => .create
      | [id] => if sameRef = false ∧ force = false then .replace id else .keep id
      | _ => .conflict := Casper.Blocks.AdderTreeFamily.reuse_exact _ _ _ _

/-- Evaluated child mask fields in reuse_block order, excluding layout.
The library callback subsequently reads all nine fields in its own order. -/
def childOverrides (r : Resolved) (i : Nat) : Args :=
  let c := childRequest r i
  [("n_inputs", scalar c.nInputs), ("csp_latency", scalar c.latency),
   ("floating_point", .text (if c.floatingAssignment.getD false then "on" else "off"))] ++
  (if r.floating then
    [("float_type", .text (c.floatTypeAssignment.getD "")),
     ("exp_width", scalar (c.exponentAssignment.getD 0)),
     ("frac_width", scalar (c.fractionAssignment.getD 0))] else []) ++
  [("adder_imp", .text c.adderImp), ("first_stage_hdl", .text (if c.firstStageHdl then "on" else "off"))]

theorem child_overrides_exact (r : Resolved) (i : Nat) :
    childOverrides r i =
      [("n_inputs",scalar r.nBusses),("csp_latency",scalar r.latency)] ++
      (if r.floating then
        [("floating_point",.text "on"),("float_type",.text (if r.custom then "custom" else "single")),
         ("exp_width",scalar r.exponent),("frac_width",scalar r.fraction)]
       else [("floating_point",.text "off")]) ++
      [("adder_imp",.text r.adderImp),("first_stage_hdl",.text (if r.firstStageHdl then "on" else "off"))] := by
  cases hf : r.floating <;> simp [childOverrides, childRequest, hf]

theorem config_ignores_disabled (a : Args) (f : Value) (hf : f.flag.enabled = true)
    (w b d : Value) :
    resolve (readConfig (("floating_point",f)::("n_bits",w)::("bin_pts",b)::("dtypes",d)::a)) =
      resolve (readConfig (("floating_point",f)::a)) := by
  have h : (readConfig (("floating_point",f)::a)).floatFlag.enabled = true := by
    simpa [readConfig,field,firstArg] using hf
  exact disabled_descriptors_ignored _ h w.data b.data d.data (w.vector && b.vector && d.vector)

end Casper.BusAdderTree
