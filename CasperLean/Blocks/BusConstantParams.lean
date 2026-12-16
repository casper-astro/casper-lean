import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Notation

/-!
# Resolved bus_constant descriptors at xzackli/mlib_devel@6989d899

The list interface receives vectors after column-major reshape. The typed
callback below retains shape and the original, unreplicated values. Empty
values take priority. A bad type reports the first one-based source index
before any component-size check or change to the editor.
-/

namespace Casper.Blocks

inductive BusConstantKind where
  | unsigned | signed | boolean
  deriving DecidableEq, Repr

structure BusConstantRequest where
  valueText : String
  nBits : ℤ
  binPt : ℤ
  kind : BusConstantKind
  deriving DecidableEq, Repr

structure BusConstantP where
  values : List String
  nBits : List ℤ
  binPts : List ℤ
  types : List ℤ
  deriving Repr

inductive BusConstantPlan where
  | empty
  | dimensionError
  | arithError (index : Nat)
  | draw (requests : List BusConstantRequest)
  deriving DecidableEq, Repr

/-- Maximum of the four source lengths (`comp_in`, initializer line 91). -/
def busConstantCount (p : BusConstantP) : Nat :=
  max p.values.length (max p.nBits.length (max p.binPts.length p.types.length))

/-- For nonempty values, the source's sorted-unique length check is precisely
scalar or maximum-length in all four fields. In particular an empty metadata
vector cannot pass this predicate when values is nonempty. -/
def busConstantDimensions (p : BusConstantP) : Prop :=
  (p.values.length = 1 ∨ p.values.length = busConstantCount p) ∧
  (p.nBits.length = 1 ∨ p.nBits.length = busConstantCount p) ∧
  (p.binPts.length = 1 ∨ p.binPts.length = busConstantCount p) ∧
  (p.types.length = 1 ∨ p.types.length = busConstantCount p)

instance (p : BusConstantP) : Decidable (busConstantDimensions p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Literal shape of the source's `unique`/size check (lines 84–89), independent
of the scalar/full-length criterion used by the executable planner. -/
def busConstantUniqueDimensions (a b c d : Nat) : Prop :=
  let u := [a, b, c, d].eraseDups.mergeSort (· ≤ ·)
  ¬ (u.length > 2 ∨ (u.length = 2 ∧ u.head? ≠ some 1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem busConstantFourLengths (a b c d : Nat) :
    ((a = 1 ∨ a = max a (max b (max c d))) ∧
     (b = 1 ∨ b = max a (max b (max c d))) ∧
     (c = 1 ∨ c = max a (max b (max c d))) ∧
     (d = 1 ∨ d = max a (max b (max c d)))) ↔
      busConstantUniqueDimensions a b c d := by
  -- Partition by equality of the four symbolic lengths, never by sample values.
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;>
    by_cases hbc : b = c <;> by_cases hbd : b = d <;> by_cases hcd : c = d
  all_goals simp_all [busConstantUniqueDimensions, List.eraseDups_cons,
    List.mergeSort_pair, Bool.beq_eq_decide_eq, eq_comm]
  all_goals simp_all [Nat.max_def]
  all_goals split_ifs <;> simp_all <;> omega

/-- The planner's dimension predicate is equivalent to the source's literal
sorted-unique check for every four vector lengths, including all zero lengths. -/
theorem busConstantDimensions_source (p : BusConstantP) :
    busConstantDimensions p ↔ busConstantUniqueDimensions
      p.values.length p.nBits.length p.binPts.length p.types.length := by
  exact busConstantFourLengths p.values.length p.nBits.length p.binPts.length p.types.length

/-- Scalar replication, otherwise unchanged linear indexing. The default is
unreachable on accepted dimensions and in-range component indices. -/
def busConstantAt {α : Type} (xs : List α) (i : Nat) (fallback : α) : α :=
  xs.getD (if xs.length = 1 then 0 else i) fallback

/-- The only three assignments to `arith_type` in the source. -/
def busConstantDecodeKind (tag : ℤ) : Option BusConstantKind :=
  if tag = 0 then some .unsigned
  else if tag = 1 then some .signed
  else if tag = 2 then some .boolean
  else none

theorem busConstantDecodeKind_none_iff (tag : ℤ) :
    busConstantDecodeKind tag = none ↔ tag ≠ 0 ∧ tag ≠ 1 ∧ tag ≠ 2 := by
  by_cases h0 : tag = 0 <;> by_cases h1 : tag = 1 <;> by_cases h2 : tag = 2 <;>
    simp [busConstantDecodeKind, h0, h1, h2]

def busConstantInvalid (tag : ℤ) : Bool :=
  (busConstantDecodeKind tag).isNone

def busConstantBadLane (p : BusConstantP) : Option Nat :=
  p.types.findIdx? busConstantInvalid

theorem busConstantBadLane_none (p : BusConstantP) :
    busConstantBadLane p = none ↔ ∀ t ∈ p.types, t = 0 ∨ t = 1 ∨ t = 2 := by
  simp [busConstantBadLane,
    busConstantInvalid, ← Bool.not_eq_true, busConstantDecodeKind_none_iff, imp_iff_not_or]

theorem busConstantBadLane_first (p : BusConstantP) (i : Nat) :
    busConstantBadLane p = some i ↔ ∃ hi : i < p.types.length,
      (p.types[i] ≠ 0 ∧ p.types[i] ≠ 1 ∧ p.types[i] ≠ 2) ∧
      ∀ j, (hj : j < i) → p.types[j] = 0 ∨ p.types[j] = 1 ∨ p.types[j] = 2 := by
  rw [busConstantBadLane, List.findIdx?_eq_some_iff_findIdx_eq]
  by_cases hi : i < p.types.length
  · simp [hi, List.findIdx_eq hi, busConstantInvalid, ← Bool.not_eq_true,
      busConstantDecodeKind_none_iff, imp_iff_not_or]
  · simp [hi]

structure BusConstantRow where
  valueText : String
  nBits : ℤ
  binPt : ℤ
  typeCode : ℤ
  deriving DecidableEq, Repr

def busConstantRows (p : BusConstantP) : List BusConstantRow :=
  (List.range (busConstantCount p)).map fun i =>
    ⟨busConstantAt p.values i "", busConstantAt p.nBits i 0,
      busConstantAt p.binPts i 0, busConstantAt p.types i 0⟩

/-- Decoding is pointwise. The guard below excludes the fallback on every
lane before constructing any requests. -/
def busConstantRequests (rows : List BusConstantRow) : List BusConstantRequest :=
  rows.map fun r => ⟨r.valueText, r.nBits, r.binPt,
    (busConstantDecodeKind r.typeCode).getD .unsigned⟩

def busConstantPlan (p : BusConstantP) : BusConstantPlan :=
  if p.values = [] then .empty
  else match busConstantBadLane p with
    | some i => .arithError (i+1)
    | none => if busConstantDimensions p then .draw (busConstantRequests (busConstantRows p))
              else .dimensionError

def busConstantLibraryDefaults : BusConstantP := ⟨[], [8], [7], [1]⟩

def busConstantInitializerDefaults : BusConstantP :=
  ⟨["1", "1", "1"], [8, 8, 1], [7, 0, 0], [1, 0, 2]⟩

@[simp] theorem busConstantAt_singleton {α : Type} (x fallback : α) (i : Nat) :
    busConstantAt [x] i fallback = x := by
  simp [busConstantAt]

theorem busConstantAt_full {α : Type} (xs : List α) (i : Nat) (fallback : α)
    (h : xs.length ≠ 1) : busConstantAt xs i fallback = xs.getD i fallback := by
  simp [busConstantAt, h]

/-- Accepted broadcast dimensions cannot read a synthetic default value. -/
theorem busConstantAt_no_fallback {α : Type} (xs : List α) (n i : Nat)
    (fallback : α) (hd : xs.length = 1 ∨ xs.length = n) (hi : i < n) :
    ∃ j, ∃ hj : j < xs.length, busConstantAt xs i fallback = xs[j]'hj := by
  let j := if xs.length = 1 then 0 else i
  have hj : j < xs.length := by
    unfold j
    split <;> omega
  refine ⟨j, hj, ?_⟩
  change xs.getD j fallback = xs[j]
  exact (List.getElem_eq_getD fallback).symm

@[simp] theorem busConstantDecodeKind_unsigned : busConstantDecodeKind 0 = some .unsigned := rfl
@[simp] theorem busConstantDecodeKind_signed : busConstantDecodeKind 1 = some .signed := rfl
@[simp] theorem busConstantDecodeKind_boolean : busConstantDecodeKind 2 = some .boolean := rfl

@[simp] theorem busConstantRows_length (p : BusConstantP) :
    (busConstantRows p).length = busConstantCount p := by simp [busConstantRows]

@[simp] theorem busConstantRequests_length (rows : List BusConstantRow) :
    (busConstantRequests rows).length = rows.length := by simp [busConstantRequests]

theorem busConstantRequests_cons (r : BusConstantRow) (rs : List BusConstantRow) :
    busConstantRequests (r :: rs) =
      ⟨r.valueText, r.nBits, r.binPt, (busConstantDecodeKind r.typeCode).getD .unsigned⟩ ::
      busConstantRequests rs := rfl

theorem busConstantRequests_valid_head (kind : BusConstantKind)
    (r : BusConstantRow) (rs : List BusConstantRow) (h : busConstantDecodeKind r.typeCode = some kind) :
    busConstantRequests (r :: rs) = ⟨r.valueText, r.nBits, r.binPt, kind⟩ ::
      busConstantRequests rs := by rw [busConstantRequests_cons, h]; rfl

theorem busConstantRequests_metadata (rows : List BusConstantRow) :
    (busConstantRequests rows).map (fun r => (r.valueText, r.nBits, r.binPt)) =
      rows.map (fun r => (r.valueText, r.nBits, r.binPt)) := by
  simp [busConstantRequests, Function.comp_def]

theorem busConstantPlan_empty_iff (p : BusConstantP) :
    busConstantPlan p = .empty ↔ p.values = [] := by
  cases h : busConstantBadLane p <;> by_cases hd : busConstantDimensions p <;>
    by_cases he : p.values = [] <;> simp [busConstantPlan, he, h, hd]

theorem busConstantPlan_dimensionError_iff (p : BusConstantP) :
    busConstantPlan p = .dimensionError ↔ p.values ≠ [] ∧
      (∀ t ∈ p.types, t = 0 ∨ t = 1 ∨ t = 2) ∧
      ¬busConstantUniqueDimensions p.values.length p.nBits.length p.binPts.length p.types.length := by
  rw [← busConstantDimensions_source, ← busConstantBadLane_none]
  cases h : busConstantBadLane p <;> by_cases hd : busConstantDimensions p <;>
    by_cases he : p.values = [] <;> simp [busConstantPlan, he, h, hd]

theorem busConstantPlan_arithError_iff (p : BusConstantP) (i : Nat) :
    busConstantPlan p = .arithError i ↔
      p.values ≠ [] ∧ ∃ j, busConstantBadLane p = some j ∧ i = j+1 := by
  cases h : busConstantBadLane p <;> by_cases hd : busConstantDimensions p <;>
    by_cases he : p.values = [] <;> simp [busConstantPlan, he, h, hd, eq_comm]

theorem busConstantPlan_draw_iff (p : BusConstantP) (requests : List BusConstantRequest) :
    busConstantPlan p = .draw requests ↔
      p.values ≠ [] ∧ busConstantDimensions p ∧
      (∀ t ∈ p.types, t = 0 ∨ t = 1 ∨ t = 2) ∧
      busConstantRequests (busConstantRows p) = requests := by
  rw [← busConstantBadLane_none]
  cases h : busConstantBadLane p <;> by_cases hd : busConstantDimensions p <;>
    by_cases he : p.values = [] <;> simp [busConstantPlan, he, h, hd]

theorem busConstantPlan_partition (p : BusConstantP) :
    busConstantPlan p = .empty ∨ busConstantPlan p = .dimensionError ∨
    (∃ i, busConstantPlan p = .arithError i) ∨
      ∃ requests, busConstantPlan p = .draw requests := by
  cases busConstantPlan p <;> simp

theorem busConstantCount_positive (p : BusConstantP) (h : p.values ≠ []) :
    0 < busConstantCount p := by
  have hp : 0 < p.values.length := List.length_pos_iff.mpr h
  exact Nat.lt_of_lt_of_le hp (Nat.le_max_left _ _)

/-- Every drawn source plan contains exactly the maximum parameter-vector
length, which is strictly positive. Successful output is never an empty witness. -/
theorem busConstantPlan_draw_length (p : BusConstantP) (requests : List BusConstantRequest)
    (h : busConstantPlan p = .draw requests) :
    requests.length = busConstantCount p ∧ 0 < requests.length := by
  obtain ⟨hv, _, _, hr⟩ := (busConstantPlan_draw_iff p requests).mp h
  rw [← hr, busConstantRequests_length, busConstantRows_length]
  exact ⟨rfl, busConstantCount_positive p hv⟩

/-- Missing metadata is rejected before any attempted `repmat`, provided the
values are nonempty. The empty-values early return has higher priority. -/
theorem busConstantPlan_missing_metadata (p : BusConstantP) (hv : p.values ≠ [])
    (hm : p.nBits = [] ∨ p.binPts = [] ∨ p.types = []) :
    busConstantPlan p = .dimensionError ∨ ∃ i, busConstantPlan p = .arithError i := by
  rcases busConstantPlan_partition p with h | h | h | ⟨rs, h⟩
  · exact (hv ((busConstantPlan_empty_iff p).mp h)).elim
  · exact Or.inl h
  · exact Or.inr h
  have hp := busConstantCount_positive p hv
  obtain ⟨_, ⟨_, hw, hb, ht⟩, _⟩ := (busConstantPlan_draw_iff p rs).mp h
  rcases hm with hm | hm | hm
  · simp [hm] at hw
    omega
  · simp [hm] at hb
    omega
  · simp [hm] at ht
    omega

theorem busConstantPlan_productive (p : BusConstantP) (hv : p.values ≠ [])
    (hd : busConstantDimensions p) (hk : ∀ t ∈ p.types, t = 0 ∨ t = 1 ∨ t = 2) :
    ∃ requests, busConstantPlan p = .draw requests ∧
      requests.length = busConstantCount p ∧ 0 < requests.length := by
  have h := (busConstantPlan_draw_iff p _).mpr ⟨hv, hd, hk, rfl⟩
  exact ⟨_, h, busConstantPlan_draw_length _ _ h⟩

def BusConstantKind.tag : BusConstantKind → ℤ
  | .unsigned => 0
  | .signed => 1
  | .boolean => 2

@[simp] theorem busConstantDecodeKind_tag (kind : BusConstantKind) :
    busConstantDecodeKind kind.tag = some kind := by
  cases kind <;> rfl

/-- A productive source configuration for every positive component count, every
arithmetic kind, every constant literal and every requested integer format. -/
def busConstantUniform (n : Nat) (valueText : String) (nBits binPt : ℤ)
    (kind : BusConstantKind) : BusConstantP :=
  ⟨List.replicate n valueText, [nBits], [binPt], [kind.tag]⟩

theorem busConstantUniform_count (n : Nat) (hn : 0 < n) (valueText : String)
    (nBits binPt : ℤ) (kind : BusConstantKind) :
    busConstantCount (busConstantUniform n valueText nBits binPt kind) = n := by
  simp [busConstantUniform, busConstantCount, Nat.max_eq_left (show 1 ≤ n by omega)]

theorem busConstantUniform_dimensions (n : Nat) (hn : 0 < n) (valueText : String)
    (nBits binPt : ℤ) (kind : BusConstantKind) :
    busConstantDimensions (busConstantUniform n valueText nBits binPt kind) := by
  unfold busConstantDimensions
  rw [busConstantUniform_count n hn]
  simp [busConstantUniform]

theorem busConstantUniform_productive (n : Nat) (hn : 0 < n) (valueText : String)
    (nBits binPt : ℤ) (kind : BusConstantKind) :
    ∃ requests, busConstantPlan (busConstantUniform n valueText nBits binPt kind) =
      .draw requests ∧ requests.length = n ∧ 0 < requests.length := by
  have hv : (busConstantUniform n valueText nBits binPt kind).values ≠ [] := by
    simp [busConstantUniform, List.replicate_eq_nil_iff, Nat.ne_of_gt hn]
  have hd := busConstantUniform_dimensions n hn valueText nBits binPt kind
  have hk : ∀ t ∈ (busConstantUniform n valueText nBits binPt kind).types,
      t = 0 ∨ t = 1 ∨ t = 2 := by
    cases kind <;> simp [busConstantUniform, BusConstantKind.tag]
  simpa [busConstantUniform_count n hn] using busConstantPlan_productive _ hv hd hk

/-- Every output request is decoded from its own original scalar or vector
element, including its type. The equality fixes the complete lane inventory. -/
theorem busConstantPlan_lane (p : BusConstantP) (rs : List BusConstantRequest)
    (h : busConstantPlan p = .draw rs) (i : Nat) (hi : i < rs.length) :
    rs[i].valueText = p.values.getD (if p.values.length = 1 then 0 else i) "" ∧
    rs[i].nBits = p.nBits.getD (if p.nBits.length = 1 then 0 else i) 0 ∧
    rs[i].binPt = p.binPts.getD (if p.binPts.length = 1 then 0 else i) 0 ∧
    rs[i].kind.tag = p.types.getD (if p.types.length = 1 then 0 else i) 0 := by
  have hn := (busConstantPlan_draw_length p rs h).1
  obtain ⟨_, hd, hv, rfl⟩ := (busConstantPlan_draw_iff p rs).mp h
  obtain ⟨j, hj, he⟩ := busConstantAt_no_fallback p.types _ i 0 hd.2.2.2 (by omega)
  simp only [busConstantRequests, busConstantRows, List.getElem_map, List.getElem_range]
  refine ⟨rfl, rfl, rfl, ?_⟩
  change ((busConstantDecodeKind (busConstantAt p.types i 0)).getD .unsigned).tag =
    busConstantAt p.types i 0
  rw [he]
  rcases hv _ (List.getElem_mem hj) with h0 | h1 | h2
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl

theorem busConstantPlan_library_defaults :
    busConstantPlan busConstantLibraryDefaults = .empty := by decide

theorem busConstantPlan_initializer_defaults :
    busConstantPlan busConstantInitializerDefaults = .draw
      [⟨"1", 8, 7, .signed⟩, ⟨"1", 8, 0, .unsigned⟩, ⟨"1", 1, 0, .boolean⟩] := by decide

theorem busConstantPlan_boundary_witnesses :
    busConstantPlan ⟨[], [], [7, 3], [-1]⟩ = .empty ∧
    busConstantPlan ⟨["1"], [], [0], [1]⟩ = .dimensionError ∧
    busConstantPlan ⟨["1", "2"], [8, 9, 10], [0], [1]⟩ = .dimensionError ∧
    busConstantPlan ⟨["1"], [-7], [-3], [9]⟩ = .arithError 1 ∧
    busConstantPlan ⟨["a", "b", "c", "d"], [-7], [-3], [1, 9, 0, 9]⟩ = .arithError 2 ∧
    busConstantPlan ⟨["a", "b"], [4,5,6], [-1], [0, 1, -2]⟩ = .arithError 3 := by decide

end Casper.Blocks
