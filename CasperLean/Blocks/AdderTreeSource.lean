/- Adjacent pairs, common enable and checked packed floating lanes at ae0a1f9e. -/
import CasperLean.Mathlib
import CasperLean.Blocks.AdderTreeDepthLemmas

namespace Casper.Blocks.AdderTreeFamily

/-- Numeric mask resolution is external. Signed integers retain all raw cases. -/
structure SourceConfig where
  nInputs : Int := 2
  latency : Int := 1
  firstStageHdl : Bool := true
  adderImp : String := "Fabric"
  dvalidEn : Bool := false
  floatingPoint : Bool := false
  floatType : Int := 1
  expWidth : Int := 0
  fracWidth : Int := 0
  deriving DecidableEq, Repr

def maskDefaults : SourceConfig := {}

/-- The fallback's raw float_type string is 'single'; this records its numeric
resolution as 1, not a proof that MATLAB resolves the fallback that way. -/
def fallbackDefaults : SourceConfig :=
  { nInputs := 3, firstStageHdl := false, expWidth := 8, fracWidth := 24 }

def selectedFraction (p : SourceConfig) : Int :=
  if p.floatingPoint && p.floatType == 2 then p.fracWidth else 24

def selectedExponent (p : SourceConfig) : Int :=
  if p.floatingPoint && p.floatType == 2 then p.expWidth else 8

def packedWidth (p : SourceConfig) : Option Nat :=
  if p.floatingPoint && p.floatType == 2 then some (p.expWidth + p.fracWidth).toNat else none

def gate (p : SourceConfig) : Bool := p.dvalidEn && decide (0 < p.latency)

inductive DrawError where
  | mask | count | latency | exponent | fraction | normalize | unresolved | empty | duplicate | child
  deriving DecidableEq, Repr

/-- Nonintegral, nonreal, nonfinite and nonscalar fields are rejected at decoding.
These are the ordered checks on the remaining integral fields. -/
def validation (p : SourceConfig) : Option DrawError :=
  if p.nInputs ≤ 0 ∨ 2^53 < p.nInputs then some .count
  else if p.latency < 0 ∨ 2^53 < p.latency then some .latency
  else if p.floatingPoint && p.floatType == 2 then
    if p.expWidth ≤ 0 ∨ 2147483647 < p.expWidth then some .exponent
    else if p.fracWidth ≤ 0 ∨ 2147483647 < p.fracWidth then some .fraction
    else if p.nInputs = 1 then none
    else if p.expWidth < 4 ∨ 16 < p.expWidth then some .exponent
    else if p.fracWidth < 4 ∨ 64 < p.fracWidth then some .fraction
    else if p.expWidth.toNat < Nat.clog 2 (p.fracWidth.toNat + 3) + 1 then some .normalize
    else none
  else none

theorem validation_exact (p : SourceConfig) :
    validation p = none ↔
    1 ≤ p.nInputs ∧ p.nInputs ≤ 9007199254740992 ∧
    0 ≤ p.latency ∧ p.latency ≤ 9007199254740992 ∧
    (p.floatingPoint = true → p.floatType = 2 →
      1 ≤ p.expWidth ∧ p.expWidth < 2147483648 ∧ 1 ≤ p.fracWidth ∧ p.fracWidth < 2147483648 ∧
      (2 ≤ p.nInputs → 4 ≤ p.expWidth ∧ p.expWidth ≤ 16 ∧
        4 ≤ p.fracWidth ∧ p.fracWidth ≤ 64 ∧
        p.fracWidth.toNat + 3 ≤ 2 ^ (p.expWidth.toNat - 1))) := by
  rw [← Nat.clog_le_iff_le_pow (by decide : 1 < (2:Nat))]
  unfold validation
  simp only [Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> simp_all <;> grind

theorem reject_count (p : SourceConfig) (h : p.nInputs ≤ 0 ∨ 9007199254740992 < p.nInputs) :
    validation p = some .count := ite_eq_left h

theorem reject_latency (p : SourceConfig) (hn : 1 ≤ p.nInputs ∧ p.nInputs ≤ 9007199254740992)
    (h : p.latency < 0 ∨ 9007199254740992 < p.latency) : validation p = some .latency := by
  unfold validation
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem custom_width_exact (p : SourceConfig) :
    packedWidth p = (if p.floatingPoint = true ∧ p.floatType = 2
      then some (p.expWidth + p.fracWidth).toNat else none) ∧
    selectedFraction p = (if p.floatingPoint = true ∧ p.floatType = 2 then p.fracWidth else 24) ∧
    selectedExponent p = (if p.floatingPoint = true ∧ p.floatType = 2 then p.expWidth else 8) := by
  simp [packedWidth, selectedFraction, selectedExponent]

structure AddSettings where
  latency : Int
  enabled : Bool
  behavioral : Bool
  hardware : String
  deriving DecidableEq, Repr

def addSettings (p : SourceConfig) (first : Bool) : AddSettings :=
  { latency := p.latency
    enabled := gate p
    behavioral := if first then (p.adderImp == "on" || p.firstStageHdl)
      else p.adderImp == "Behavioral"
    hardware := if p.adderImp == "Behavioral" then "Fabric" else p.adderImp }

theorem settings_exact (p : SourceConfig) (first : Bool) :
    addSettings p first = ⟨p.latency, decide (p.dvalidEn = true ∧ 0 < p.latency),
      if first then (if p.adderImp = "on" then true else p.firstStageHdl)
      else decide (p.adderImp = "Behavioral"),
      if p.adderImp = "Behavioral" then "Fabric" else p.adderImp⟩ := by
  by_cases h : p.adderImp = "on" <;> simp [addSettings, gate, h, Bool.beq_eq_decide_eq]

/-- Data expression. A checked cast includes the unsigned raw conversion and Assert.
The singleton's separate assertion sink is represented in the physical graph. -/
inductive SourceTree where
  | input (lane : Nat)
  | add (settings : AddSettings) (left right : SourceTree)
  | delay (latency : Int) (enabled : Bool) (data : SourceTree)
  | floatCast (binPt : Int) (width : Option Nat) (data : SourceTree)
  | unsignedCast (data : SourceTree)
  deriving DecidableEq, Repr

def SourceTree.lanes : SourceTree → List Nat
  | .input i => [i]
  | .add _ a b => a.lanes ++ b.lanes
  | .delay _ _ a | .floatCast _ _ a | .unsignedCast a => a.lanes

/-- Whether any odd-tail `Delay` node appears anywhere in the tree. -/
def SourceTree.hasDelay : SourceTree → Bool
  | .input _ => false
  | .delay _ _ _ => true
  | .add _ a b => a.hasDelay || b.hasDelay
  | .floatCast _ _ a | .unsignedCast a => a.hasDelay

/-- Left-to-right list of `(lane, castAtStage1)` for every leaf in the tree:
`true` when the leaf is directly wrapped in `floatCast`, `false` when uncast. -/
def SourceTree.leafCastWrapped : SourceTree → List (Nat × Bool)
  | .input i => [(i, false)]
  | .floatCast _ _ (.input i) => [(i, true)]
  | .floatCast _ _ a => a.leafCastWrapped
  | .add _ a b => a.leafCastWrapped ++ b.leafCastWrapped
  | .delay _ _ a | .unsignedCast a => a.leafCastWrapped

def firstInput (p : SourceConfig) (first : Bool) (x : SourceTree) : SourceTree :=
  if p.floatingPoint && first then .floatCast (selectedFraction p) (packedWidth p) x else x

@[simp] theorem firstInput_lanes (p : SourceConfig) (first : Bool) (x : SourceTree) :
    (firstInput p first x).lanes = x.lanes := by
  simp only [firstInput]
  split <;> rfl

@[simp] theorem firstInput_hasDelay (p : SourceConfig) (first : Bool) (x : SourceTree) :
    (firstInput p first x).hasDelay = x.hasDelay := by
  simp only [firstInput]
  split <;> rfl

def sourceStage (p : SourceConfig) (first : Bool) : List SourceTree → List SourceTree
  | [] => []
  | [a] => [.delay p.latency (gate p) (firstInput p first a)]
  | a :: b :: rest =>
      .add (addSettings p first) (firstInput p first a) (firstInput p first b) ::
        sourceStage p first rest

theorem sourceStage_length (p : SourceConfig) (first : Bool) (xs : List SourceTree) :
    (sourceStage p first xs).length = (xs.length + 1) / 2 := by
  induction xs using sourceStage.induct with
  | case1 => simp [sourceStage]
  | case2 => simp [sourceStage]
  | case3 a b rest h =>
      simp only [sourceStage, List.length_cons] at h ⊢
      omega

theorem sourceStage_lanes (p : SourceConfig) (first : Bool) (xs : List SourceTree) :
    (sourceStage p first xs).flatMap SourceTree.lanes = xs.flatMap SourceTree.lanes := by
  induction xs using sourceStage.induct with
  | case1 => rfl
  | case2 => simp [sourceStage, SourceTree.lanes]
  | case3 a b rest ih =>
      simp [sourceStage, SourceTree.lanes, ih, List.append_assoc]

theorem sourceStage_nonempty (p : SourceConfig) (first : Bool) (xs : List SourceTree)
    (h : xs ≠ []) : sourceStage p first xs ≠ [] := by
  have hl := sourceStage_length p first xs
  have hx : 0 < xs.length := List.length_pos_iff.mpr h
  intro he
  simp only [he, List.length_nil] at hl
  omega

theorem sourceStage_any_hasDelay (p : SourceConfig) (first : Bool) (xs : List SourceTree) :
    (sourceStage p first xs).any SourceTree.hasDelay =
      (xs.any SourceTree.hasDelay || decide (xs.length % 2 = 1)) := by
  induction xs using sourceStage.induct with
  | case1 => simp [sourceStage]
  | case2 a => simp [sourceStage, SourceTree.hasDelay]
  | case3 a b rest ih =>
      simp only [sourceStage, List.any_cons, SourceTree.hasDelay, firstInput_hasDelay,
        List.length_cons, ih]
      have hdec : decide ((rest.length + 1 + 1) % 2 = 1) = decide (rest.length % 2 = 1) := by
        have : (rest.length + 1 + 1) % 2 = 1 ↔ rest.length % 2 = 1 := by omega
        exact decide_eq_decide.mpr this
      rw [hdec]
      cases a.hasDelay <;> cases b.hasDelay <;> cases rest.any SourceTree.hasDelay <;>
        cases decide (rest.length % 2 = 1) <;> rfl

theorem sourceStage_false_leafCastWrapped (p : SourceConfig) (xs : List SourceTree) :
    (sourceStage p false xs).flatMap SourceTree.leafCastWrapped =
      xs.flatMap SourceTree.leafCastWrapped := by
  induction xs using sourceStage.induct with
  | case1 => rfl
  | case2 a => simp [sourceStage, firstInput, SourceTree.leafCastWrapped]
  | case3 a b rest ih =>
      simp [sourceStage, firstInput, SourceTree.leafCastWrapped, ih, List.append_assoc]

theorem sourceStage_float_first_leafCastWrapped (p : SourceConfig) (hf : p.floatingPoint = true)
    (ns : List Nat) :
    (sourceStage p true (ns.map SourceTree.input)).flatMap SourceTree.leafCastWrapped =
      ns.map (fun i => (i, true)) := by
  induction ns using List.twoStepInduction with
  | nil => rfl
  | singleton a => simp [sourceStage, firstInput, hf, SourceTree.leafCastWrapped]
  | cons_cons a b rest ih =>
      simp [sourceStage, firstInput, hf, SourceTree.leafCastWrapped, ih]

def reduceSource (p : SourceConfig) (first : Bool) (xs : List SourceTree) :
    Option SourceTree :=
  match xs with
  | [] => none
  | [a] => some a
  | a :: b :: rest => reduceSource p false (sourceStage p first (a :: b :: rest))
termination_by xs.length
decreasing_by
  rw [sourceStage_length]
  simp only [List.length_cons]
  omega

/-- Wiring preserves every lane occurrence and its order. Temporal alignment
under stalls is deliberately not inferred from this structural result. -/
theorem reduceSource_lanes (p : SourceConfig) (first : Bool) (xs : List SourceTree)
    (h : xs ≠ []) :
    ∃ tree, reduceSource p first xs = some tree ∧
      tree.lanes = xs.flatMap SourceTree.lanes := by
  suffices H : ∀ n (first : Bool) (xs : List SourceTree), xs.length = n → xs ≠ [] →
      ∃ tree, reduceSource p first xs = some tree ∧
        tree.lanes = xs.flatMap SourceTree.lanes from H _ first xs rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro first xs hn h
    rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact False.elim (h rfl)
    · exact ⟨a, by rw [reduceSource], by simp⟩
    · have hlt : (sourceStage p first (a :: b :: rest)).length < n := by
        rw [← hn, sourceStage_length]
        simp only [List.length_cons]
        omega
      obtain ⟨tree, ht, hl⟩ := ih _ hlt false
        (sourceStage p first (a :: b :: rest)) rfl
        (sourceStage_nonempty p first _ (by simp))
      refine ⟨tree, ?_, ?_⟩
      · rw [reduceSource]
        exact ht
      · rw [hl, sourceStage_lanes]

theorem reduceSource_false_leafCastWrapped (p : SourceConfig) (xs : List SourceTree)
    (tree : SourceTree) (ht : reduceSource p false xs = some tree) :
    tree.leafCastWrapped = xs.flatMap SourceTree.leafCastWrapped := by
  suffices H : ∀ n (xs : List SourceTree) (tree : SourceTree), xs.length = n →
      reduceSource p false xs = some tree →
      tree.leafCastWrapped = xs.flatMap SourceTree.leafCastWrapped from H _ xs tree rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs tree _hn ht
    rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [reduceSource] at ht; cases ht
    · rw [reduceSource] at ht; cases ht; simp
    · rw [reduceSource] at ht
      have hlt : (sourceStage p false (a :: b :: rest)).length < n := by
        rw [← _hn, sourceStage_length]; simp; omega
      rw [ih _ hlt _ _ rfl ht, sourceStage_false_leafCastWrapped]

private theorem pow2_div_two_iff {n : Nat} (_hn : 2 ≤ n) (heven : n % 2 = 0) :
    (∃ k, n = 2 ^ k) ↔ (∃ k, n / 2 = 2 ^ k) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk; omega
    | succ m =>
        refine ⟨m, ?_⟩
        rw [hk, Nat.pow_succ]
        omega
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [Nat.pow_succ]
    omega

private theorem odd_not_pow2 {n : Nat} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    ¬ ∃ k, n = 2 ^ k := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk; omega
  | succ m =>
      rw [Nat.pow_succ] at hk
      omega

theorem reduceSource_hasDelay_iff (p : SourceConfig) (first : Bool) (xs : List SourceTree)
    (tree : SourceTree) (ht : reduceSource p first xs = some tree) :
    tree.hasDelay = false ↔ (xs.any SourceTree.hasDelay = false ∧ ∃ k, xs.length = 2 ^ k) := by
  suffices H : ∀ n (first : Bool) (xs : List SourceTree) (tree : SourceTree), xs.length = n →
      reduceSource p first xs = some tree →
      (tree.hasDelay = false ↔ (xs.any SourceTree.hasDelay = false ∧ ∃ k, xs.length = 2 ^ k)) from
    H _ first xs tree rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro first xs tree hn ht
    rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [reduceSource] at ht; cases ht
    · rw [reduceSource] at ht; cases ht
      simp only [List.any_cons, List.any_nil, Bool.or_false, List.length_singleton]
      exact ⟨fun h => ⟨h, 0, rfl⟩, fun h => h.1⟩
    · rw [reduceSource] at ht
      have hlen_ge : 2 ≤ (a :: b :: rest).length := by simp
      have hlt : (sourceStage p first (a :: b :: rest)).length < n := by
        rw [← hn, sourceStage_length]; simp; omega
      rw [ih _ hlt false _ _ rfl ht, sourceStage_any_hasDelay, sourceStage_length]
      by_cases hodd : (a :: b :: rest).length % 2 = 1
      · have hnotpow : ¬ ∃ k, (a :: b :: rest).length = 2 ^ k := odd_not_pow2 hlen_ge hodd
        have hdec : decide ((a :: b :: rest).length % 2 = 1) = true := decide_eq_true hodd
        rw [hdec, Bool.or_true]
        constructor
        · intro h; cases h.1
        · intro h; exact False.elim (hnotpow h.2)
      · have heven : (a :: b :: rest).length % 2 = 0 := by omega
        have hdiv : ((a :: b :: rest).length + 1) / 2 = (a :: b :: rest).length / 2 := by omega
        rw [hdiv]
        have hdec : decide ((a :: b :: rest).length % 2 = 1) = false := decide_eq_false hodd
        rw [hdec, Bool.or_false]
        rw [pow2_div_two_iff hlen_ge heven]

/-- The shape generator below validation. -/
def dataSource (p : SourceConfig) (n : Nat) : Option SourceTree :=
  (reduceSource p true ((List.range n).map SourceTree.input)).map fun tree =>
    if p.floatingPoint && 1 < n then .unsignedCast tree else tree

theorem dataSource_lanes (p : SourceConfig) (n : Nat) (hn : 0 < n) :
    ∃ tree, dataSource p n = some tree ∧ tree.lanes = List.range n := by
  have hx : (List.range n).map SourceTree.input ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_map, List.length_range, List.length_nil] at this
    omega
  obtain ⟨tree, ht, hl⟩ := reduceSource_lanes p true _ hx
  have hl' : tree.lanes = List.range n := by
    simpa [List.flatMap_map, SourceTree.lanes, Function.comp_def] using hl
  unfold dataSource
  rw [ht, Option.map_some]
  split
  · exact ⟨.unsignedCast tree, rfl, hl'⟩
  · exact ⟨tree, rfl, hl'⟩

theorem dataSource_one (p : SourceConfig) :
    dataSource p 1 = some (.input 0) := by
  simp [dataSource, List.range_succ, reduceSource]

/-- Exact characterization of when `adder_tree_init.m` draws zero odd-tail `Delay` blocks:
precisely when the input count `n` is a power of two. Every non-power-of-two count
contains at least one odd-tail `Delay`. -/
theorem dataSource_no_delay_iff_pow2 (p : SourceConfig) (n : Nat) (tree : SourceTree)
    (ht : dataSource p n = some tree) :
    tree.hasDelay = false ↔ ∃ k, n = 2 ^ k := by
  unfold dataSource at ht
  cases hr : reduceSource p true ((List.range n).map SourceTree.input) with
  | none => simp [hr] at ht
  | some inner =>
      simp only [hr, Option.map_some, Option.some.injEq] at ht
      have hsame : tree.hasDelay = inner.hasDelay := by
        rw [← ht]
        split <;> rfl
      rw [hsame, reduceSource_hasDelay_iff p true _ inner hr]
      have hany : ((List.range n).map SourceTree.input).any SourceTree.hasDelay = false := by
        simp [List.any_map, Function.comp_def, SourceTree.hasDelay]
      simp [hany]

/-- For every input count `n ≥ 2` in floating-point mode, every single leaf
is wrapped in Stage-1 `Reinterpret(Floating-point, selectedFraction p)`. -/
theorem floating_all_cast (p : SourceConfig) (hf : p.floatingPoint = true)
    (n : Nat) (hn : 2 ≤ n) :
    ∃ tree, dataSource p n = some (.unsignedCast tree) ∧
      tree.leafCastWrapped = (List.range n).map (fun i => (i, true)) := by
  obtain ⟨a, b, rest, hrange⟩ : ∃ a b rest, List.range n = a :: b :: rest := by
    cases h : List.range n with
    | nil =>
        have := congrArg List.length h; simp at this; omega
    | cons a tail =>
        cases tail with
        | nil =>
            have := congrArg List.length h; simp at this; omega
        | cons b rest => exact ⟨a, b, rest, rfl⟩
  have h1 : 1 < n := by omega
  have hne : (sourceStage p true ((List.range n).map SourceTree.input)) ≠ [] := by
    apply sourceStage_nonempty
    rw [hrange]; simp
  obtain ⟨tree, ht, _⟩ := reduceSource_lanes p false
    (sourceStage p true ((List.range n).map SourceTree.input)) hne
  have hred : reduceSource p true ((List.range n).map SourceTree.input) = some tree := by
    rw [hrange]
    simp only [List.map_cons]
    rw [reduceSource]
    simpa [hrange] using ht
  refine ⟨tree, ?_, ?_⟩
  · simp [dataSource, hred, hf, h1]
  · rw [reduceSource_false_leafCastWrapped p _ tree ht,
        sourceStage_float_first_leafCastWrapped p hf (List.range n)]

def sourceForConfig (p : SourceConfig) : Option SourceTree :=
  if validation p = none then dataSource p p.nInputs.toNat else none

theorem rejected_no_source (p : SourceConfig) (h : validation p ≠ none) :
    sourceForConfig p = none := ite_eq_right h

/-- Pairing depth equals the least covering exponent, MATLAB nextpow2. -/
def sourceStages : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => sourceStages ((n + 3) / 2) + 1
decreasing_by omega

theorem sourceStages_one : sourceStages 1 = 0 := by rw [sourceStages]

theorem sourceStages_step (n : Nat) (h : 2 ≤ n) :
    sourceStages n = sourceStages ((n + 1) / 2) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [sourceStages]

theorem sourceStages_pow2 (k : Nat) : sourceStages (2 ^ k) = k := by
  induction k with
  | zero => exact sourceStages_one
  | succ k ih =>
      have hk := Nat.one_le_two_pow (n := k)
      rw [sourceStages_step _ (by rw [Nat.pow_succ]; omega),
        show (2 ^ (k + 1) + 1) / 2 = 2 ^ k by rw [Nat.pow_succ]; omega, ih]

theorem stages_exact (n : Nat) : sourceStages n = Nat.clog 2 n := by
  match n with
  | 0 => rw [sourceStages]; decide
  | 1 => rw [sourceStages]; decide
  | m+2 =>
    rw [sourceStages, stages_exact, Nat.clog_of_one_lt (by decide : 1 < (2:Nat)) (by omega : 1 < m+2)]
    congr 2
termination_by n
decreasing_by omega

theorem stages_minimal (n k : Nat) : sourceStages n ≤ k ↔ n ≤ 2^k := by
  rw [stages_exact, Nat.clog_le_iff_le_pow (by decide : 1 < (2:Nat))]

theorem stages_boundary : sourceStages (2^49+1) = 50 := by
  have a := (stages_minimal (2^49+1) 50).2 (by decide)
  have b := mt (stages_minimal (2^49+1) 49).1 (by decide)
  omega

def syncDelayLatency (p : SourceConfig) : Int :=
  (sourceStages p.nInputs.toNat : Int) * p.latency

theorem syncDelayLatency_expWidth_unused (p : SourceConfig) (e : Int) :
    syncDelayLatency { p with expWidth := e } = syncDelayLatency p := rfl

theorem total_latency_exact (p : SourceConfig) :
    syncDelayLatency p = (Nat.clog 2 p.nInputs.toNat : Int) * p.latency := by
  rw [syncDelayLatency, stages_exact]

theorem sourceForConfig_lanes (p : SourceConfig) (h : validation p = none) :
    ∃ tree, sourceForConfig p = some tree ∧ tree.lanes = List.range p.nInputs.toNat := by
  have hn := ((validation_exact p).mp h).1
  simpa [sourceForConfig, h] using dataSource_lanes p p.nInputs.toNat (by omega)

theorem floating_three_source (p : SourceConfig) (hf : p.floatingPoint = true) :
    dataSource p 3 = some (.unsignedCast
      (.add (addSettings p false)
        (.add (addSettings p true)
          (.floatCast (selectedFraction p) (packedWidth p) (.input 0))
          (.floatCast (selectedFraction p) (packedWidth p) (.input 1)))
        (.delay p.latency (gate p) (.floatCast (selectedFraction p) (packedWidth p) (.input 2))))) := by
  simp [dataSource, List.range_succ, reduceSource, sourceStage, firstInput, hf]

theorem resolved_count_partition (p : SourceConfig) :
    p.nInputs < 0 ∨ p.nInputs = 0 ∨ p.nInputs = 1 ∨ 1 < p.nInputs := by omega

theorem resolved_latency_partition (p : SourceConfig) :
    p.latency < 0 ∨ p.latency = 0 ∨ 0 < p.latency := by omega

theorem negative_count_retained (n : Int) (hn : n < 0) :
    ({ maskDefaults with nInputs := n } : SourceConfig).nInputs < 0 := hn

theorem custom_fraction (p : SourceConfig)
    (hf : p.floatingPoint = true) (hc : p.floatType = 2) :
    selectedFraction p = p.fracWidth := by simp [selectedFraction, hf, hc]

theorem fixed_fraction (p : SourceConfig) (hf : p.floatingPoint = false) :
    selectedFraction p = 24 := by simp [selectedFraction, hf]

theorem source_defaults_differ :
    maskDefaults.nInputs = 2 ∧ fallbackDefaults.nInputs = 3 ∧
    maskDefaults.firstStageHdl = true ∧ fallbackDefaults.firstStageHdl = false ∧
    maskDefaults.expWidth = 0 ∧ fallbackDefaults.expWidth = 8 ∧
    maskDefaults.fracWidth = 0 ∧ fallbackDefaults.fracWidth = 24 := by decide

/-! ## Physical numbering after pruning obsolete inports -/

inductive PortId where
  | sync
  | dvIn
  | din (lane : Nat)  -- zero-based index; physical name is `din(lane+1)`
  | syncOut
  | dout
  deriving DecidableEq, Repr

def PortId.name : PortId → String
  | .sync => "sync"
  | .dvIn => "dv_in"
  | .din i => "din" ++ toString (i + 1)
  | .syncOut => "sync_out"
  | .dout => "dout"

structure PortRequest where
  port : PortId
  explicitPort : Option Nat
  deriving DecidableEq, Repr

def dinPorts (n : Nat) : List PortId := (List.range n).map PortId.din

def desiredInputs (p : SourceConfig) (n : Nat) : List PortId :=
  (if p.dvalidEn then [.dvIn] else []) ++ [.sync] ++ dinPorts n

def inportRequests (p : SourceConfig) (n : Nat) : List PortRequest :=
  (desiredInputs p n).zipIdx.map fun pair => ⟨pair.1, some (pair.2 + 1)⟩

def outportRequests : List PortRequest := [⟨.syncOut, some 1⟩, ⟨.dout, some 2⟩]

def obsoleteInputs (initial : List PortId) (p : SourceConfig) (n : Nat) : List PortId :=
  initial.filter (fun i => !(desiredInputs p n).contains i)

/-- Each active name is explicitly assigned its final ordinal, regardless of prior position. -/
def simulinkResolveInports (_initial : List PortId) (p : SourceConfig) (n : Nat) : List PortId :=
  (inportRequests p n).map PortRequest.port

def simulinkResolveOutports (_initial : List PortId) : List PortId :=
  outportRequests.map PortRequest.port

def libraryTemplateInports : List PortId := [.sync, .din 0, .din 1]
def libraryTemplateOutports : List PortId := [.syncOut, .dout]

theorem named_ports (i : Nat) :
    [PortId.dvIn.name, PortId.sync.name, (PortId.din i).name, PortId.syncOut.name, PortId.dout.name] =
    ["dv_in", "sync", "din" ++ toString (i+1), "sync_out", "dout"] := rfl

theorem physical_inputs (old : List PortId) (p : SourceConfig) (n : Nat) :
    simulinkResolveInports old p n =
      (if p.dvalidEn then [.dvIn, .sync] else [.sync]) ++ (List.range n).map PortId.din := by
  simp only [simulinkResolveInports, inportRequests, List.map_map, Function.comp_def]
  rw [List.zipIdx_map_fst]
  cases hd : p.dvalidEn <;> simp [desiredInputs, hd, dinPorts]

/-- Explicit output ordinals override any order inherited from a previous draw. -/
theorem physical_outputs (old : List PortId) :
    simulinkResolveOutports old = [.syncOut, .dout] := rfl

theorem numbering_exact (p : SourceConfig) (n k : Nat) :
    (inportRequests p n)[k]? =
      ((if p.dvalidEn then [.dvIn, .sync] else [.sync]) ++ (List.range n).map PortId.din)[k]?.map
        (fun v => ⟨v, some (k+1)⟩) ∧
    outportRequests = [⟨.syncOut, some 1⟩, ⟨.dout, some 2⟩] := by
  refine ⟨?_, rfl⟩
  simp only [inportRequests, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add, Option.map_map, Function.comp_def]
  cases hd : p.dvalidEn <;> simp [desiredInputs, hd, dinPorts]

theorem obsolete_exact (old : List PortId) (p : SourceConfig) (n : Nat) (v : PortId) :
    v ∈ obsoleteInputs old p n ↔ v ∈ old ∧ v ≠ .sync ∧ (v = .dvIn → p.dvalidEn = false) ∧
      ∀ i < n, v ≠ .din i := by
  cases hd : p.dvalidEn <;> cases v <;> simp [obsoleteInputs, desiredInputs, dinPorts, hd] <;> grind

/-- Pruning visits obsolete inputs in discovery order, including repeated names. -/
theorem obsolete_inputs_order (old : List PortId) (p : SourceConfig) (n : Nat) :
    obsoleteInputs old p n = old.filter (fun v => match v with
      | .sync => false
      | .dvIn => !p.dvalidEn
      | .din i => decide (n ≤ i)
      | .syncOut | .dout => true) := by
  unfold obsoleteInputs
  congr 1
  funext v
  cases hd : p.dvalidEn <;> cases v <;> simp [desiredInputs, dinPorts, hd] <;> grind

theorem resolved_inports_fresh_disabled (p : SourceConfig) (hd : p.dvalidEn = false) (n : Nat) :
    simulinkResolveInports [] p n = .sync :: dinPorts n := by
  simp [physical_inputs, hd, dinPorts]

theorem enabled_inputs_all (old : List PortId) (p : SourceConfig) (hd : p.dvalidEn = true) (n : Nat) :
    simulinkResolveInports old p n = .dvIn :: .sync :: dinPorts n := by
  simp [physical_inputs, hd, dinPorts]

theorem resolved_inports_fresh_enabled_multi (p : SourceConfig) (hd : p.dvalidEn = true)
    (n : Nat) (_hn : 2 ≤ n) :
    simulinkResolveInports [] p n = .dvIn :: .sync :: dinPorts n := enabled_inputs_all _ _ hd _

theorem resolved_inports_fresh_enabled_one (p : SourceConfig) (hd : p.dvalidEn = true) :
    simulinkResolveInports [] p 1 = [.dvIn, .sync, .din 0] := by
  rw [enabled_inputs_all _ _ hd]; rfl

theorem resolved_outports_always :
    simulinkResolveOutports [] = [.syncOut, .dout] ∧
    simulinkResolveOutports libraryTemplateOutports = [.syncOut, .dout] :=
  ⟨physical_outputs _, physical_outputs _⟩

/-! ## Complete resolved configuration partition -/

/-- Exhaustive 7-way partition of EVERY resolved `SourceConfig` (all 9 mask fields). -/
theorem sourceConfig_partition (p : SourceConfig) :
    (p.nInputs ≤ 0) ∨
    (0 < p.nInputs ∧ p.latency < 0) ∨
    (p.nInputs = 1 ∧ 0 ≤ p.latency) ∨
    (2 ≤ p.nInputs ∧ 0 ≤ p.latency ∧ p.floatingPoint = false ∧ p.dvalidEn = false) ∨
    (2 ≤ p.nInputs ∧ 0 ≤ p.latency ∧ p.floatingPoint = false ∧ p.dvalidEn = true) ∨
    (2 ≤ p.nInputs ∧ 0 ≤ p.latency ∧ p.floatingPoint = true ∧ p.nInputs % 2 = 0) ∨
    (2 ≤ p.nInputs ∧ 0 ≤ p.latency ∧ p.floatingPoint = true ∧ p.nInputs % 2 = 1) := by
  by_cases hn0 : p.nInputs ≤ 0
  · exact Or.inl hn0
  · by_cases hl0 : p.latency < 0
    · exact Or.inr (Or.inl ⟨by omega, hl0⟩)
    · by_cases hn1 : p.nInputs = 1
      · exact Or.inr (Or.inr (Or.inl ⟨hn1, by omega⟩))
      · rcases Bool.eq_false_or_eq_true p.floatingPoint with hf | hf
        · have hmod : p.nInputs % 2 = 0 ∨ p.nInputs % 2 = 1 := by omega
          rcases hmod with he | ho
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hf, he⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hf, ho⟩)))))
        · rcases Bool.eq_false_or_eq_true p.dvalidEn with hd | hd
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hf, hd⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hf, hd⟩)))

/-! ## Evaluated name/value arguments and the shipped regression loader -/

/-- Numeric scalars retain class. Other values have class, shape and a canonical
payload under isequaln, including typed empties and non-integral arguments. -/
inductive Argument where
  | number (cls : String) (value : Int)
  | logical (value : Bool)
  | text (value : String)
  | other (cls : String) (shape : List Nat) (payload : String)
  deriving DecidableEq, Repr

abbrev Arguments := List (String × Argument)

def directDefaults : Arguments :=
  [("n_inputs", .number "double" 3), ("csp_latency", .number "double" 1),
   ("first_stage_hdl", .text "off"), ("adder_imp", .text "Fabric"),
   ("dvalid_en", .text "off"), ("floating_point", .text "off"),
   ("float_type", .text "single"), ("exp_width", .number "double" 8),
   ("frac_width", .number "double" 24)]

def firstValue (name : String) (args : Arguments) : Option Argument :=
  (args.find? (fun kv => kv.1 == name)).map Prod.snd

theorem first_value_exact (k : String) (v : Argument) (args : Arguments) (name : String) :
    firstValue name ((k,v) :: args) = (if k = name then some v else firstValue name args) ∧
    firstValue name [] = none := by
  by_cases h : k = name <;> simp [firstValue, h, Bool.beq_eq_decide_eq]

def fieldValue (a : Arguments) (k : String) : Argument :=
  ((firstValue k a).or (firstValue k directDefaults)).getD (.other "double" [1,1] "NaN")

/-- -1 is a rejection sentinel only for the four validated natural fields.
Unused fields retain their original values in the drawing key. -/
def integral : Argument → Int
  | .number _ n => n
  | .logical b => if b then 1 else 0
  | _ => -1

def checkbox : Argument → Bool
  | .text s => s == "on"
  | .number _ n => n == 1
  | .logical b => b
  | .other .. => false

def customSelector : Argument → Bool
  | .text s => s == "custom"
  | .number _ n => n == 2
  | _ => false

theorem parse_scalars (v : Argument) :
    (checkbox v = true ↔ v = .text "on" ∨ v = .logical true ∨ ∃ cls, v = .number cls 1) ∧
    (customSelector v = true ↔ v = .text "custom" ∨ ∃ cls, v = .number cls 2) ∧
    integral v = (match v with
      | .logical true => 1 | .logical false => 0 | .number _ i => i | _ => -1) := by
  cases v <;> simp [checkbox, customSelector, integral]
  rename_i b
  cases b <;> rfl

def readConfig (args : Arguments) : SourceConfig :=
  let get := fieldValue args
  { nInputs := integral (get "n_inputs")
    latency := integral ((firstValue "csp_latency" args).getD
      ((firstValue "latency" args).getD (get "csp_latency")))
    firstStageHdl := get "first_stage_hdl" == .text "on"
    adderImp := match get "adder_imp" with | .text s => s | _ => ""
    dvalidEn := checkbox (get "dvalid_en")
    floatingPoint := checkbox (get "floating_point")
    floatType := if customSelector (get "float_type") then 2 else 1
    expWidth := integral (get "exp_width")
    fracWidth := integral (get "frac_width") }

theorem read_config_exact (a : Arguments) :
    readConfig a =
      ⟨integral ((firstValue "n_inputs" a).getD (.number "double" 3)),
       integral ((firstValue "csp_latency" a).getD
         ((firstValue "latency" a).getD (.number "double" 1))),
       decide (firstValue "first_stage_hdl" a = some (.text "on")),
       (match firstValue "adder_imp" a with
        | none => "Fabric" | some (.text s) => s | _ => ""),
       checkbox ((firstValue "dvalid_en" a).getD (.text "off")),
       checkbox ((firstValue "floating_point" a).getD (.text "off")),
       if customSelector ((firstValue "float_type" a).getD (.text "single")) then 2 else 1,
       integral ((firstValue "exp_width" a).getD (.number "double" 8)),
       integral ((firstValue "frac_width" a).getD (.number "double" 24))⟩ := by
  have d (k : String) (v : Argument) (h : firstValue k directDefaults = some v) :
      fieldValue a k = (firstValue k a).getD v := by
    unfold fieldValue
    rw [h]
    cases firstValue k a <;> rfl
  unfold readConfig
  dsimp only
  rw [d "n_inputs" (.number "double" 3) (by decide), d "csp_latency" (.number "double" 1) (by decide),
    d "first_stage_hdl" (.text "off") (by decide), d "adder_imp" (.text "Fabric") (by decide),
    d "dvalid_en" (.text "off") (by decide), d "floating_point" (.text "off") (by decide),
    d "float_type" (.text "single") (by decide), d "exp_width" (.number "double" 8) (by decide),
    d "frac_width" (.number "double" 24) (by decide)]
  simp only [SourceConfig.mk.injEq, true_and, and_true, Bool.beq_eq_decide_eq]
  refine ⟨?_, ?_, ?_⟩
  · cases firstValue "csp_latency" a <;> cases firstValue "latency" a <;> rfl
  · cases firstValue "first_stage_hdl" a <;> simp
  · rcases firstValue "adder_imp" a with _ | ⟨_ | _ | _ | _⟩ <;> rfl

theorem direct_default_config : readConfig [] = fallbackDefaults := by decide

/-- MaskValues order, effective Evaluate and Enabled bits, and callback ownership. -/
def maskTable : List (String × String × String × Bool × Bool × Bool) :=
  [("n_inputs","edit","2",true,true,false), ("csp_latency","edit","1",true,true,false),
   ("adder_imp","popup","Fabric",false,true,false), ("first_stage_hdl","checkbox","on",false,true,false),
   ("floating_point","checkbox","off",true,true,true), ("dvalid_en","checkbox","off",true,true,false),
   ("float_type","radiobutton","single",true,false,true), ("frac_width","edit","0",true,false,false),
   ("exp_width","edit","0",true,false,false)]

def maskCall : Arguments :=
  [("n_inputs", .number "double" 2), ("csp_latency", .number "double" 1),
   ("adder_imp", .text "Fabric"), ("dvalid_en", .logical false), ("floating_point", .logical false),
   ("float_type", .number "double" 1), ("exp_width", .number "double" 0),
   ("frac_width", .number "double" 0), ("first_stage_hdl", .text "on")]

def maskValues : List (String × String) := maskTable.map fun p => (p.1, p.2.2.1)

def callbackEnables (floatingChanged : Bool) (floating kind : String) (oldType : Bool) :
    Bool × Bool × Bool :=
  let custom := (kind == "custom") && (!floatingChanged || floating == "on")
  (if floatingChanged then floating == "on" else oldType, custom, custom)

theorem callbacks_exact (fp ft : String) (old : Bool) :
    callbackEnables true fp ft old =
      (decide (fp = "on"), decide (fp = "on" ∧ ft = "custom"), decide (fp = "on" ∧ ft = "custom")) ∧
    callbackEnables false fp ft old =
      (old, decide (ft = "custom"), decide (ft = "custom")) := by
  simp [callbackEnables, Bool.beq_eq_decide_eq, Bool.and_comm]

theorem mask_disclosure :
    maskValues = [("n_inputs","2"), ("csp_latency","1"), ("adder_imp","Fabric"),
      ("first_stage_hdl","on"), ("floating_point","off"), ("dvalid_en","off"),
      ("float_type","single"), ("frac_width","0"), ("exp_width","0")] ∧
    maskTable.map (fun p => p.2.1) =
      ["edit","edit","popup","checkbox","checkbox","checkbox","radiobutton","edit","edit"] ∧
    maskTable.map (fun p => p.2.2.2) =
      [(true,true,false),(true,true,false),(false,true,false),(false,true,false),
       (true,true,true),(true,true,false),(true,false,true),(true,false,false),(true,false,false)] ∧
    maskCall.map Prod.fst = ["n_inputs","csp_latency","adder_imp","dvalid_en","floating_point",
      "float_type","exp_width","frac_width","first_stage_hdl"] ∧ readConfig maskCall = maskDefaults ∧
    maskDefaults = ⟨2,1,true,"Fabric",false,false,1,0,0⟩ ∧
    libraryTemplateInports = [.sync,.din 0,.din 1] ∧ libraryTemplateOutports = [.syncOut,.dout] := by
  decide

/-- The mask has distinct names. Each lookup models the loader's update
of one MaskValues slot. Non-char conversions are supplied by mat2str. -/
def loadSlot (render : Argument → String) (name : String) (old : String) : Arguments → String
  | [] => old
  | (k,v) :: xs =>
    let next := if k = name then (match v with | .text s => s | _ => render v) else old
    loadSlot render name next xs

def loadMask (render : Argument → String) (args : Arguments) : List (String × String) :=
  maskValues.map fun kv => (kv.1, loadSlot render kv.1 kv.2 args)

theorem loader_omitted (render : Argument → String) (args : Arguments)
    (k old : String) (hm : (k,old) ∈ maskValues) (h : k ∉ args.map Prod.fst) :
    (k,old) ∈ loadMask render args := by
  refine List.mem_map.mpr ⟨(k,old), hm, ?_⟩
  suffices loadSlot render k old args = old by simp [this]
  induction args with
  | nil => rfl
  | cons a args ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [loadSlot, Ne.symm h.1, ih h.2]

theorem loader_last (render : Argument → String) (a : Arguments) (k old : String) (v : Argument) :
    loadSlot render k old (a ++ [(k,v)]) =
      match v with | .text s => s | x => render x := by
  induction a generalizing old with
  | nil => cases v <;> simp [loadSlot]
  | cons a xs ih => simp only [List.cons_append, loadSlot, ih]

theorem loader_empty (render : Argument → String) : loadMask render [] = maskValues := by
  rfl

/-! ## Ordered typed snapshots and redraw lifecycle -/

abbrev StateKey := (String × Arguments) × Arguments

def stateArgs (a : Arguments) : StateKey :=
  (("defaults", directDefaults),
    ("adder_tree_draw_version", .number "double" 5) :: ("draw_version", .number "double" 3) :: a)

structure Cache where
  version : Nat
  hash : Option Nat
  snapshot : StateKey
  deriving DecidableEq, Repr

def sameState (hashcell : StateKey → Nat) (previous : Option Cache) (a : Arguments) : Bool :=
  match previous with
  | none => false
  | some c => c.version == 3 && c.hash == some (hashcell (stateArgs a)) && c.snapshot == stateArgs a

theorem state_key_exact (a : Arguments) :
    stateArgs a = (("defaults",
      [("n_inputs", .number "double" 3), ("csp_latency", .number "double" 1),
       ("first_stage_hdl", .text "off"), ("adder_imp", .text "Fabric"),
       ("dvalid_en", .text "off"), ("floating_point", .text "off"),
       ("float_type", .text "single"), ("exp_width", .number "double" 8),
       ("frac_width", .number "double" 24)]),
      [("adder_tree_draw_version", .number "double" 5), ("draw_version", .number "double" 3)] ++ a) := rfl

theorem cache_exact (hashcell : StateKey → Nat) (c : Option Cache) (a : Arguments) :
    sameState hashcell c a = true ↔
      c = some ⟨3, some (hashcell (stateArgs a)), stateArgs a⟩ := by
  rcases c with _ | ⟨⟨_,_,_⟩⟩ <;> simp [sameState, and_assoc]

theorem cache_collision_miss (h : StateKey → Nat) (a b : Arguments) (hne : a ≠ b) :
    sameState h (some ⟨3, some (h (stateArgs a)), stateArgs b⟩) a = false := by
  simp [sameState, stateArgs, Ne.symm hne]

/-- Only empty evaluated fields with nonempty edit text are re-resolved.
A non-edit evaluated field returns its raw nonempty string. -/
def emptyCheck (empty evaluated hasText edit : Bool) (resolvedEmpty : Option Bool) :
    Option DrawError :=
  if empty && evaluated && hasText then
    if edit then match resolvedEmpty with
      | none => some .unresolved | some false => some .empty | some true => none
    else some .empty
  else none

theorem empty_exact (a b c d : Bool) (outcome : Option Bool) :
    emptyCheck a b c d outcome =
      if a = true ∧ b = true ∧ c = true then
        if d = true ∧ outcome = none then some .unresolved
        else if d = true ∧ outcome = some true then none else some .empty
      else none := by
  cases a <;> cases b <;> cases c <;> cases d <;> rcases outcome with _ | ⟨_ | _⟩ <;> rfl

inductive Reuse where
  | create | replace (id : Nat) | keep (id : Nat) | conflict
  deriving DecidableEq, Repr

def childAction (parent : String) (found : List (String × Nat)) (sameRef force : Bool) : Reuse :=
  match ((found.filter (fun c => c.1 == parent)).map Prod.snd).eraseDups with
  | [] => .create
  | [id] => if sameRef || force then .keep id else .replace id
  | _ => .conflict

theorem reuse_exact (p : String) (xs : List (String × Nat)) (sameRef force : Bool) :
    childAction p xs sameRef force =
      match ((xs.filter (fun c => decide (c.1 = p))).map Prod.snd).eraseDups with
      | [] => .create
      | [id] => if sameRef = false ∧ force = false then .replace id else .keep id
      | _ => .conflict := by
  simp only [childAction, Bool.beq_eq_decide_eq]
  split <;> cases sameRef <;> cases force <;> rfl

end Casper.Blocks.AdderTreeFamily
