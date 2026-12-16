import Std
import Init.Data.Rat.Lemmas

/-!
The exact-rational resolved clock search for RED_PITAYA at the pinned 125 MHz
input.  The Python source computes with binary64 numbers; relating that rounding
to this exact arithmetic model is an explicit external correspondence boundary.
The source's strict initial score of 1000 and its 1/1/1 fallback are preserved.
-/
namespace CasperLean.XpsRedPitaya.Clock

structure Factors where
  multiply : Nat
  divide : Nat
  predivide : Nat
  deriving DecidableEq

def defaultFactors : Factors := ⟨1, 1, 1⟩

/-- Source order is multiplier outermost, output divider next, input divider last. -/
def rawCandidates : List Factors :=
  (List.range 29).flatMap fun i =>
    (List.range 126).flatMap fun j =>
      (List.range 80).map fun k => ⟨8 + 2 * i, 2 + j, 1 + k⟩

def admissible (f : Factors) : Bool :=
  decide (650 * f.predivide < 125 * f.multiply ∧
    125 * f.multiply < 1150 * f.predivide)

def candidates : List Factors := rawCandidates.filter admissible

/-- Arithmetic description of the finite source domain, without invoking its enumeration. -/
def Legal (f : Factors) : Prop :=
  (∃ i, i < 29 ∧ ∃ j, j < 126 ∧ ∃ k, k < 80 ∧
    f = ⟨8 + 2 * i, 2 + j, 1 + k⟩) ∧
  650 * f.predivide < 125 * f.multiply ∧
  125 * f.multiply < 1150 * f.predivide

theorem mem_candidates_iff (f : Factors) : f ∈ candidates ↔ Legal f := by
  simp only [candidates, List.mem_filter, rawCandidates, List.mem_flatMap,
    List.mem_map, List.mem_range, admissible, decide_eq_true_eq, Legal]
  simp only [eq_comm]

theorem legal_ranges (f : Factors) (h : Legal f) :
    8 ≤ f.multiply ∧ f.multiply ≤ 64 ∧ f.multiply % 2 = 0 ∧
    2 ≤ f.divide ∧ f.divide ≤ 127 ∧
    1 ≤ f.predivide ∧ f.predivide ≤ 80 ∧
    650 * f.predivide < 125 * f.multiply ∧
    125 * f.multiply < 1150 * f.predivide := by
  rcases h with ⟨⟨i, hi, j, hj, k, hk, rfl⟩, hlo, hhi⟩
  dsimp at *
  omega

theorem legal_iff_ranges (f : Factors) : Legal f ↔
    8 ≤ f.multiply ∧ f.multiply ≤ 64 ∧ f.multiply % 2 = 0 ∧
    2 ≤ f.divide ∧ f.divide ≤ 127 ∧
    1 ≤ f.predivide ∧ f.predivide ≤ 80 ∧
    650 * f.predivide < 125 * f.multiply ∧
    125 * f.multiply < 1150 * f.predivide := by
  constructor
  · exact legal_ranges f
  · intro ⟨hmlo, hmhi, heven, hdlo, hdhi, hplo, hphi, hvlo, hvhi⟩
    refine ⟨⟨(f.multiply - 8) / 2, by omega, f.divide - 2, by omega,
      f.predivide - 1, by omega, ?_⟩, hvlo, hvhi⟩
    cases f
    simp only [Factors.mk.injEq]
    dsimp at *
    omega

theorem fallback_is_not_legal : ¬ Legal defaultFactors := by
  intro h
  have hr := (legal_ranges defaultFactors h).1
  simp [defaultFactors] at hr

def frequency (f : Factors) : Rat :=
  mkRat (125 * f.multiply) (f.divide * f.predivide)

def vcoFrequency (f : Factors) : Rat := mkRat (125 * f.multiply) f.predivide

/-- Every DSP phase uses the configured integer DIVIDE parameter. -/
def quadratureFrequency (f : Factors) : Rat :=
  mkRat (125 * f.multiply) (f.divide * f.predivide)

def periodNS (f : Factors) : Rat :=
  mkRat (1000 * f.divide * f.predivide) (125 * f.multiply)

def halfPeriodNS (f : Factors) : Rat :=
  mkRat (500 * f.divide * f.predivide) (125 * f.multiply)

def error (target : Rat) (f : Factors) : Rat := (frequency f - target).abs

theorem frequency_nonnegative (f : Factors) : 0 ≤ frequency f := by
  have hn : (0 : Int) ≤ 125 * (f.multiply : Int) := by omega
  have hd : (0 : Int) ≤ ((f.divide * f.predivide : Nat) : Int) := Int.natCast_nonneg _
  have h := Rat.divInt_nonneg hn hd
  simpa only [Rat.divInt_ofNat, frequency] using h

theorem negative_target_error (target : Rat) (f : Factors) (ht : target ≤ -1000) :
    1000 ≤ error target f := by
  have hsum : 1000 + target ≤ (0 : Rat) := by
    have h := (Rat.add_le_add_left (c := 1000)).mpr ht
    simpa only [Rat.add_neg_cancel] using h
  have hlo : 1000 ≤ frequency f - target :=
    Rat.le_sub_iff.mpr (Rat.le_trans hsum (frequency_nonnegative f))
  have hnonneg : 0 ≤ frequency f - target :=
    Rat.le_trans (by decide : (0 : Rat) ≤ 1000) hlo
  simpa only [error, Rat.abs_of_nonneg hnonneg] using hlo

structure SearchState where
  chosen : Option Factors
  best : Rat
  deriving DecidableEq

def initial : SearchState := ⟨none, 1000⟩

def step (target : Rat) (s : SearchState) (f : Factors) : SearchState :=
  if error target f < s.best then ⟨some f, error target f⟩ else s

def scan (target : Rat) : SearchState → List Factors → SearchState
  | s, [] => s
  | s, f :: fs => scan target (step target s f) fs

def search (target : Rat) : SearchState := scan target initial candidates

def factors (target : Rat) : Factors := (search target).chosen.getD defaultFactors

/-- A global minimum and stable occurrence specification.  It does not call scan or step.
The strict earlier-prefix clause identifies the first minimum even when frequencies coincide.
The sentinel score is deliberately independent of the error of the fallback factors. -/
def StableMinimum (target : Rat) (xs : List Factors) (s : SearchState) : Prop :=
  s.best ≤ 1000 ∧
  (∀ f, f ∈ xs → s.best ≤ error target f) ∧
  match s.chosen with
  | none => s.best = 1000
  | some f => ∃ before after, xs = before ++ f :: after ∧
      s.best = error target f ∧ s.best < 1000 ∧
      (∀ g, g ∈ before → s.best < error target g) ∧
      (∀ g, g ∈ after → s.best ≤ error target g)

def SearchSpec (target : Rat) (s : SearchState) : Prop :=
  StableMinimum target candidates s

theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  apply Rat.not_le.mp
  intro hca
  exact Rat.not_le.mpr hab (Rat.le_trans hbc hca)

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  apply Rat.not_le.mp
  intro hca
  exact Rat.not_le.mpr hbc (Rat.le_trans hca hab)

theorem initial_spec (target : Rat) : StableMinimum target [] initial := by
  refine ⟨Rat.le_refl, ?_, rfl⟩
  intro f hf
  cases hf

theorem step_spec (target : Rat) (xs : List Factors) (s : SearchState)
    (f : Factors) (h : StableMinimum target xs s) :
    StableMinimum target (xs ++ [f]) (step target s f) := by
  rcases h with ⟨hbound, hmin, hchoice⟩
  unfold step
  split
  next himprove =>
    refine ⟨Rat.le_trans (Rat.le_of_lt himprove) hbound, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact Rat.le_trans (Rat.le_of_lt himprove) (hmin g hg)
      · have hgf : g = f := by simpa using hg
        subst g
        exact Rat.le_refl
    · refine ⟨xs, [], rfl, rfl, rat_lt_of_lt_of_le himprove hbound, ?_, ?_⟩
      · intro g hg
        exact rat_lt_of_lt_of_le himprove (hmin g hg)
      · intro g hg
        cases hg
  next hkeep =>
    have hle : s.best ≤ error target f := Rat.not_lt.mp hkeep
    refine ⟨hbound, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hmin g hg
      · have hgf : g = f := by simpa using hg
        subst g
        exact hle
    · cases hs : s.chosen with
      | none => simpa [hs] using hchoice
      | some selected =>
        simp only [hs] at hchoice ⊢
        rcases hchoice with ⟨before, after, heq, herror, hstrict, hbefore, hafter⟩
        refine ⟨before, after ++ [f], ?_, herror, hstrict, hbefore, ?_⟩
        · simp [heq, List.append_assoc]
        · intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact hafter g hg
          · have hgf : g = f := by simpa using hg
            subst g
            exact hle

theorem scan_spec (target : Rat) (todo : List Factors) :
    ∀ done s, StableMinimum target done s →
      StableMinimum target (done ++ todo) (scan target s todo) := by
  induction todo with
  | nil => intro done s h; simpa [scan] using h
  | cons f fs ih =>
    intro done s h
    have hn := ih (done ++ [f]) (step target s f) (step_spec target done s f h)
    simpa [scan, List.append_assoc] using hn

/-- Generic eliminators for the occurrence clause.  They are stated for an arbitrary
state, so callers never elaborate a `match` whose discriminant is the concrete
finite search (whose weak-head reduction would unfold the whole scan). -/
theorem stable_chosen_none {target : Rat} {xs : List Factors} {s : SearchState}
    (h : StableMinimum target xs s) (hs : s.chosen = none) : s.best = 1000 := by
  rcases h with ⟨_, _, hc⟩
  rw [hs] at hc
  exact hc

theorem stable_chosen_some {target : Rat} {xs : List Factors} {s : SearchState}
    {f : Factors} (h : StableMinimum target xs s) (hs : s.chosen = some f) :
    ∃ before after, xs = before ++ f :: after ∧
      s.best = error target f ∧ s.best < 1000 ∧
      (∀ g, g ∈ before → s.best < error target g) ∧
      (∀ g, g ∈ after → s.best ≤ error target g) := by
  rcases h with ⟨_, _, hc⟩
  rw [hs] at hc
  exact hc

/-- Every rational target, including negative and zero targets, is covered without a
clock-accuracy, child-correctness, or successful-search assumption. -/
theorem search_contract (target : Rat) : SearchSpec target (search target) := by
  simpa [SearchSpec, search] using scan_spec target candidates [] initial (initial_spec target)

theorem selected_membership (target : Rat) (f : Factors)
    (hf : (search target).chosen = some f) : f ∈ candidates := by
  rcases stable_chosen_some (search_contract target) hf with ⟨before, after, heq, _⟩
  simp [heq]

theorem selected_legal_or_default (target : Rat) :
    Legal (factors target) ∨ factors target = defaultFactors := by
  cases hs : (search target).chosen with
  | none => exact Or.inr (by simp [factors, hs])
  | some f =>
    apply Or.inl
    have hf := (mem_candidates_iff f).mp (selected_membership target f hs)
    simpa [factors, hs] using hf

theorem sentinel_iff (target : Rat) :
    (search target).chosen = none ↔ ∀ f, f ∈ candidates → 1000 ≤ error target f := by
  have h := search_contract target
  constructor
  · intro hn f hf
    have hb : (search target).best = 1000 := stable_chosen_none h hn
    rw [← hb]
    exact h.2.1 f hf
  · intro hall
    cases hs : (search target).chosen with
    | none => rfl
    | some f =>
      rcases stable_chosen_some h hs with ⟨before, after, heq, herr, hstrict, _⟩
      have hge := hall f (selected_membership target f hs)
      rw [← herr] at hge
      exact False.elim (Rat.not_le.mpr hstrict hge)

theorem negative_target_fallback (target : Rat) (ht : target ≤ -1000) :
    (search target).chosen = none ∧ factors target = defaultFactors := by
  have hs : (search target).chosen = none :=
    (sentinel_iff target).mpr (fun f _ => negative_target_error target f ht)
  exact ⟨hs, by simp [factors, hs]⟩

/-- The initial score is not an accuracy assertion about the fallback triple. -/
theorem sentinel_score_is_not_fallback_error :
    factors (-2000) = defaultFactors ∧ error (-2000) defaultFactors = 2125 ∧
      (search (-2000)).best = 1000 := by
  have hs := negative_target_fallback (-2000) (by decide +kernel)
  exact ⟨hs.2, by decide +kernel, stable_chosen_none (search_contract (-2000)) hs.1⟩

/-- Public factors and their achieved error, with the source's sentinel case explicit. -/
def FactorsSpec (target : Rat) (f : Factors) : Prop :=
  (f = defaultFactors ∧ ∀ g, Legal g → 1000 ≤ error target g) ∨
  (Legal f ∧ error target f < 1000 ∧
    (∀ g, Legal g → error target f ≤ error target g) ∧
    ∃ before after, candidates = before ++ f :: after ∧
      (∀ g, g ∈ before → error target f < error target g))

theorem factors_contract (target : Rat) : FactorsSpec target (factors target) := by
  have h := search_contract target
  cases hs : (search target).chosen with
  | none =>
    apply Or.inl
    refine ⟨by simp [factors, hs], ?_⟩
    intro g hg
    exact (sentinel_iff target).mp hs g ((mem_candidates_iff g).mpr hg)
  | some f =>
    rcases stable_chosen_some h hs with ⟨before, after, heq, herr, hstrict, hbefore, _⟩
    have hf : factors target = f := by simp [factors, hs]
    rw [hf]
    apply Or.inr
    refine ⟨(mem_candidates_iff f).mp (selected_membership target f hs), ?_, ?_, ?_⟩
    · rw [← herr]
      exact hstrict
    · intro g hg
      rw [← herr]
      exact h.2.1 g ((mem_candidates_iff g).mpr hg)
    · refine ⟨before, after, heq, ?_⟩
      intro g hg
      rw [← herr]
      exact hbefore g hg

theorem search_success_iff (target : Rat) :
    (∃ f, (search target).chosen = some f) ↔
    ∃ f, Legal f ∧ error target f < 1000 := by
  constructor
  · rintro ⟨f, hf⟩
    rcases stable_chosen_some (search_contract target) hf with
      ⟨before, after, heq, herr, hstrict, _⟩
    refine ⟨f, (mem_candidates_iff f).mp (selected_membership target f hf), ?_⟩
    rw [← herr]
    exact hstrict
  · rintro ⟨f, hlegal, hgood⟩
    cases hs : (search target).chosen with
    | none =>
      have hbad := (sentinel_iff target).mp hs f ((mem_candidates_iff f).mpr hlegal)
      exact False.elim (Rat.not_le.mpr hgood hbad)
    | some g => exact ⟨g, rfl⟩

/-- A quantified error guarantee against every legal candidate that beats the
source sentinel; no unproved solver result is assumed. -/
theorem approximation_bound (target : Rat) (candidate : Factors)
    (hc : Legal candidate) (he : error target candidate < 1000) :
    Legal (factors target) ∧ error target (factors target) ≤ error target candidate := by
  rcases factors_contract target with hdefault | hselected
  · exact False.elim (Rat.not_le.mpr he (hdefault.2 candidate hc))
  · exact ⟨hselected.1, hselected.2.2.1 candidate hc⟩

theorem exact_target_productive (f : Factors) (hf : Legal f) :
    ∃ selected, (search (frequency f)).chosen = some selected ∧
      Legal selected ∧ frequency selected = frequency f := by
  have hmin := (search_contract (frequency f)).2.1 f ((mem_candidates_iff f).mpr hf)
  have hzero : error (frequency f) f = 0 := by
    unfold error
    rw [Rat.sub_self]
    exact Rat.abs_of_nonneg Rat.le_refl
  rw [hzero] at hmin
  cases hs : (search (frequency f)).chosen with
  | none =>
    have hbad := (sentinel_iff (frequency f)).mp hs f ((mem_candidates_iff f).mpr hf)
    rw [hzero] at hbad
    exact False.elim ((by decide +kernel : ¬ (1000 : Rat) ≤ 0) hbad)
  | some selected =>
    refine ⟨selected, rfl, (mem_candidates_iff selected).mp
      (selected_membership (frequency f) selected hs), ?_⟩
    rcases stable_chosen_some (search_contract (frequency f)) hs with
      ⟨before, after, heq, herr, _⟩
    rw [herr] at hmin
    have hz : error (frequency f) selected = 0 := Rat.le_antisymm hmin Rat.abs_nonneg
    have hsub : frequency selected - frequency f = 0 := Rat.abs_eq_zero_iff.mp hz
    have hadd := congrArg (fun x : Rat => x + frequency f) hsub
    simpa only [Rat.sub_add_cancel, Rat.zero_add] using hadd

theorem scan_append (target : Rat) (s : SearchState) (xs ys : List Factors) :
    scan target s (xs ++ ys) = scan target (scan target s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons f fs ih => simpa [scan] using ih (step target s f)

theorem zero_error_absorbing (target : Rat) (s : SearchState) (xs : List Factors)
    (hz : s.best = 0) : scan target s xs = s := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    have hn : ¬ error target f < s.best := by
      rw [hz]
      exact Rat.not_lt.mpr Rat.abs_nonneg
    simpa [scan, step, hn] using ih

/-- Only a seven-element prefix is evaluated; the remaining finite search is
handled by the universally proved zero-error absorption result. -/
theorem default_prefix : candidates.take 7 =
    [⟨8,2,1⟩, ⟨8,3,1⟩, ⟨8,4,1⟩, ⟨8,5,1⟩, ⟨8,6,1⟩, ⟨8,7,1⟩, ⟨8,8,1⟩] := by
  decide +kernel

theorem default_prefix_scan : scan 125 initial
    [⟨8,2,1⟩, ⟨8,3,1⟩, ⟨8,4,1⟩, ⟨8,5,1⟩, ⟨8,6,1⟩, ⟨8,7,1⟩, ⟨8,8,1⟩] =
    ⟨some ⟨8,8,1⟩, 0⟩ := by
  decide +kernel

theorem default_search : search 125 = ⟨some ⟨8,8,1⟩, 0⟩ := by
  unfold search
  rw [← List.take_append_drop 7 candidates, scan_append, default_prefix, default_prefix_scan]
  have hz : (⟨some ⟨8,8,1⟩, 0⟩ : SearchState).best = 0 := rfl
  exact zero_error_absorbing 125 _ _ hz

theorem default_factors : factors 125 = ⟨8,8,1⟩ := by
  simp [factors, default_search]

theorem quadrature_frequency_eq (f : Factors) :
    quadratureFrequency f = frequency f := rfl

theorem default_clock_agreement :
    frequency (factors 125) = 125 ∧
    quadratureFrequency (factors 125) = 125 ∧
    frequency (factors 125) = quadratureFrequency (factors 125) := by
  rw [default_factors]
  decide +kernel

theorem default_periods :
    periodNS (factors 125) = 8 ∧ halfPeriodNS (factors 125) = 4 := by
  rw [default_factors]
  decide +kernel

/-- An equal score never overwrites the previous identity. -/
theorem tie_retains_earlier (target : Rat) (s : SearchState) (f : Factors)
    (h : error target f = s.best) : step target s f = s := by
  have hn : ¬ error target f < s.best := by
    rw [h]
    exact Rat.lt_irrefl
  unfold step
  exact if_neg hn

/-- The threshold is strict: equality with the sentinel leaves the fallback. -/
theorem threshold_equality_is_not_success (target : Rat) (f : Factors)
    (h : error target f = 1000) : step target initial f = initial := by
  apply tie_retains_earlier
  exact h

end CasperLean.XpsRedPitaya.Clock
