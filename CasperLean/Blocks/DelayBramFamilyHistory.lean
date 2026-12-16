import CasperLean.Blocks.BusDelayCompleteOptional
import CasperLean.Blocks.DelayEnableLemmas

namespace Casper.DelayBram

open Casper.Blocks Casper.HW

/-- Public input-history specification. The list is newest admission first;
the result is the D-th most recent admitted value, or the initial value while
fewer than D admissions have occurred. It does not call a circuit interpreter. -/
def historySpec {α : Type} (D : ℕ) (initial : α) (data : ℕ → α)
    (en : ℕ → Bool) (t : ℕ) : α :=
  if D = 0 then data t else (admittedHistory data en t)[D-1]?.getD initial

/-- Ghost input-clock identity. A zero-stage path has the current clock as its
origin; an unfilled positive-stage path has no origin. This is independent of
payload equality, so equal data words do not conceal duplication or reordering. -/
def origin (D : ℕ) (en : ℕ → Bool) (t : ℕ) : Option ℕ :=
  if D = 0 then some t else (admittedHistory id en t)[D-1]?

theorem history_map {α : Type} (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) :
    admittedHistory data en t = (admittedHistory id en t).map data := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [admittedHistory]
    split_ifs <;> simp [ih]

theorem count_mono (en : ℕ → Bool) : Monotone (enabledCount en) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [enabledCount]
  split_ifs <;> omega

theorem history_length (en : ℕ → Bool) (t : ℕ) :
    (admittedHistory id en t).length = enabledCount en t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [admittedHistory, enabledCount]
    split_ifs <;> simp [ih]

/-- Exact rank of an admitted clock in the input history, with no premise about
the data values or any circuit output. -/
theorem history_rank (en : ℕ → Bool) (t j n : ℕ) :
    (admittedHistory id en t)[j]? = some n ↔
      n < t ∧ en n = true ∧ enabledCount en t = enabledCount en (n+1)+j := by
  induction t generalizing j with
  | zero => simp [admittedHistory]
  | succ t ih =>
    cases he : en t with
    | false =>
      have hc : enabledCount en (t+1) = enabledCount en t := by
        simp [enabledCount, he]
      simp only [admittedHistory, he, Bool.false_eq_true, ↓reduceIte]
      rw [ih, hc]
      constructor
      · rintro ⟨hn, hen, hcount⟩
        exact ⟨by omega, hen, hcount⟩
      · rintro ⟨hn, hen, hcount⟩
        have hne : n ≠ t := by intro h; subst n; simp [he] at hen
        exact ⟨by omega, hen, hcount⟩
    | true =>
      cases j with
      | zero =>
        simp only [admittedHistory, he, ↓reduceIte, List.getElem?_cons_zero,
          Option.some.injEq, id_eq, Nat.add_zero]
        constructor
        · intro hn
          subst n
          exact ⟨by omega, he, rfl⟩
        · rintro ⟨hn, hen, hcount⟩
          have hc : enabledCount en (t+1) = enabledCount en t+1 := by
            simp [enabledCount, he]
          have hnt : n = t := by
            by_contra h
            have hm := count_mono en (show n+1 ≤ t by omega)
            omega
          exact hnt.symm
      | succ j =>
        simp only [admittedHistory, he, ↓reduceIte, List.getElem?_cons_succ]
        rw [ih]
        have hc : enabledCount en (t+1) = enabledCount en t+1 := by
          simp [enabledCount, he]
        constructor
        · rintro ⟨hn, hen, hcount⟩
          exact ⟨by omega, hen, by omega⟩
        · rintro ⟨hn, hen, hcount⟩
          have hnt : n ≠ t := by intro h; subst n; omega
          exact ⟨by omega, hen, by omega⟩

theorem origin_iff (D : ℕ) (hD : 0 < D) (en : ℕ → Bool) (t n : ℕ) :
    origin D en t = some n ↔
      n < t ∧ en n = true ∧
        enabledCount en t = enabledCount en (n+1)+(D-1) := by
  simp only [origin, show D ≠ 0 by omega, ↓reduceIte]
  exact history_rank en t (D-1) n

theorem origin_none_iff (D : ℕ) (hD : 0 < D) (en : ℕ → Bool) (t : ℕ) :
    origin D en t = none ↔ enabledCount en t < D := by
  simp only [origin, show D ≠ 0 by omega, ↓reduceIte,
    List.getElem?_eq_none_iff, history_length]
  omega

theorem historySpec_origin {α : Type} (D : ℕ) (initial : α) (data : ℕ → α)
    (en : ℕ → Bool) (t : ℕ) :
    historySpec D initial data en t = ((origin D en t).map data).getD initial := by
  by_cases hD : D = 0
  · simp [historySpec, origin, hD]
  · simp only [historySpec, origin, hD, ↓reduceIte]
    rw [history_map data en t]
    simp

theorem historySpec_step {α : Type} (D : ℕ) (initial : α) (data : ℕ → α)
    (en : ℕ → Bool) (t : ℕ) :
    historySpec (D+1) initial data en (t+1) =
      if en t then historySpec D initial data en t
      else historySpec (D+1) initial data en t :=
  servicedOutput_succ_time D initial data en t

/-- Refinement of the independent history contract by the executable enabled
register recurrence. The BRAM contract connects its actual generated RAM and
delay children to this recurrence through existing physical-memory proofs. -/
theorem historySpec_pipeline (D : ℕ) (data : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) :
    historySpec D 0 data en t = enabledPipeline D data en t := by
  induction t generalizing D with
  | zero => cases D <;> rfl
  | succ t ih =>
    cases D with
    | zero => rfl
    | succ D =>
      rw [historySpec_step, enabledPipeline_succ_time]
      cases en t <;> simp [ih]

theorem historySpec_word (D : ℕ) (ty : Ty) (data : ℕ → ℕ)
    (en : ℕ → Bool) (t : ℕ) :
    historySpec D (some ⟨ty, 0⟩) (fun s => some (⟨ty, data s⟩ : TV)) en t =
      some ⟨ty, enabledPipeline D data en t⟩ :=
  servicedOutput_some D ty data en t

theorem historySpec_startup {α : Type} (D : ℕ) (hD : 0 < D)
    (initial : α) (data : ℕ → α) (en : ℕ → Bool) (t : ℕ)
    (hstart : enabledCount en t < D) :
    historySpec D initial data en t = initial := by
  rw [historySpec_origin, (origin_none_iff D hD en t).mpr hstart]
  rfl

theorem historySpec_initial {α : Type} (D : ℕ) (hD : 0 < D)
    (initial : α) (data : ℕ → α) (en : ℕ → Bool) :
    historySpec D initial data en 0 = initial := by
  exact historySpec_startup D hD initial data en 0 (by simpa [enabledCount] using hD)

theorem historySpec_hold {α : Type} (D : ℕ) (hD : 0 < D)
    (initial : α) (data : ℕ → α) (en : ℕ → Bool) (t : ℕ)
    (he : en t = false) :
    historySpec D initial data en (t+1) = historySpec D initial data en t := by
  cases D with
  | zero => omega
  | succ D => simp [historySpec_step, he]

theorem origin_hold (D : ℕ) (hD : 0 < D) (en : ℕ → Bool) (t : ℕ)
    (he : en t = false) : origin D en (t+1) = origin D en t := by
  simp [origin, show D ≠ 0 by omega, admittedHistory, he]

/-- Once filled, an origin identifies the exact delivered payload. This
statement is polymorphic and needs no payload distinctness assumption. -/
theorem historySpec_delivery {α : Type} (D : ℕ) (initial : α) (data : ℕ → α)
    (en : ℕ → Bool) (t n : ℕ) (hn : origin D en t = some n) :
    historySpec D initial data en t = data n := by
  rw [historySpec_origin, hn]
  rfl

theorem historySpec_delivery_count {α : Type} (D : ℕ) (hD : 0 < D)
    (initial : α) (data : ℕ → α) (en : ℕ → Bool) (t n : ℕ)
    (hnt : n < t) (hen : en n = true)
    (hc : enabledCount en t = enabledCount en (n+1)+(D-1)) :
    historySpec D initial data en t = data n :=
  historySpec_delivery D initial data en t n ((origin_iff D hD en t n).mpr ⟨hnt, hen, hc⟩)

/-- Repeated observations during a stall may retain an event, but a single
input event cannot appear at two different service counts. -/
theorem origin_no_duplication (D : ℕ) (hD : 0 < D) (en : ℕ → Bool)
    (u v n : ℕ) (hu : origin D en u = some n) (hv : origin D en v = some n) :
    enabledCount en u = enabledCount en v := by
  have a := (origin_iff D hD en u n).mp hu
  have b := (origin_iff D hD en v n).mp hv
  omega

/-- Output events retain the strict order of their admission clocks. -/
theorem origin_order (D : ℕ) (hD : 0 < D) (en : ℕ → Bool)
    (a b u v : ℕ) (hab : a < b)
    (hu : origin D en u = some a) (hv : origin D en v = some b) : u < v := by
  have ha := (origin_iff D hD en u a).mp hu
  have hb := (origin_iff D hD en v b).mp hv
  have hc := count_mono en (show a+1 ≤ b by omega)
  have hs : enabledCount en (b+1) = enabledCount en b+1 := by
    simp [enabledCount, hb.2.1]
  by_contra hn
  have hm := count_mono en (show v ≤ u by omega)
  omega

/-- Distinct serviced output positions cannot reverse their input origins. -/
theorem origin_service_order (D : ℕ) (hD : 0 < D) (en : ℕ → Bool)
    (a b u v : ℕ) (hc : enabledCount en u < enabledCount en v)
    (hu : origin D en u = some a) (hv : origin D en v = some b) : a < b := by
  have ha := (origin_iff D hD en u a).mp hu
  have hb := (origin_iff D hD en v b).mp hv
  by_contra hn
  have hm := count_mono en (show b+1 ≤ a+1 by omega)
  omega

/-- A binary enable count reaches each intermediate count. This is a fact
about input-side service, with no fairness or output assumption hidden in it. -/
theorem count_reaches (en : ℕ → Bool) (n k t : ℕ) (hn : n ≤ t)
    (hc : enabledCount en n+k ≤ enabledCount en t) :
    ∃ u, n ≤ u ∧ u ≤ t ∧ enabledCount en u = enabledCount en n+k := by
  induction t with
  | zero =>
    have hn0 : n = 0 := by omega
    subst n
    have hk : k = 0 := by simpa [enabledCount] using hc
    subst k
    exact ⟨0, by omega, by omega, by omega⟩
  | succ t ih =>
    by_cases hnt : n ≤ t
    · by_cases hct : enabledCount en n+k ≤ enabledCount en t
      · obtain ⟨u, hu, hut, he⟩ := ih hnt hct
        exact ⟨u, hu, by omega, he⟩
      · have hs : enabledCount en (t+1) ≤ enabledCount en t+1 := by
          simp only [enabledCount]
          split_ifs <;> omega
        exact ⟨t+1, hn, by omega, by omega⟩
    · have he : n = t+1 := by omega
      subst n
      have hk : k = 0 := by omega
      subst k
      exact ⟨t+1, by omega, by omega, by omega⟩

/-- Every admitted event is delivered after enough further input services.
The bound is finite and explicit, so this applies to arbitrary unbounded
histories by choosing any sufficiently long finite prefix. -/
theorem event_progress {α : Type} (D : ℕ) (hD : 0 < D) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (n T : ℕ) (hnT : n+1 ≤ T)
    (hen : en n = true)
    (hservice : enabledCount en (n+1)+(D-1) ≤ enabledCount en T) :
    ∃ u, n < u ∧ u ≤ T ∧ origin D en u = some n ∧
      historySpec D initial data en u = data n := by
  obtain ⟨u, hnu, hu, hc⟩ := count_reaches en (n+1) (D-1) T hnT hservice
  have ho := (origin_iff D hD en u n).mpr ⟨by omega, hen, hc⟩
  exact ⟨u, by omega, hu, ho, historySpec_delivery D initial data en u n ho⟩

/-- An explicit input-side fairness condition suffices for every admission to
be delivered; permanently stalled inputs are intentionally excluded. -/
theorem fair_progress {α : Type} (D : ℕ) (hD : 0 < D) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (n : ℕ) (hen : en n = true)
    (hfair : ∀ k, ∃ T, n+1 ≤ T ∧ k ≤ enabledCount en T) :
    ∃ u, n < u ∧ origin D en u = some n ∧ historySpec D initial data en u = data n := by
  obtain ⟨T, hnT, hs⟩ := hfair (enabledCount en (n+1)+(D-1))
  obtain ⟨u, hnu, _, ho, hv⟩ := event_progress D hD initial data en n T hnT hen hs
  exact ⟨u, hnu, ho, hv⟩

theorem count_all_true (t : ℕ) : enabledCount (fun _ => true) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [enabledCount, ih]

theorem count_all_false (t : ℕ) : enabledCount (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [enabledCount, ih]

theorem origin_sync_delivery (D : ℕ) (hD : 0 < D) (n : ℕ) :
    origin D (fun _ => true) (n+D) = some n := by
  apply (origin_iff D hD _ _ _).mpr
  refine ⟨by omega, rfl, ?_⟩
  simp only [count_all_true]
  omega

theorem historySpec_sync_delivery {α : Type} (D : ℕ) (hD : 0 < D)
    (initial : α) (data : ℕ → α) (n : ℕ) :
    historySpec D initial data (fun _ => true) (n+D) = data n :=
  historySpec_delivery D initial data _ _ n (origin_sync_delivery D hD n)

theorem historySpec_sync (D : ℕ) (data : ℕ → ℕ) (t : ℕ) :
    historySpec D 0 data (fun _ => true) t = delayed D 0 data t := by
  rw [historySpec_pipeline]
  exact enabledPipeline_always D data _ (by intro; rfl) t

theorem historySpec_prefix {α : Type} (D : ℕ) (initial : α)
    (data data' : ℕ → α) (en en' : ℕ → Bool) (t : ℕ)
    (hd : ∀ s ≤ t, data s = data' s) (he : ∀ s < t, en s = en' s) :
    historySpec D initial data en t = historySpec D initial data' en' t :=
  servicedOutput_congr D initial data data' en en' t hd he

theorem historySpec_preserves {α : Type} (P : α → Prop) (D : ℕ) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) (hi : P initial)
    (hd : ∀ s ≤ t, P (data s)) : P (historySpec D initial data en t) :=
  servicedOutput_preserves P D initial data en t hi hd

/-- Productive nonzero operation exists for every positive requested delay. -/
theorem productive (D : ℕ) (hD : 0 < D) :
    origin D (fun _ => true) D = some 0 ∧
      historySpec D 0 (fun _ => 1) (fun _ => true) D = 1 := by
  constructor
  · simpa using origin_sync_delivery D hD 0
  · simpa using historySpec_sync_delivery D hD 0 (fun _ => 1) 0

/-- No service never creates a spurious event, for any positive delay. -/
theorem permanent_stall (D : ℕ) (hD : 0 < D) (t : ℕ) :
    origin D (fun _ => false) t = none ∧
      historySpec D 0 (fun _ => 1) (fun _ => false) t = 0 := by
  have hs : enabledCount (fun _ => false) t < D := by
    simpa [count_all_false] using hD
  exact ⟨(origin_none_iff D hD _ t).mpr hs,
    historySpec_startup D hD 0 (fun _ => 1) _ t hs⟩

/-- A stalled cycle delays admission and holds output; clock-time indexing
would incorrectly produce the skipped second payload. -/
theorem stall_witness :
    let en : ℕ → Bool := fun t => t != 1
    origin 2 en 2 = none ∧ origin 2 en 3 = some 0 ∧ origin 2 en 4 = some 2 ∧
      historySpec 2 0 (fun t => t+1) en 2 = 0 ∧
      historySpec 2 0 (fun t => t+1) en 3 = 1 ∧
      historySpec 2 0 (fun t => t+1) en 4 = 3 := by
  decide

/-- Equal output payloads correspond to two different, ordered input events. -/
theorem equal_payload_witness :
    origin 2 (fun _ => true) 1 = none ∧
    origin 2 (fun _ => true) 2 = some 0 ∧
    origin 2 (fun _ => true) 3 = some 1 ∧
    historySpec 2 0 (fun _ => 7) (fun _ => true) 2 = 7 ∧
    historySpec 2 0 (fun _ => 7) (fun _ => true) 3 = 7 := by
  decide

end Casper.DelayBram
