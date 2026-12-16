import CasperLean.Blocks.BusDelayCompleteOptional
import CasperLean.Blocks.DelayEnableLemmas

/-!
Independent input-event history laws for `delay_srl`.

The count/rank induction patterns are adapted from the `delay_slr` candidate,
PR #2, commit 09b0a1d26245b98327493682bfb88631622c149b,
`CasperLean/Blocks/DelaySlrProperties.lean`. They are reproved here against the
existing shared `admittedHistory` / `servicedOutput` definitions; this module
has no dependency on that candidate. The composition and timestamp contract
below additionally describe the two-child SRL drawing independently of values.
-/

namespace Casper.Blocks.DelaySrl

/-- Cascading two delays with their shared enable adds their service depths.
This holds for arbitrary data types and histories, including missing words. -/
theorem servicedOutput_compose {α : Type} (m n : ℕ) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) :
    servicedOutput m initial (servicedOutput n initial data en) en t =
      servicedOutput (m+n) initial data en t := by
  induction t generalizing m with
  | zero => cases m <;> simp [servicedOutput, admittedHistory]
  | succ t ih =>
    cases m with
    | zero => simp [servicedOutput]
    | succ m =>
      rw [show m+1+n = (m+n)+1 by omega,
        servicedOutput_succ_time, servicedOutput_succ_time]
      cases en t
      · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_right_comm m 1 n]
          using ih (m+1)
      · simpa only [↓reduceIte] using ih m

theorem count_mono (en : ℕ → Bool) : Monotone (enabledCount en) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [enabledCount]
  split_ifs <;> omega

/-- Service increments by at most one, so every intermediate event count is
reached at a clock within the stated finite prefix. -/
theorem count_reaches (en : ℕ → Bool) (n k t : ℕ) (hn : n ≤ t)
    (hc : enabledCount en n+k ≤ enabledCount en t) :
    ∃ u, n ≤ u ∧ u ≤ t ∧ enabledCount en u = enabledCount en n+k := by
  induction t with
  | zero =>
    have hn0 : n=0 := by omega
    subst n
    have hk : k=0 := by simpa [enabledCount] using hc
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
    · have he : n=t+1 := by omega
      subst n
      have hk : k=0 := by omega
      subst k
      exact ⟨t+1, by omega, by omega, by omega⟩

/-- Starting from an admitted event, each later service count is reached
immediately after an enabled transition, rather than merely at a hold clock. -/
theorem count_reaches_service (en : ℕ → Bool) (n k t : ℕ) (hn : n < t)
    (hen : en n = true) (hc : enabledCount en (n+1)+k ≤ enabledCount en t) :
    ∃ u, n < u ∧ u ≤ t ∧ en (u-1) = true ∧
      enabledCount en u = enabledCount en (n+1)+k := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hnt : n < t
    · by_cases hct : enabledCount en (n+1)+k ≤ enabledCount en t
      · obtain ⟨u, hnu, hut, heu, hcu⟩ := ih hnt hct
        exact ⟨u, hnu, by omega, heu, hcu⟩
      · have he : en t = true := by
          cases het : en t
          · have hs : enabledCount en (t+1) = enabledCount en t := by
              simp [enabledCount, het]
            rw [hs] at hc
            omega
          · rfl
        have hs : enabledCount en (t+1) = enabledCount en t+1 := by
          simp [enabledCount, he]
        exact ⟨t+1, hn, by omega, by simpa using he, by omega⟩
    · have heq : n=t := by omega
      subst n
      have hk : k=0 := by omega
      exact ⟨t+1, by omega, by omega, by simpa using hen, by omega⟩

theorem history_length {α : Type} (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) :
    (admittedHistory data en t).length = enabledCount en t := by
  induction t with
  | zero => rfl
  | succ t ih => cases he : en t <;> simp [admittedHistory, enabledCount, he, ih]

theorem history_map {α β : Type} (f : α → β) (data : ℕ → α)
    (en : ℕ → Bool) (t : ℕ) :
    admittedHistory (fun s => f (data s)) en t = (admittedHistory data en t).map f := by
  induction t with
  | zero => rfl
  | succ t ih => cases he : en t <;> simp [admittedHistory, he, ih]

/-- The newest-first history contains each admitted event at its service rank;
equal payloads do not identify the events. -/
theorem admitted_identity {α : Type} (data : ℕ → α) (en : ℕ → Bool)
    (n t : ℕ) (hnt : n < t) (hen : en n = true) :
    (admittedHistory data en t)[enabledCount en t-enabledCount en (n+1)]? =
      some (data n) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hnt' : n < t
    · have hp := ih hnt'
      have hc := count_mono en (show n+1 ≤ t by omega)
      cases he : en t
      · simpa [admittedHistory, enabledCount, he] using hp
      · have hi : enabledCount en t+1-enabledCount en (n+1) =
            (enabledCount en t-enabledCount en (n+1))+1 := by omega
        simp only [admittedHistory, he, ↓reduceIte]
        rw [show enabledCount en (t+1)=enabledCount en t+1 by
          simp [enabledCount, he], hi]
        simpa using hp
    · have heq : n=t := by omega
      subst n
      simp [admittedHistory, hen]

theorem admission_order {α : Type} (data : ℕ → α) (en : ℕ → Bool)
    (a b t : ℕ) (hab : a < b) (hbt : b < t) (hea : en a = true) (heb : en b = true) :
    (admittedHistory data en t)[enabledCount en t-enabledCount en (a+1)]? = some (data a) ∧
    (admittedHistory data en t)[enabledCount en t-enabledCount en (b+1)]? = some (data b) ∧
    enabledCount en t-enabledCount en (b+1) < enabledCount en t-enabledCount en (a+1) := by
  refine ⟨admitted_identity data en a t (by omega) hea,
    admitted_identity data en b t hbt heb, ?_⟩
  have hc := count_mono en (show a+1 ≤ b by omega)
  have hct := count_mono en (show b+1 ≤ t by omega)
  have hstep : enabledCount en (b+1)=enabledCount en b+1 := by
    simp [enabledCount, heb]
  omega

/-- Timestamp membership is exactly admission in the finite input prefix. -/
theorem timestamp_mem (en : ℕ → Bool) (t n : ℕ) :
    n ∈ admittedHistory (fun s => s) en t ↔ n < t ∧ en n = true := by
  induction t with
  | zero => simp [admittedHistory]
  | succ t ih =>
    cases he : en t
    · simp only [admittedHistory, he, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h; exact ⟨by omega, h.2⟩
      · intro h
        have hne : n ≠ t := by intro hn; subst n; simp [he] at h
        exact ⟨by omega, h.2⟩
    · simp only [admittedHistory, he, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | h)
        · exact ⟨by omega, he⟩
        · exact ⟨by omega, h.2⟩
      · intro h
        by_cases hn : n=t
        · exact Or.inl hn
        · exact Or.inr ⟨by omega, h.2⟩

/-- Newest-first event timestamps are strictly decreasing, with no duplicate
admission even when all data values are equal. -/
theorem timestamp_sorted (en : ℕ → Bool) (t : ℕ) :
    (admittedHistory (fun s => s) en t).Pairwise (fun a b => b < a) := by
  induction t with
  | zero => simp [admittedHistory]
  | succ t ih =>
    cases he : en t
    · simpa [admittedHistory, he] using ih
    · simp only [admittedHistory, he, ↓reduceIte, List.pairwise_cons]
      exact ⟨by intro n hn; exact ((timestamp_mem en t n).mp hn).1, ih⟩

theorem timestamp_nodup (en : ℕ → Bool) (t : ℕ) :
    (admittedHistory (fun s => s) en t).Nodup := by
  apply List.Pairwise.imp _ (timestamp_sorted en t)
  intro a b h
  omega

/-- An exact timestamp lookup characterizes its unique history rank. -/
theorem timestamp_lookup (en : ℕ → Bool) (t k n : ℕ) :
    (admittedHistory (fun s => s) en t)[k]? = some n ↔
      n < t ∧ en n = true ∧ k = enabledCount en t-enabledCount en (n+1) := by
  constructor
  · intro hk
    have hm := List.mem_of_getElem? hk
    obtain ⟨hnt, hen⟩ := (timestamp_mem en t n).mp hm
    have hr := admitted_identity (fun s => s) en n t hnt hen
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hk
    have heq := (timestamp_nodup en t).eq_of_getElem?_eq hlen (hk.trans hr.symm)
    exact ⟨hnt, hen, heq⟩
  · rintro ⟨hnt, hen, rfl⟩
    exact admitted_identity (fun s => s) en n t hnt hen

/-- Timestamp of the input event represented at an output clock. `none`
means initial fill. At zero depth the current input passes through. -/
def eventAt (D : ℕ) (en : ℕ → Bool) (t : ℕ) : Option ℕ :=
  if D=0 then some t else (admittedHistory (fun s => s) en t)[D-1]?

/-- Separates event identity from payload: every generic output is the value
of the selected event, or the specified startup value. -/
theorem serviced_eventAt {α : Type} (D : ℕ) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) :
    servicedOutput D initial data en t = ((eventAt D en t).map data).getD initial := by
  unfold servicedOutput eventAt
  by_cases hD : D=0
  · simp [hD]
  · simp only [hD, ↓reduceIte]
    have hm := history_map data (fun s => s) en t
    rw [hm, List.getElem?_map]

theorem eventAt_exact (D : ℕ) (hD : 0 < D) (en : ℕ → Bool) (t n : ℕ) :
    eventAt D en t = some n ↔ n < t ∧ en n = true ∧
      enabledCount en t = enabledCount en (n+1)+(D-1) := by
  simp only [eventAt, show D ≠ 0 by omega, ↓reduceIte, timestamp_lookup]
  constructor
  · rintro ⟨hnt, hen, hr⟩
    have hc := count_mono en (show n+1 ≤ t by omega)
    exact ⟨hnt, hen, by omega⟩
  · rintro ⟨hnt, hen, hc⟩
    exact ⟨hnt, hen, by omega⟩

theorem eventAt_unfilled (D : ℕ) (hD : 0 < D) (en : ℕ → Bool) (t : ℕ) :
    eventAt D en t = none ↔ enabledCount en t < D := by
  simp only [eventAt, show D ≠ 0 by omega, ↓reduceIte,
    List.getElem?_eq_none_iff, history_length]
  omega

/-- Distinct event identities remain visible on a tagged execution. -/
theorem serviced_tags (D : ℕ) (en : ℕ → Bool) (t : ℕ) :
    servicedOutput D none (fun s => some s) en t = eventAt D en t := by
  rw [serviced_eventAt]
  cases eventAt D en t <;> rfl

theorem serviced_startup {α : Type} (D : ℕ) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) (hc : enabledCount en t < D) :
    servicedOutput D initial data en t = initial := by
  rw [serviced_eventAt, (eventAt_unfilled D (by omega) en t).mpr hc]
  rfl

theorem serviced_hold {α : Type} (D : ℕ) (hD : 0 < D) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) (he : en t = false) :
    servicedOutput D initial data en (t+1) = servicedOutput D initial data en t := by
  cases D with
  | zero => omega
  | succ D => simp [servicedOutput_succ_time, he]

/-- Every admitted value is delivered after precisely D-1 later service
transitions. No present-data premise is needed: α may itself be an option. -/
theorem serviced_delivery {α : Type} (D : ℕ) (hD : 0 < D) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (n t : ℕ) (hnt : n < t)
    (hen : en n = true)
    (hc : enabledCount en t = enabledCount en (n+1)+(D-1)) :
    servicedOutput D initial data en t = data n := by
  rw [serviced_eventAt, (eventAt_exact D hD en t n).mpr ⟨hnt, hen, hc⟩]
  rfl

/-- Sufficient finite input-side service guarantees delivery. No output
behavior or child correctness is assumed. -/
theorem serviced_progress {α : Type} (D : ℕ) (hD : 0 < D) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (n T : ℕ) (hnT : n+1 ≤ T)
    (hen : en n = true)
    (hc : enabledCount en (n+1)+(D-1) ≤ enabledCount en T) :
    ∃ u, n < u ∧ u ≤ T ∧ eventAt D en u = some n ∧
      servicedOutput D initial data en u = data n := by
  obtain ⟨u, hnu, hu, hcount⟩ := count_reaches en (n+1) (D-1) T hnT hc
  exact ⟨u, by omega, hu,
    (eventAt_exact D hD en u n).mpr ⟨by omega, hen, hcount⟩,
    serviced_delivery D hD initial data en n u (by omega) hen hcount⟩

/-- Any clocks representing two distinct admitted events occur in input
order. Holding one output during a stall does not duplicate its event ID. -/
theorem eventAt_order (D : ℕ) (hD : 0 < D) (en : ℕ → Bool) (a b u v : ℕ)
    (hab : a < b) (ha : eventAt D en u = some a) (hb : eventAt D en v = some b) :
    u < v := by
  obtain ⟨hau, hea, hsu⟩ := (eventAt_exact D hD en u a).mp ha
  obtain ⟨hbv, heb, hsv⟩ := (eventAt_exact D hD en v b).mp hb
  have hc := count_mono en (show a+1 ≤ b by omega)
  have hstep : enabledCount en (b+1) = enabledCount en b+1 := by
    simp [enabledCount, heb]
  by_contra hn
  have hm := count_mono en (show v ≤ u by omega)
  omega

/-- A given event arrives on exactly one enabled transition. Reading the held
output on later disabled clocks does not count as another arrival. -/
theorem eventAt_arrival_unique (D : ℕ) (hD : 0 < D) (en : ℕ → Bool)
    (n u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (heu : en (u-1) = true) (hev : en (v-1) = true)
    (hau : eventAt D en u = some n) (hav : eventAt D en v = some n) : u = v := by
  have hcu := ((eventAt_exact D hD en u n).mp hau).2.2
  have hcv := ((eventAt_exact D hD en v n).mp hav).2.2
  cases u with
  | zero => omega
  | succ u =>
    cases v with
    | zero => omega
    | succ v =>
      simp only [Nat.add_sub_cancel] at heu hev
      have hsu : enabledCount en (u+1) = enabledCount en u+1 := by
        simp [enabledCount, heu]
      have hsv : enabledCount en (v+1) = enabledCount en v+1 := by
        simp [enabledCount, hev]
      by_cases heq : u=v
      · omega
      · by_cases huv : u < v
        · have hm := count_mono en (show u+1 ≤ v by omega)
          omega
        · have hm := count_mono en (show v+1 ≤ u by omega)
          omega

/-- Finite sufficient service delivers each admitted event once, at a unique
enabled transition, carrying its exact optional or present payload. -/
theorem serviced_unique_progress {α : Type} (D : ℕ) (hD : 0 < D) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (n T : ℕ) (hnT : n < T)
    (hen : en n = true)
    (hc : enabledCount en (n+1)+(D-1) ≤ enabledCount en T) :
    ∃ u, n < u ∧ u ≤ T ∧ en (u-1) = true ∧ eventAt D en u = some n ∧
      servicedOutput D initial data en u = data n ∧
      ∀ v, 0 < v → en (v-1) = true → eventAt D en v = some n → v = u := by
  obtain ⟨u, hnu, hu, heu, hcu⟩ := count_reaches_service en n (D-1) T hnT hen hc
  have hau := (eventAt_exact D hD en u n).mpr ⟨hnu, hen, hcu⟩
  refine ⟨u, hnu, hu, heu, hau,
    serviced_delivery D hD initial data en n u hnu hen hcu, ?_⟩
  intro v hv hev hav
  exact eventAt_arrival_unique D hD en n v u hv (by omega) hev heu hav hau

theorem always_enabled_count (t : ℕ) : enabledCount (fun _ => true) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [enabledCount, ih]

/-- Always enabled operation delivers every value at its exact clock offset. -/
theorem always_enabled_delivery {α : Type} (D : ℕ) (initial : α)
    (data : ℕ → α) (n : ℕ) :
    servicedOutput D initial data (fun _ => true) (n+D) = data n := by
  by_cases hD : D=0
  · simp [hD, servicedOutput]
  · exact serviced_delivery D (by omega) initial data (fun _ => true) n (n+D)
      (by omega) rfl (by simp only [always_enabled_count]; omega)

theorem serviced_always {α : Type} (D : ℕ) (initial : α)
    (data : ℕ → α) (t : ℕ) :
    servicedOutput D initial data (fun _ => true) t =
      if D ≤ t then data (t-D) else initial := by
  by_cases ht : D ≤ t
  · rw [ite_eq_left ht]
    simpa only [Nat.sub_add_cancel ht] using
      always_enabled_delivery D initial data (t-D)
  · rw [ite_eq_right ht]
    apply serviced_startup
    rw [always_enabled_count]
    omega

/-- Every positive depth has a productive, distinguishable execution. The
same witness serves every α with a value distinct from its initial value. -/
theorem productive_witness {α : Type} (D : ℕ) (hD : 0 < D)
    (initial value : α) (hv : value ≠ initial) :
    servicedOutput D initial (fun _ => value) (fun _ => true) 0 = initial ∧
    servicedOutput D initial (fun _ => value) (fun _ => true) D = value ∧
    servicedOutput D initial (fun _ => value) (fun _ => true) D ≠
      servicedOutput D initial (fun _ => value) (fun _ => true) 0 := by
  have h0 := serviced_startup D initial (fun _ => value) (fun _ => true) 0
    (by simpa [enabledCount] using hD)
  have hD' : servicedOutput D initial (fun _ => value) (fun _ => true) D = value := by
    simpa only [Nat.zero_add] using always_enabled_delivery D initial (fun _ => value) 0
  exact ⟨h0, hD', by simpa [h0, hD'] using hv⟩

end Casper.Blocks.DelaySrl
