/-
Independent input-event specification for delay_bram_en_plus. The physical
addressed-memory and Netlist.run bridge is proved in the companion values file.
This file uses only accepted main modules, and gives payload-independent event
identity, ordering, service conditions, and useful-operation witnesses.
-/
import CasperLean.Blocks.BusDelayCompleteOptional
import CasperLean.Blocks.DelayEnableLemmas

namespace Casper.Blocks.DelayBramEnPlusComplete

/-- The input event whose word is in the current circular read slot. The
definition records input clocks, independently of all payload values. -/
def readOrigin (D : ℕ) (en : ℕ → Bool) (s : ℕ) : Option ℕ :=
  if D = 0 then none else (admittedHistory id en s)[D-1]?

/-- Independent newest-first admission-history contract, followed by L
unconditional clock cycles of RAM output latency. -/
def dataSpec (D L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) : ℕ :=
  if t < L then 0 else servicedOutput D 0 x en (t-L)

/-- The physical valid port is a clock-delayed enable, not a filled-memory
predicate. It is false only during its own L-cycle startup or a delayed stall. -/
def validSpec (L : ℕ) (en : ℕ → Bool) (t : ℕ) : Bool :=
  if t < L then false else en (t-L)

/-- Public delivered-event identity. Unfilled startup and an invalid clock
have no delivered event even when the raw data pin contains a repeated word. -/
def deliveryOrigin (D L : ℕ) (en : ℕ → Bool) (t : ℕ) : Option ℕ :=
  if t < L then none
  else if en (t-L) then readOrigin D en (t-L) else none

/-- The operational enabled-register recurrence equals an independent
input-admission-history lookup. Neither side assumes the other is correct. -/
theorem pipeline_history (D : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) :
    enabledPipeline D x en t = servicedOutput D 0 x en t := by
  induction t generalizing D with
  | zero => cases D <;> rfl
  | succ t ih =>
    cases D with
    | zero => rfl
    | succ D =>
      rw [enabledPipeline_succ_time, servicedOutput_succ_time]
      cases he : en t <;> simp [ih]

/-- Interface used by the physical-memory proof: D enabled stages are sampled
L clock cycles earlier, with a distinct unconditional RAM startup. -/
theorem dataSpec_pipeline (D L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) :
    dataSpec D L x en t =
      if t < L then 0 else enabledPipeline D x en (t-L) := by
  simp [dataSpec, pipeline_history]

private theorem history_map {α : Type} (x : ℕ → α) (en : ℕ → Bool) (t : ℕ) :
    admittedHistory x en t = (admittedHistory id en t).map x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [admittedHistory]
    split_ifs <;> simp [ih]

/-- Every word is selected by its independent source event, so equal payloads
cannot conceal an event-identity error. -/
theorem history_readOrigin (D : ℕ) (hD : 0 < D) (x : ℕ → ℕ)
    (en : ℕ → Bool) (s : ℕ) :
    servicedOutput D 0 x en s = ((readOrigin D en s).map x).getD 0 := by
  rw [servicedOutput, history_map]
  simp [readOrigin, show D ≠ 0 by omega]

theorem dataSpec_readOrigin (D L : ℕ) (hD : 0 < D) (x : ℕ → ℕ)
    (en : ℕ → Bool) (t : ℕ) :
    dataSpec D L x en t =
      if t < L then 0 else ((readOrigin D en (t-L)).map x).getD 0 := by
  simp [dataSpec, history_readOrigin D hD]

/-- Service count is monotone under arbitrary stalls. -/
theorem eventCount_mono (en : ℕ → Bool) : Monotone (enabledCount en) := by
  apply monotone_nat_of_le_succ
  intro s
  simp only [enabledCount]
  split_ifs <;> omega

private theorem history_origin_iff (en : ℕ → Bool) (s j n : ℕ) :
    (admittedHistory id en s)[j]? = some n ↔
      n < s ∧ en n = true ∧
        enabledCount en s = enabledCount en (n+1) + j := by
  induction s generalizing j with
  | zero => simp [admittedHistory]
  | succ s ih =>
    cases he : en s with
    | false =>
      have hc : enabledCount en (s+1) = enabledCount en s := by
        simp [enabledCount, he]
      simp only [admittedHistory, he, Bool.false_eq_true, ↓reduceIte]
      rw [ih, hc]
      constructor
      · rintro ⟨hn, hen, hcount⟩
        exact ⟨by omega, hen, hcount⟩
      · rintro ⟨hn, hen, hcount⟩
        have hne : n ≠ s := by intro h; subst n; simp [he] at hen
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
          have hc : enabledCount en (s+1) = enabledCount en s + 1 := by
            simp [enabledCount, he]
          have hns : n = s := by
            by_contra h
            have hm := eventCount_mono en (show n+1 ≤ s by omega)
            omega
          exact hns.symm
      | succ j =>
        simp only [admittedHistory, he, ↓reduceIte, List.getElem?_cons_succ]
        rw [ih]
        have hc : enabledCount en (s+1) = enabledCount en s + 1 := by
          simp [enabledCount, he]
        constructor
        · rintro ⟨hn, hen, hcount⟩
          exact ⟨by omega, hen, by omega⟩
        · rintro ⟨hn, hen, hcount⟩
          have hns : n ≠ s := by
            intro h
            subst n
            omega
          exact ⟨by omega, hen, by omega⟩

/-- Exact rank of an event in the circular read slot. Count is taken before
the current read/write edge; the read uses the old word. -/
theorem readOrigin_iff (D : ℕ) (hD : 0 < D) (en : ℕ → Bool) (s n : ℕ) :
    readOrigin D en s = some n ↔
      n < s ∧ en n = true ∧
        enabledCount en s = enabledCount en n + D := by
  simp only [readOrigin, show D ≠ 0 by omega, ↓reduceIte, history_origin_iff]
  constructor
  · rintro ⟨hn, hen, hc⟩
    have hs : enabledCount en (n+1) = enabledCount en n + 1 := by
      simp [enabledCount, hen]
    exact ⟨hn, hen, by omega⟩
  · rintro ⟨hn, hen, hc⟩
    have hs : enabledCount en (n+1) = enabledCount en n + 1 := by
      simp [enabledCount, hen]
    exact ⟨hn, hen, by omega⟩

/-- A delivered event is precisely an enabled read D input admissions later,
then L wall-clock cycles of output latency. The read itself is a later service
event; disabled clocks with the same raw data are not additional deliveries. -/
theorem deliveryOrigin_iff (D L : ℕ) (hD : 0 < D) (en : ℕ → Bool) (t n : ℕ) :
    deliveryOrigin D L en t = some n ↔
      L ≤ t ∧ en (t-L) = true ∧ n < t-L ∧ en n = true ∧
        enabledCount en (t-L) = enabledCount en n + D := by
  by_cases ht : t < L
  · simp [deliveryOrigin, ht, show ¬ L ≤ t by omega]
  · have hl : L ≤ t := by omega
    cases he : en (t-L) <;>
      simp [deliveryOrigin, ht, he, hl, readOrigin_iff D hD]

theorem delivery_valid (D L : ℕ) (hD : 0 < D) (en : ℕ → Bool) (t n : ℕ)
    (ho : deliveryOrigin D L en t = some n) : validSpec L en t = true := by
  obtain ⟨hl, he, _⟩ := (deliveryOrigin_iff D L hD en t n).mp ho
  simp [validSpec, show ¬ t < L by omega, he]

/-- Delivery preserves raw payload exactly, with no arithmetic or masking. -/
theorem delivery_value (D L : ℕ) (hD : 0 < D) (x : ℕ → ℕ)
    (en : ℕ → Bool) (t n : ℕ) (ho : deliveryOrigin D L en t = some n) :
    dataSpec D L x en t = x n := by
  obtain ⟨hl, he, hn, hen, hc⟩ := (deliveryOrigin_iff D L hD en t n).mp ho
  have hr := (readOrigin_iff D hD en (t-L) n).mpr ⟨hn, hen, hc⟩
  simp [dataSpec_readOrigin D L hD, show ¬ t < L by omega, hr]

private theorem service_time_unique (en : ℕ → Bool) (s r : ℕ)
    (hs : en s = true) (hr : en r = true)
    (hc : enabledCount en s = enabledCount en r) : s = r := by
  by_contra hne
  by_cases hsr : s < r
  · have hm := eventCount_mono en (show s+1 ≤ r by omega)
    have hp : enabledCount en (s+1) = enabledCount en s + 1 := by
      simp [enabledCount, hs]
    omega
  · have hm := eventCount_mono en (show r+1 ≤ s by omega)
    have hp : enabledCount en (r+1) = enabledCount en r + 1 := by
      simp [enabledCount, hr]
    omega

/-- No input event can appear at two different valid output clocks. The
statement distinguishes input-clock identities even when every payload equals. -/
theorem delivery_no_duplication (D L : ℕ) (hD : 0 < D) (en : ℕ → Bool)
    (t u n : ℕ) (ht : deliveryOrigin D L en t = some n)
    (hu : deliveryOrigin D L en u = some n) : t = u := by
  obtain ⟨hlt, het, _, _, hct⟩ := (deliveryOrigin_iff D L hD en t n).mp ht
  obtain ⟨hlu, heu, _, _, hcu⟩ := (deliveryOrigin_iff D L hD en u n).mp hu
  have hs := service_time_unique en (t-L) (u-L) het heu (by omega)
  omega

/-- Increasing valid output clocks preserve the strict order of input events. -/
theorem delivery_order (D L : ℕ) (hD : 0 < D) (en : ℕ → Bool)
    (t u n m : ℕ) (ht : deliveryOrigin D L en t = some n)
    (hu : deliveryOrigin D L en u = some m) (htu : t < u) : n < m := by
  obtain ⟨hlt, het, _, _, hct⟩ := (deliveryOrigin_iff D L hD en t n).mp ht
  obtain ⟨hlu, _, _, _, hcu⟩ := (deliveryOrigin_iff D L hD en u m).mp hu
  have hm := eventCount_mono en (show t-L+1 ≤ u-L by omega)
  have hp : enabledCount en (t-L+1) = enabledCount en (t-L) + 1 := by
    simp [enabledCount, het]
  by_contra hnm
  have hi := eventCount_mono en (show m ≤ n by omega)
  omega

/-- Unfilled storage has no input origin, even though its initialized payload
is zero and the independent valid pipeline may already assert true. -/
theorem readOrigin_startup (D : ℕ) (hD : 0 < D) (en : ℕ → Bool) (s : ℕ)
    (hc : enabledCount en s < D) : readOrigin D en s = none := by
  cases ho : readOrigin D en s with
  | none => rfl
  | some n =>
    have h := (readOrigin_iff D hD en s n).mp ho
    omega

/-- Explicit input-side service is sufficient: no conclusion about the output
or about child correctness occurs in the premise. -/
theorem delivery_progress (D L : ℕ) (hD : 0 < D) (x : ℕ → ℕ)
    (en : ℕ → Bool) (n : ℕ) (hen : en n = true)
    (service : ∃ s, n < s ∧ en s = true ∧
      enabledCount en s = enabledCount en n + D) :
    ∃ t, n < t ∧ deliveryOrigin D L en t = some n ∧
      validSpec L en t = true ∧ dataSpec D L x en t = x n := by
  obtain ⟨s, hns, hs, hc⟩ := service
  have ho : deliveryOrigin D L en (s+L) = some n := by
    apply (deliveryOrigin_iff D L hD en (s+L) n).mpr
    exact ⟨by omega, by simpa using hs, by omega, hen, by simpa using hc⟩
  exact ⟨s+L, by omega, ho, delivery_valid D L hD en (s+L) n ho,
    delivery_value D L hD x en (s+L) n ho⟩

private theorem service_reaches (en : ℕ → Bool) (k T : ℕ)
    (h : k < enabledCount en T) :
    ∃ s, s < T ∧ en s = true ∧ enabledCount en s = k := by
  induction T with
  | zero => simp [enabledCount] at h
  | succ T ih =>
    by_cases hk : k < enabledCount en T
    · obtain ⟨s, hs, he, hc⟩ := ih hk
      exact ⟨s, by omega, he, hc⟩
    · cases he : en T with
      | false => simp [enabledCount, he] at h; omega
      | true =>
        have hc : enabledCount en (T+1) = enabledCount en T + 1 := by
          simp [enabledCount, he]
        exact ⟨T, by omega, he, by omega⟩

/-- A quantified finite service bound guarantees delivery before T+L. This
also states precisely how much service is needed to drain a selected event. -/
theorem delivery_bounded_progress (D L : ℕ) (hD : 0 < D) (x : ℕ → ℕ)
    (en : ℕ → Bool) (n T : ℕ) (hen : en n = true)
    (hservice : enabledCount en n + D < enabledCount en T) :
    ∃ t, n < t ∧ t < T+L ∧ deliveryOrigin D L en t = some n ∧
      validSpec L en t = true ∧ dataSpec D L x en t = x n := by
  obtain ⟨s, hsT, hs, hc⟩ := service_reaches en (enabledCount en n+D) T hservice
  have hns : n < s := by
    by_contra h
    have hm := eventCount_mono en (show s ≤ n by omega)
    omega
  have ho : deliveryOrigin D L en (s+L) = some n := by
    apply (deliveryOrigin_iff D L hD en (s+L) n).mpr
    exact ⟨by omega, by simpa using hs, by omega, hen, by simpa using hc⟩
  exact ⟨s+L, by omega, by omega, ho, delivery_valid D L hD en (s+L) n ho,
    delivery_value D L hD x en (s+L) n ho⟩

/-- Unbounded input service gives eventual unique delivery for every admitted
event. Fairness concerns the input enable count alone. -/
theorem delivery_fair_progress (D L : ℕ) (hD : 0 < D) (x : ℕ → ℕ)
    (en : ℕ → Bool) (fair : ∀ k, ∃ T, k < enabledCount en T)
    (n : ℕ) (hen : en n = true) :
    ∃ t, n < t ∧ deliveryOrigin D L en t = some n ∧
      validSpec L en t = true ∧ dataSpec D L x en t = x n ∧
      ∀ u, deliveryOrigin D L en u = some n → u = t := by
  obtain ⟨T, hT⟩ := fair (enabledCount en n+D)
  obtain ⟨t, hnt, _, ho, hv, hx⟩ :=
    delivery_bounded_progress D L hD x en n T hen hT
  exact ⟨t, hnt, ho, hv, hx, fun u hu => delivery_no_duplication D L hD en u t n hu ho⟩

theorem always_count (t : ℕ) : enabledCount (fun _ => true) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [enabledCount, ih]

/-- Continuous service is a legal productive witness for every positive
storage length and every nonnegative latency, including D=1 and L=0. -/
theorem always_delivery (D L : ℕ) (hD : 0 < D) (x : ℕ → ℕ) (n : ℕ) :
    deliveryOrigin D L (fun _ => true) (n+D+L) = some n ∧
      validSpec L (fun _ => true) (n+D+L) = true ∧
      dataSpec D L x (fun _ => true) (n+D+L) = x n := by
  have ho : deliveryOrigin D L (fun _ => true) (n+D+L) = some n := by
    apply (deliveryOrigin_iff D L hD (fun _ => true) (n+D+L) n).mpr
    refine ⟨by omega, rfl, by omega, rfl, ?_⟩
    simp [always_count]
  exact ⟨ho, delivery_valid D L hD _ _ _ ho, delivery_value D L hD x _ _ _ ho⟩

/-- Valid is already true on its first eligible output cycle under continuous
enable although no D-word storage history exists yet. -/
theorem valid_during_fill (D L : ℕ) (hD : 0 < D) (x : ℕ → ℕ) :
    validSpec L (fun _ => true) L = true ∧
      dataSpec D L x (fun _ => true) L = 0 ∧
      deliveryOrigin D L (fun _ => true) L = none := by
  simp [validSpec, dataSpec, deliveryOrigin, readOrigin, servicedOutput,
    admittedHistory, show D ≠ 0 by omega]

theorem zero_clock_latency (D : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) :
    dataSpec D 0 x en t = servicedOutput D 0 x en t ∧
      validSpec 0 en t = en t := by
  simp [dataSpec, validSpec]

/-- A stall repeats the raw data pin but creates no duplicate valid delivery.
The following enabled read delivers the same old word exactly once. -/
theorem stall_witness :
    let en : ℕ → Bool := fun s => decide (s=0 ∨ s=2)
    (dataSpec 1 1 (fun _ => 7) en 2, validSpec 1 en 2, deliveryOrigin 1 1 en 2) =
      (7, false, none) ∧
    (dataSpec 1 1 (fun _ => 7) en 3, validSpec 1 en 3, deliveryOrigin 1 1 en 3) =
      (7, true, some 0) := by decide

/-- Distinct delivered input events remain distinguishable when all payloads
are equal; neither origin nor the ordering results compare data words. -/
theorem equal_payload_origins_witness :
    (dataSpec 1 0 (fun _ => 7) (fun _ => true) 1,
      deliveryOrigin 1 0 (fun _ => true) 1) = (7, some 0) ∧
    (dataSpec 1 0 (fun _ => 7) (fun _ => true) 2,
      deliveryOrigin 1 0 (fun _ => true) 2) = (7, some 1) := by decide

/-- No later input value or control can influence an already observed output. -/
theorem dataSpec_input_prefix (D L : ℕ) (x y : ℕ → ℕ) (en en' : ℕ → Bool)
    (t : ℕ) (hx : ∀ s ≤ t, x s = y s) (he : ∀ s < t, en s = en' s) :
    dataSpec D L x en t = dataSpec D L y en' t := by
  by_cases ht : t < L
  · simp [dataSpec, ht]
  · simp only [dataSpec, ht, ↓reduceIte]
    apply servicedOutput_congr
    · intro s hs
      exact hx s (by omega)
    · intro s hs
      exact he s (by omega)

end Casper.Blocks.DelayBramEnPlusComplete
