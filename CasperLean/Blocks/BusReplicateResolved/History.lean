/- Independent, unbounded history contract for the resolved bus-replicate family. -/
import CasperLean.Blocks.BusReplicateResolved.Spec

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

@[simp] theorem presentWindow_zero (x : History) (t : ℕ) :
    PresentWindow 0 x t ↔ ∃ v, x t = some v := by
  constructor
  · intro h
    exact h t (by omega) (Nat.le_refl _)
  · rintro ⟨v, hv⟩ u hu hut
    have : u = t := by omega
    subst u
    exact ⟨v, hv⟩

@[simp] theorem presentWindow_at_zero (L : ℕ) (x : History) :
    PresentWindow L x 0 ↔ ∃ v, x 0 = some v := by
  constructor
  · intro h
    exact h 0 (by omega) (Nat.le_refl _)
  · rintro ⟨v, hv⟩ u hu hut
    have : u = 0 := by omega
    subst u
    exact ⟨v, hv⟩

theorem presentWindow_succ_time (L t : ℕ) (x : History) :
    PresentWindow (L+1) x (t+1) ↔
      PresentWindow L x (t+1) ∧ PresentWindow L x t := by
  constructor
  · intro h
    constructor
    · intro u hlo hhi
      exact h u (by omega) hhi
    · intro u hlo hhi
      exact h u (by omega) (by omega)
  · rintro ⟨hnow, hprev⟩ u hlo hhi
    by_cases hu : u ≤ t
    · exact hprev u (by omega) hu
    · have : u = t+1 := by omega
      subst u
      exact hnow (t+1) (by omega) (Nat.le_refl _)

@[simp] theorem chainSample_zero (x : History) (t : ℕ) :
    chainSample 0 x t = x t := rfl

theorem chainSample_at_zero (L : ℕ) (x : History) :
    chainSample (L+1) x 0 = (x 0).map (fun v => {v with bits := 0}) := by
  induction L with
  | zero => cases h : x 0 <;> simp [chainSample, oneDelay, h]
  | succ L ih =>
    change (chainSample (L+1) x 0).bind
      (fun now => some {now with bits := 0}) = _
    rw [ih]
    cases x 0 <;> rfl

theorem chainSample_step (L t : ℕ) (x : History) :
    chainSample (L+1) x (t+1) =
      (chainSample L x (t+1)).bind (fun _ => chainSample L x t) := by
  simp [chainSample, oneDelay]

private theorem option_bind_constant_presence (a b : Option TV) :
    (a.bind (fun _ => b)).isSome ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp

/-- The data path requires a contiguous window of present samples. This is the
exact optional-value convention, including startup and arbitrary holes. -/
theorem chainSample_presence (L : ℕ) (x : History) (t : ℕ) :
    (chainSample L x t).isSome ↔ PresentWindow L x t := by
  induction L generalizing t with
  | zero => simpa using (Option.isSome_iff_exists (x := x t))
  | succ L ih =>
    cases t with
    | zero =>
      rw [chainSample_at_zero, Option.isSome_map, presentWindow_at_zero]
      exact Option.isSome_iff_exists
    | succ t =>
      rw [chainSample_step, option_bind_constant_presence, ih, ih,
        presentWindow_succ_time]

theorem chainSample_absent_iff (L : ℕ) (x : History) (t : ℕ) :
    chainSample L x t = none ↔ ¬ PresentWindow L x t := by
  rw [← chainSample_presence]
  cases chainSample L x t <;> simp

/-- After fill, every present output is exactly the input word at clock t-L,
including its complete type and raw payload. -/
theorem chainSample_after_fill (L : ℕ) (x : History) (t : ℕ)
    (hL : L ≤ t) (hp : PresentWindow L x t) :
    chainSample L x t = x (t-L) := by
  induction L generalizing t with
  | zero => simp
  | succ L ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hw := (presentWindow_succ_time L t x).mp hp
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        ((chainSample_presence L x (t+1)).mpr hw.1)
      rw [chainSample_step, hv]
      simp only [Option.bind_some]
      simpa using ih t (by omega) hw.2

/-- Cascaded startup zeros inherit input clock 0's type. Later input type changes
do not retroactively change the origin of that startup word. -/
theorem chainSample_before_fill (L : ℕ) (x : History) (t : ℕ)
    (hL : t < L) (hp : PresentWindow L x t) :
    chainSample L x t = (x 0).map (fun v => {v with bits := 0}) := by
  induction L generalizing t with
  | zero => omega
  | succ L ih =>
    cases t with
    | zero => exact chainSample_at_zero L x
    | succ t =>
      have hw := (presentWindow_succ_time L t x).mp hp
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        ((chainSample_presence L x (t+1)).mpr hw.1)
      rw [chainSample_step, hv]
      simp only [Option.bind_some]
      exact ih t (by omega) hw.2

/-- Complete pointwise characterization, quantified over every latency, history,
clock and candidate output. The right side has no register recurrence. -/
theorem chainSample_exact (L : ℕ) (x : History) (t : ℕ) (v : TV) :
    chainSample L x t = some v ↔
      PresentWindow L x t ∧
        (if L ≤ t then x (t-L) = some v
         else (x 0).map (fun z => {z with bits := 0}) = some v) := by
  constructor
  · intro h
    have hp := (chainSample_presence L x t).mp (by simp [h])
    refine ⟨hp, ?_⟩
    by_cases hL : L ≤ t
    · simpa [hL, chainSample_after_fill L x t hL hp] using h
    · simpa [hL, chainSample_before_fill L x t (by omega) hp] using h
  · rintro ⟨hp, h⟩
    by_cases hL : L ≤ t
    · rw [chainSample_after_fill L x t hL hp]
      simpa [hL] using h
    · rw [chainSample_before_fill L x t (by omega) hp]
      simpa [hL] using h

theorem dataSpec_presence (R L : ℕ) (x : History) (t : ℕ) :
    (dataSpec R L x t).isSome ↔ PresentWindow L x t := by
  simpa [dataSpec, packedSample] using chainSample_presence L x t

theorem dataSpec_after_fill (R L : ℕ) (x : History) (t : ℕ)
    (hL : L ≤ t) (hp : PresentWindow L x t) :
    dataSpec R L x t = (x (t-L)).map (packedWord R) := by
  rw [dataSpec, chainSample_after_fill L x t hL hp]
  rfl

theorem dataSpec_before_fill (R L : ℕ) (x : History) (t : ℕ)
    (hL : t < L) (hp : PresentWindow L x t) :
    dataSpec R L x t =
      (x 0).map (fun v => packedWord R {v with bits := 0}) := by
  rw [dataSpec, chainSample_before_fill L x t hL hp]
  simp [packedSample, Function.comp_def]

theorem miscSpec_presence (L : ℕ) (x : History) (t : ℕ) :
    (miscSpec L x t).isSome ↔
      (∃ now, x t = some now) ∧ (L ≤ t → ∃ old, x (t-L) = some old) := by
  cases h : x t <;> by_cases ht : L ≤ t <;>
    simp [miscSpec, oneDelay, h, ht, Option.isSome_iff_exists]

theorem miscSpec_after_fill (L : ℕ) (x : History) (t : ℕ)
    (hL : L ≤ t) (hp : ∃ now, x t = some now) :
    miscSpec L x t = x (t-L) := by
  obtain ⟨v, hv⟩ := hp
  simp [miscSpec, oneDelay, hv, hL]

theorem miscSpec_before_fill (L : ℕ) (x : History) (t : ℕ) (v : TV)
    (hL : t < L) (hp : x t = some v) :
    miscSpec L x t = some {v with bits := 0} := by
  simp [miscSpec, oneDelay, hp, show ¬ L ≤ t by omega]

/-- Agreement of the complete input prefix implies agreement of a register's
sample; no future input is inspected. -/
theorem oneDelay_causal (L : ℕ) (x y : History) (t : ℕ)
    (h : ∀ u, u ≤ t → x u = y u) :
    oneDelay L x t = oneDelay L y t := by
  unfold oneDelay
  rw [h t (Nat.le_refl _), h (t-L) (Nat.sub_le t L)]

theorem chainSample_causal (L : ℕ) (x y : History) (t : ℕ)
    (h : ∀ u, u ≤ t → x u = y u) :
    chainSample L x t = chainSample L y t := by
  induction L generalizing t with
  | zero => exact h t (Nat.le_refl _)
  | succ L ih =>
    apply oneDelay_causal
    intro u hu
    apply ih
    intro v hv
    exact h v (Nat.le_trans hv hu)

theorem dataSpec_causal (R L : ℕ) (x y : History) (t : ℕ)
    (h : ∀ u, u ≤ t → x u = y u) :
    dataSpec R L x t = dataSpec R L y t := by
  rw [dataSpec, dataSpec, chainSample_causal L x y t h]

theorem miscSpec_causal (L : ℕ) (x y : History) (t : ℕ)
    (h : ∀ u, u ≤ t → x u = y u) :
    miscSpec L x t = miscSpec L y t := oneDelay_causal L x y t h

theorem inputSample_prefix_port (ins : Array (Array (Option TV)))
    (q T t : ℕ) (x : History) (hq : ins[q]? = some («prefix» T x)) (ht : t ≤ T) :
    inputSample ins q t = x t := by
  simp only [inputSample, hq, Option.bind_some]
  exact prefix_at T t x ht

/-- Arbitrarily long finite histories consistently represent the same infinite
history at each included clock. Truncating future inputs cannot change output. -/
theorem chainSample_prefix (L T t : ℕ) (x : History) (ht : t ≤ T) :
    chainSample L (fun u => («prefix» T x)[u]?.getD none) t = chainSample L x t := by
  apply chainSample_causal
  intro u hu
  exact prefix_at T u x (Nat.le_trans hu ht)

theorem dataSpec_prefix (R L T t : ℕ) (x : History) (ht : t ≤ T) :
    dataSpec R L (fun u => («prefix» T x)[u]?.getD none) t = dataSpec R L x t := by
  apply dataSpec_causal
  intro u hu
  exact prefix_at T u x (Nat.le_trans hu ht)

theorem miscSpec_prefix (L T t : ℕ) (x : History) (ht : t ≤ T) :
    miscSpec L (fun u => («prefix» T x)[u]?.getD none) t = miscSpec L x t := by
  apply miscSpec_causal
  intro u hu
  exact prefix_at T u x (Nat.le_trans hu ht)

theorem presentWindow_total (L : ℕ) (v : ℕ → TV) (t : ℕ) :
    PresentWindow L (fun u => some (v u)) t := by
  intro u _ _
  exact ⟨v u, rfl⟩

theorem chainSample_total (L : ℕ) (v : ℕ → TV) (t : ℕ) :
    chainSample L (fun u => some (v u)) t =
      some (if L ≤ t then v (t-L) else {v 0 with bits := 0}) := by
  by_cases h : L ≤ t
  · simp [h, chainSample_after_fill L _ t h (presentWindow_total L v t)]
  · simp [h, chainSample_before_fill L _ t (by omega) (presentWindow_total L v t)]

theorem dataSpec_total (R L : ℕ) (v : ℕ → TV) (t : ℕ) :
    dataSpec R L (fun u => some (v u)) t =
      some (packedWord R (if L ≤ t then v (t-L) else {v 0 with bits := 0})) := by
  simp [dataSpec, packedSample, chainSample_total]

theorem miscSpec_total (L : ℕ) (v : ℕ → TV) (t : ℕ) :
    miscSpec L (fun u => some (v u)) t =
      some (if L ≤ t then v (t-L) else {v t with bits := 0}) := by
  by_cases h : L ≤ t <;> simp [miscSpec, oneDelay, h]

/-- Fixed input type gives exact L-cycle latency and zero initialization, for
every clock and every payload history. No finiteness or periodicity premise. -/
theorem dataSpec_fixed_type (R L : ℕ) (ty : Ty) (bits : ℕ → ℕ) (t : ℕ) :
    dataSpec R L (fun u => some ⟨ty, bits u⟩) t =
      some ⟨{w := R*ty.w}, if L ≤ t then packedBits R ty.w (bits (t-L)) else 0⟩ := by
  rw [dataSpec_total]
  by_cases h : L ≤ t <;> simp [h, packedWord]

theorem miscSpec_fixed_type (L : ℕ) (ty : Ty) (bits : ℕ → ℕ) (t : ℕ) :
    miscSpec L (fun u => some ⟨ty, bits u⟩) t =
      some ⟨ty, if L ≤ t then bits (t-L) else 0⟩ := by
  rw [miscSpec_total]
  by_cases h : L ≤ t <;> simp [h]

/-- Every event is delivered at its specified clock under the exact input-side
service condition; there is no output-present antecedent. -/
theorem chainSample_delivery (L : ℕ) (x : History) (u : ℕ) (v : TV)
    (hx : x u = some v)
    (service : ∀ k, u ≤ k → k ≤ u+L → ∃ w, x k = some w) :
    chainSample L x (u+L) = some v := by
  have hp : PresentWindow L x (u+L) := by
    intro k hlo hhi
    exact service k (by omega) hhi
  rw [chainSample_after_fill L x (u+L) (by omega) hp]
  simpa using hx

theorem dataSpec_delivery (R L : ℕ) (x : History) (u : ℕ) (v : TV)
    (hx : x u = some v)
    (service : ∀ k, u ≤ k → k ≤ u+L → ∃ w, x k = some w) :
    dataSpec R L x (u+L) = some (packedWord R v) := by
  simp [dataSpec, packedSample, chainSample_delivery L x u v hx service]

/-- The single misc delay needs only the source and delivery endpoints present;
its optional semantics do not require the data chain's intermediate window. -/
theorem miscSpec_delivery (L : ℕ) (x : History) (u : ℕ) (v : TV)
    (hx : x u = some v) (service : ∃ now, x (u+L) = some now) :
    miscSpec L x (u+L) = some v := by
  rw [miscSpec_after_fill L x (u+L) (by omega) service]
  simpa using hx

theorem deliverySlot_eq_iff (L u v j k : ℕ) :
    deliverySlot L u j = deliverySlot L v k ↔ u = v ∧ j = k := by
  simp [deliverySlot]

theorem deliverySlot_injective (L : ℕ) :
    Function.Injective (fun p : ℕ × ℕ => deliverySlot L p.1 p.2) := by
  rintro ⟨u,j⟩ ⟨v,k⟩ h
  have h' := (deliverySlot_eq_iff L u v j k).mp h
  exact Prod.ext h'.1 h'.2

theorem deliverySlot_order (L u v j k : ℕ) :
    (deliverySlot L u j).1 < (deliverySlot L v k).1 ↔ u < v := by
  simp [deliverySlot]

theorem deliverySlot_surjective_after_fill (L t j : ℕ) (ht : L ≤ t) :
    ∃ u, deliverySlot L u j = (t,j) := by
  refine ⟨t-L, ?_⟩
  simp [deliverySlot, Nat.sub_add_cancel ht]

@[simp] theorem sourceEvent_delivery (L u : ℕ) :
    sourceEvent L (u+L) = some u := by
  simp [sourceEvent]

theorem sourceEvent_before_fill (L t : ℕ) (ht : t < L) :
    sourceEvent L t = none := by
  simp [sourceEvent, show ¬ L ≤ t by omega]

theorem sourceEvent_unique (L t u : ℕ) :
    sourceEvent L t = some u ↔ L ≤ t ∧ t = u+L := by
  by_cases h : L ≤ t
  · simp [sourceEvent, h]
    omega
  · simp [sourceEvent, h]

/-- A delivered word carries the specified input clock even when other input
events have equal payloads. Slot injectivity supplies lane/event uniqueness. -/
theorem dataSpec_delivery_identity (R L : ℕ) (x : History) (u : ℕ) (v : TV)
    (hx : x u = some v)
    (service : ∀ k, u ≤ k → k ≤ u+L → ∃ w, x k = some w) :
    dataSpec R L x (u+L) = some (packedWord R v) ∧
      sourceEvent L (u+L) = some u := by
  exact ⟨dataSpec_delivery R L x u v hx service, sourceEvent_delivery L u⟩

def witnessWord : TV := ⟨{w := 1}, 1⟩

def holeHistory (t : ℕ) : Option TV := if t = 1 then none else some witnessWord

/-- An intermediate hole distinguishes cascaded unit delays from one delay of
the same total latency. This difference must not be erased by a runner bridge. -/
theorem hole_distinguishes_data_misc (R : ℕ) :
    dataSpec R 2 holeHistory 2 = none ∧
      miscSpec 2 holeHistory 2 = some witnessWord := by
  simp [dataSpec, packedSample, chainSample, oneDelay, miscSpec, holeHistory]

def movingTypeHistory (t : ℕ) : Option TV := some ⟨{w := t+1}, 1⟩

theorem moving_type_startup :
    chainSample 2 movingTypeHistory 1 = some ⟨{w := 1}, 0⟩ ∧
      miscSpec 2 movingTypeHistory 1 = some ⟨{w := 2}, 0⟩ := by
  decide

def absentAtZeroHistory (t : ℕ) : Option TV :=
  if t = 0 then none else some witnessWord

theorem startup_absence_distinguishes_data_misc (R : ℕ) :
    dataSpec R 2 absentAtZeroHistory 1 = none ∧
      miscSpec 2 absentAtZeroHistory 1 = some ⟨{w := 1}, 0⟩ := by
  simp [dataSpec, packedSample, chainSample, oneDelay, miscSpec,
    absentAtZeroHistory, witnessWord]

theorem packedBits_one_positive (R w : ℕ) (hR : 0 < R) :
    0 < packedBits R w 1 := by
  cases R with
  | zero => omega
  | succ R =>
    simp only [packedBits, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      Nat.zero_mul, Nat.pow_zero, Nat.one_mul]
    omega

/-- Useful-operation witness for every positive replication count and every
latency, including zero latency. The delivered word has a nonzero payload. -/
theorem productive_nonzero_witness (R L : ℕ) (hR : 0 < R) :
    Fitted witnessWord ∧
      dataSpec R L (fun _ => some witnessWord) L = some (packedWord R witnessWord) ∧
      0 < (packedWord R witnessWord).bits := by
  refine ⟨by change (1 : ℕ) < 2^1; decide, ?_, ?_⟩
  · simp [dataSpec_total]
  · exact packedBits_one_positive R 1 hR

/-- Every positive latency has a distinguishable zero startup and later nonzero
delivery, for every positive replication count. -/
theorem startup_delivery_distinct (R L : ℕ) (hR : 0 < R) (hL : 0 < L) :
    dataSpec R L (fun _ => some witnessWord) 0 ≠
      dataSpec R L (fun _ => some witnessWord) L := by
  intro h
  have hbits := congrArg (fun o : Option TV => o.map TV.bits) h
  have hpos := packedBits_one_positive R 1 hR
  simp [dataSpec_total, show ¬ L ≤ 0 by omega, packedWord, witnessWord] at hbits
  omega

end Casper.Blocks.BusReplicateResolved
