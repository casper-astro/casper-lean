import CasperLean.Blocks.BiRealUnscr4xControls
import CasperLean.Blocks.DelayBramFamilyContract

/-!
The half-vector data delay is represented by the source clock/enabled register
recurrence. These theorems connect that recurrence to the accepted child model's
independent input-history contract and then to its actual generated Netlist.run
execution. No child-output equation is a hypothesis.
-/
namespace Casper.BiRealUnscr4x

open Casper.HW

/-- All values, startup, stalls and unbounded clocks agree with the accepted
BRAM family's independently defined D-th-most-recent input history. -/
theorem holdDelay_history_bridge {α : Type} (D : Nat) (initial : α)
    (data : Nat → α) (en : Nat → Bool) (t : Nat) :
    Controls.holdDelay D initial en data t =
      Casper.DelayBram.historySpec D initial data en t := by
  induction t generalizing D with
  | zero => cases D <;> rfl
  | succ t ih =>
    cases D with
    | zero => rfl
    | succ D =>
      cases he : en t with
      | false =>
        rw [Controls.holdDelay_stall D initial en data t he,
          Casper.DelayBram.historySpec_hold (D + 1) (by omega) initial data en t he]
        exact ih (D + 1)
      | true =>
        rw [Controls.holdDelay_advance D initial en data t he,
          Casper.DelayBram.historySpec_step]
        simpa [he] using ih D

theorem enabledPrefix_child_bridge (en : Nat → Bool) (t : Nat) :
    Controls.enabledPrefix en t = Casper.Blocks.admittedHistory id en t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Controls.enabledPrefix, Casper.Blocks.admittedHistory]
    cases he : en t <;> simp [he, ih]

theorem eventAt_index_bridge (events : List Nat) (k : Nat) :
    Controls.eventAt events k = events[k]? := by
  induction events generalizing k with
  | nil => cases k <;> rfl
  | cons j js ih =>
    cases k with
    | zero => rfl
    | succ k => simpa [Controls.eventAt] using ih k

/-- Exact ghost origins agree independently of word equality. -/
theorem holdOrigin_child_bridge (D : Nat) (en : Nat → Bool) (t : Nat) :
    Controls.holdOrigin D en t = Casper.DelayBram.origin D en t := by
  cases D with
  | zero => rfl
  | succ D =>
    simp [Controls.holdOrigin, Casper.DelayBram.origin,
      eventAt_index_bridge, enabledPrefix_child_bridge]

theorem holdOrigin_service_rank (D t i : Nat) (hD : 0 < D) (en : Nat → Bool) :
    Controls.holdOrigin D en t = some i ↔
      i < t ∧ en i = true ∧
        Casper.Blocks.enabledCount en t = Casper.Blocks.enabledCount en (i + 1) + (D - 1) := by
  rw [holdOrigin_child_bridge]
  exact Casper.DelayBram.origin_iff D hD en t i

theorem holdOrigin_no_duplication (D u v i : Nat) (hD : 0 < D) (en : Nat → Bool)
    (hu : Controls.holdOrigin D en u = some i)
    (hv : Controls.holdOrigin D en v = some i) :
    Casper.Blocks.enabledCount en u = Casper.Blocks.enabledCount en v := by
  apply Casper.DelayBram.origin_no_duplication D hD en u v i
  · simpa only [holdOrigin_child_bridge] using hu
  · simpa only [holdOrigin_child_bridge] using hv

theorem holdOrigin_input_order (D a b u v : Nat) (hD : 0 < D) (en : Nat → Bool)
    (hab : a < b) (hu : Controls.holdOrigin D en u = some a)
    (hv : Controls.holdOrigin D en v = some b) : u < v := by
  apply Casper.DelayBram.origin_order D hD en a b u v hab
  · simpa only [holdOrigin_child_bridge] using hu
  · simpa only [holdOrigin_child_bridge] using hv

/-- Arbitrary stalls are allowed. The sole progress premise counts actual
input-side service events; no output production is assumed. -/
theorem holdDelay_finite_service_progress (D n T : Nat) (hD : 0 < D)
    (data : Nat → Nat) (en : Nat → Bool) (hnT : n + 1 ≤ T)
    (hen : en n = true)
    (hs : Casper.Blocks.enabledCount en (n + 1) + (D - 1) ≤
      Casper.Blocks.enabledCount en T) :
    ∃ t, n < t ∧ t ≤ T ∧ Controls.holdOrigin D en t = some n ∧
      Controls.holdDelay D 0 en data t = data n := by
  obtain ⟨t, hnt, ht, ho, hv⟩ :=
    Casper.DelayBram.event_progress D hD 0 data en n T hnT hen hs
  refine ⟨t, hnt, ht, ?_, ?_⟩
  · simpa only [holdOrigin_child_bridge] using ho
  · simpa only [holdDelay_history_bridge] using hv

theorem delay_bram_word_bridge (p : Casper.DelayBram.Config) (ty : Ty)
    (data : Nat → Nat) (en : Nat → Bool) (t : Nat) :
    Casper.DelayBram.wordSpec p ty data en t =
      some ⟨ty, Controls.holdDelay p.delayLen.toNat 0
        (Casper.DelayBram.service p en) data t⟩ := by
  simp only [Casper.DelayBram.wordSpec, holdDelay_history_bridge]

/-- The bridge reaches the child's actual Netlist.run, through its accepted
execute/stream_contract theorem, for every supported signed configuration. -/
theorem delay_bram_execution_bridge (p : Casper.DelayBram.Config)
    (hp : Casper.DelayBram.HasOutput p) (ty : Ty)
    (data : Nat → Nat) (en : Nat → Bool) (T t : Nat) (ht : t ≤ T) :
    Casper.DelayBram.sample
      (Casper.DelayBram.execute p (Casper.DelayBram.streamInputs ty data en T) T) 0 t =
      some ⟨ty, Controls.holdDelay p.delayLen.toNat 0
        (Casper.DelayBram.service p en) data t⟩ := by
  rw [Casper.DelayBram.stream_contract p hp ty data en T t ht, delay_bram_word_bridge]

theorem delay_bram_input_prefix_bridge (p : Casper.DelayBram.Config)
    (hp : Casper.DelayBram.HasOutput p) (ty : Ty)
    (data : Nat → Nat) (en : Nat → Bool) (ins : Casper.DelayBram.Inputs)
    (T t : Nat) (ht : t ≤ T) (hin : Casper.DelayBram.InputPrefix p ins T ty data en) :
    Casper.DelayBram.sample (Casper.DelayBram.execute p ins T) 0 t =
      some ⟨ty, Controls.holdDelay p.delayLen.toNat 0
        (Casper.DelayBram.service p en) data t⟩ := by
  rw [Casper.DelayBram.typed_sample p hp T t ht ins ty data en hin, delay_bram_word_bridge]

/-- Sync mode ignores an extra enable array and is a wall-clock delay. -/
theorem delay_bram_synchronous_bridge (p : Casper.DelayBram.Config)
    (hp : Casper.DelayBram.HasOutput p) (ha : p.async = false) (ty : Ty)
    (data : Nat → Nat) (en : Nat → Bool) (T t : Nat) (ht : t ≤ T) :
    Casper.DelayBram.sample
      (Casper.DelayBram.execute p (Casper.DelayBram.streamInputs ty data en T) T) 0 t =
      some ⟨ty, Controls.tap p.delayLen.toNat 0 data t⟩ := by
  rw [delay_bram_execution_bridge p hp ty data en T t ht]
  simp [Casper.DelayBram.service, ha, Controls.holdDelay_always]

/-- Async mode follows event indexing while the whole RAM child remains
connected to the same typed input streams. -/
theorem delay_bram_asynchronous_bridge (p : Casper.DelayBram.Config)
    (hp : Casper.DelayBram.HasOutput p) (ha : p.async = true) (ty : Ty)
    (data : Nat → Nat) (en : Nat → Bool) (T t : Nat) (ht : t ≤ T) :
    Casper.DelayBram.sample
      (Casper.DelayBram.execute p (Casper.DelayBram.streamInputs ty data en T) T) 0 t =
      some ⟨ty, Controls.holdDelay p.delayLen.toNat 0 en data t⟩ := by
  rw [delay_bram_execution_bridge p hp ty data en T t ht]
  simp [Casper.DelayBram.service, ha]

end Casper.BiRealUnscr4x
