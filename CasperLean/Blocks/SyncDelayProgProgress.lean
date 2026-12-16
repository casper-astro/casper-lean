/- Productive arbitrary histories and distinguishing programmable-sync cases. -/
import CasperLean.Blocks.SyncDelayProgEvents

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exactly the two public input ports. -/
def syncProgInputs (s : ℕ → Bool) (d : ℕ → TV) : ℕ → ℕ → Option TV :=
  fun p t => if p = 1 then some (syncTV (s t)) else if p = 2 then some (d t) else none

theorem syncProgInputs_sync (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ) :
    syncProgInputs s d 1 t = some (syncTV (s t)) := by simp [syncProgInputs]

theorem syncProgInputs_delay (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ) :
    syncProgInputs s d 2 t = some (d t) := by simp [syncProgInputs]

/-- Present legal programming always produces a Boolean value on every clock;
no event service hypothesis is needed merely for a present result. -/
theorem syncDelayProg_total_productive (w : ℕ) (hw : 0 < w)
    (s : ℕ → Bool) (d : ℕ → TV) (hbp : ∀ t, (d t).ty.bp = 0) (fuel t : ℕ) :
    (syncDelayProgDrawing w).out (syncProgInputs s d) fuel 1 t =
      some (syncTV (SyncDelayProgContract w s d t)) := by
  apply syncDelayProg_out_event_contract w hw _ fuel t s d
  · intro u hu; exact syncProgInputs_sync s d u
  · intro u hu; exact syncProgInputs_delay s d u
  · intro u hu; exact hbp u

private theorem sdpSyncTV_injective (a b : Bool) : syncTV a = syncTV b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Every actual high output names exactly the surviving input sync and its
sampled programming word. Arbitrary earlier history is admitted. -/
theorem syncDelayProg_physical_event_iff (w : ℕ) (hw : 0 < w)
    (s : ℕ → Bool) (d : ℕ → TV) (hbp : ∀ t, (d t).ty.bp = 0) (fuel t : ℕ) :
    (syncDelayProgDrawing w).out (syncProgInputs s d) fuel 1 t = some (syncTV true) ↔
      ∃ u, u < t ∧ s u = true ∧
        (∀ v, u < v → v < t → s v = false) ∧
        0 < syncProgLoad w (d u) ∧ t = u + syncProgLoad w (d u) := by
  rw [syncDelayProg_total_productive w hw s d hbp fuel t]
  simp only [Option.some.injEq,sdpSyncTV_injective]
  exact syncDelayProg_event_identity w s d t

/-- Ordered clock identities observed on the executable public output. -/
def syncProgPulseTimes (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (fuel T : ℕ) : List ℕ :=
  (List.range (T+1)).filter fun t =>
    decide ((syncDelayProgDrawing w).out (syncProgInputs s d) fuel 1 t = some (syncTV true))

/-- Independent event-time list for the surviving sampled input events. -/
def syncProgDueTimes (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) (T : ℕ) : List ℕ :=
  (List.range (T+1)).filter (SyncDelayProgContract w s d)

/-- Exact event sequence for every arbitrary finite prefix, with no hidden
loss, insertion or reordering behind identical Boolean payloads. -/
theorem syncDelayProg_events_exact (w : ℕ) (hw : 0 < w)
    (s : ℕ → Bool) (d : ℕ → TV) (hbp : ∀ t, (d t).ty.bp = 0) (fuel T : ℕ) :
    syncProgPulseTimes w s d fuel T = syncProgDueTimes w s d T := by
  unfold syncProgPulseTimes syncProgDueTimes
  apply List.filter_congr
  intro t ht
  rw [syncDelayProg_total_productive w hw s d hbp fuel t]
  simp only [Option.some.injEq,sdpSyncTV_injective]
  cases SyncDelayProgContract w s d t <;> decide

theorem syncDelayProg_pulse_times_nodup (w : ℕ) (s : ℕ → Bool)
    (d : ℕ → TV) (fuel T : ℕ) : (syncProgPulseTimes w s d fuel T).Nodup := by
  exact List.Pairwise.filter _ List.nodup_range

theorem syncDelayProg_pulse_times_ordered (w : ℕ) (s : ℕ → Bool)
    (d : ℕ → TV) (fuel T : ℕ) : (syncProgPulseTimes w s d fuel T).Pairwise (· < ·) := by
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- The service condition refers only to input triggers and sampled programs.
It requires arbitrarily late positive loads with enough time before a retrigger. -/
def SyncDelayProgService (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV) : Prop :=
  ∀ N, ∃ u, N ≤ u ∧ s u = true ∧ 0 < syncProgLoad w (d u) ∧
    ∀ v, u < v → v < u + syncProgLoad w (d u) → s v = false

/-- Infinitely recurring serviced input events give infinitely recurring
actual output pulses. The hypothesis does not assume output production. -/
theorem syncDelayProg_unbounded_progress (w : ℕ) (hw : 0 < w)
    (s : ℕ → Bool) (d : ℕ → TV) (hbp : ∀ t, (d t).ty.bp = 0)
    (hservice : SyncDelayProgService w s d) (fuel : ℕ) :
    ∀ N, ∃ t, N ≤ t ∧
      (syncDelayProgDrawing w).out (syncProgInputs s d) fuel 1 t = some (syncTV true) := by
  intro N
  obtain ⟨u,hN,hs,hload,hquiet⟩ := hservice N
  refine ⟨u+syncProgLoad w (d u),by omega,?_⟩
  rw [syncDelayProg_total_productive w hw s d hbp,
    syncDelayProg_delivery w s d u hs hload hquiet]

/-- Every fitting positive programmed delay admits a periodic infinite
productive service history, including unit delay and arbitrary counter widths. -/
theorem syncDelayProg_service_satisfiable (w D : ℕ) (hD : 0 < D) (hfit : D < 2^w) :
    SyncDelayProgService w (fun t => decide (t % D = 0))
      (fun _ => (⟨{w := w},D⟩ : TV)) := by
  intro N
  have hload : syncProgLoad w (⟨{w := w},D⟩ : TV) = D := by
    rw [syncProgLoad_unsigned,Nat.mod_eq_of_lt hfit]
  refine ⟨N*D,?_,by simp,by simpa [hload] using hD,?_⟩
  · have h := Nat.mul_le_mul_left N (show 1 ≤ D by omega)
    simpa using h
  · intro v hv hbound
    rw [hload] at hbound
    have hrem : v % D = v - N*D := by
      calc
        v % D = (N*D + (v-N*D)) % D := by congr 1; omega
        _ = (v-N*D) % D := by simp [Nat.add_mod]
        _ = v-N*D := Nat.mod_eq_of_lt (by omega)
    simp [hrem,show v-N*D ≠ 0 by omega]

/-- Unit sampled delay is an exact one-clock trigger register for all histories. -/
theorem syncDelayProg_unit_history (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV)
    (hload : ∀ t, syncProgLoad w (d t) = 1) (t : ℕ) :
    SyncDelayProgContract w s d (t+1) = s t := by
  rw [← syncProgOutput_contract]
  have hbound : syncProgCount w s d t ≤ 1 := by
    induction t with
    | zero => simp [syncProgCount]
    | succ n ih =>
      simp only [syncProgCount,hload]
      split_ifs <;> omega
  cases hs : s t <;> simp [syncProgOutput,syncProgCount,hs,hload]
  all_goals split_ifs <;> omega

/-- The saved circuit sees no new event after a zero load, regardless of
previous history. A trigger at the observation clock is unrestricted. -/
theorem syncDelayProg_saved_zero (w : ℕ) (hw : 0 < w)
    (s : ℕ → Bool) (d : ℕ → TV) (hbp : ∀ j, (d j).ty.bp = 0) (fuel u t : ℕ)
    (hu : u < t) (hs : s u = true) (hz : syncProgLoad w (d u) = 0)
    (quiet : ∀ j, u < j → j < t → s j = false) :
    syncProgCount w s d t = 0 ∧
    (syncDelayProgDrawing w).out (syncProgInputs s d) fuel 1 t = some (syncTV false) := by
  have last := (syncProg_last_iff s t u).mpr ⟨hu, hs, quiet⟩
  rw [syncProgCount_last, syncDelayProg_total_productive w hw s d hbp]
  simp [SyncDelayProgContract, last, hz, Nat.ne_of_gt hu]

/-- Exact physical sample and residual count after any trigger. This includes
a new trigger on the due clock, irrespective of that trigger's own delay. -/
theorem syncDelayProg_saved_countdown (w : ℕ) (hw : 0 < w)
    (s : ℕ → Bool) (d : ℕ → TV) (hbp : ∀ j, (d j).ty.bp = 0) (fuel u t : ℕ)
    (hu : u < t) (hs : s u = true) (quiet : ∀ j, u < j → j < t → s j = false) :
    syncProgCount w s d t = syncProgLoad w (d u) - (t-u-1) ∧
    (syncDelayProgDrawing w).out (syncProgInputs s d) fuel 1 t =
      some (syncTV (decide (t = u + syncProgLoad w (d u)))) := by
  have last := (syncProg_last_iff s t u).mpr ⟨hu, hs, quiet⟩
  rw [syncProgCount_last, syncDelayProg_total_productive w hw s d hbp]
  simp [SyncDelayProgContract, last]

/-- Two physical runs may differ in all unsampled words and in overwritten
loads. Only the surviving load has to agree. -/
theorem syncDelayProg_saved_sampling (w : ℕ) (hw : 0 < w) (s : ℕ → Bool)
    (a b : ℕ → TV) (ha : ∀ j, (a j).ty.bp = 0) (hb : ∀ j, (b j).ty.bp = 0)
    (t f g : ℕ)
    (same : ∀ u, syncLast s t = some u → syncProgLoad w (a u) = syncProgLoad w (b u)) :
    (syncDelayProgDrawing w).out (syncProgInputs s a) f 1 t =
      (syncDelayProgDrawing w).out (syncProgInputs s b) g 1 t := by
  rw [syncDelayProg_total_productive w hw s a ha, syncDelayProg_total_productive w hw s b hb,
    (syncDelayProg_latest_sample w s a b t same).2]

/-- With sync continuously high, each next output tests the immediately
preceding load for one. Larger loads can be postponed forever by retriggers. -/
theorem syncDelayProg_held_sync (w : ℕ) (d : ℕ → TV) (t : ℕ) :
    SyncDelayProgContract w (fun _ => true) d (t+1) =
      decide (syncProgLoad w (d t) = 1) := by
  rw [← syncProgOutput_contract]
  simp [syncProgOutput,syncProgCount]

/-- A concrete infinite legal history blocks pulse progress when the service
condition is removed; this obstruction is preserved rather than repaired. -/
theorem syncDelayProg_starvation_witness (t : ℕ) :
    SyncDelayProgContract 2 (fun _ => true) (fun _ => (⟨{w := 2},2⟩ : TV)) t = false := by
  cases t with
  | zero => rfl
  | succ t => rw [syncDelayProg_held_sync]; decide

/-- Consecutive equal programs identify different syncs: the first countdown
is cancelled and the second is delivered at its own due clock. -/
theorem syncDelayProg_retrigger_witness :
    let s := fun t => decide (t = 0 ∨ t = 1)
    let d := fun _ => (⟨{w := 2},2⟩ : TV)
    SyncDelayProgContract 2 s d 2 = false ∧
    SyncDelayProgContract 2 s d 3 = true ∧ syncLast s 3 = some 1 := by decide

/-- A new sync exactly at an earlier due clock preserves that old output,
then loads the next event. No accidental same-cycle cancellation is permitted. -/
theorem syncDelayProg_due_reload_witness :
    let s := fun t => decide (t = 0 ∨ t = 2)
    let d := fun t => (⟨{w := 2},if t = 0 then 2 else 1⟩ : TV)
    SyncDelayProgContract 2 s d 2 = true ∧ syncLast s 2 = some 0 ∧
    SyncDelayProgContract 2 s d 3 = true ∧ syncLast s 3 = some 2 := by decide

/-- Signed negative programming wraps by decoded value into the counter width;
unsigned overflow wraps too, while changing width changes the due clock. -/
theorem syncDelayProg_numeric_witness :
    syncProgLoad 4 (⟨{w := 8,arith := .signed},255⟩ : TV) = 15 ∧
    syncProgLoad 3 (⟨{w := 8,arith := .signed},255⟩ : TV) = 7 ∧
    syncProgLoad 4 (⟨{w := 8},16⟩ : TV) = 0 ∧
    syncProgLoad 1 (⟨{w := 8},1⟩ : TV) = 1 := by decide

end Casper.Blocks
