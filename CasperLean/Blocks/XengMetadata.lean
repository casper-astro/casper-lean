import CasperLean.Blocks.SampleAndHoldComplete

/-!
# Three actual sample-and-hold children and the metadata output register

The controls are arbitrary Boolean histories. The theorem identifies the input
metadata event selected by the three nested schedules; it does not assume that
these controls select the same frame as the accumulator output. Typed zero is
the startup value. Optional absence is the interpreter's convention, and the
accepted child theorem proves that absence never occurs on these total inputs.
-/

namespace Casper.Xeng.Metadata
open Casper.HW Casper.SampleAndHold

structure Controls where
  firstSync : Nat → Bool
  middleSync : Nat → Bool
  outputSync : Nat → Bool

theorem sample_present (c : Casper.SampleAndHold.Config) (sync : Nat → Bool)
    (data : Nat → TV) (t : Nat) :
    ∃ v, Casper.SampleAndHold.execute c (inputs sync data) t = some v :=
  Casper.SampleAndHold.execute_present c sync data t

def held (c : Casper.SampleAndHold.Config) (sync : Nat → Bool)
    (data : Nat → TV) (t : Nat) : TV :=
  (Casper.SampleAndHold.execute c (inputs sync data) t).getD (zeroLike (data 0))

/-- The getD fallback is unreachable, discharged using actual child execution. -/
theorem held_realization (c : Casper.SampleAndHold.Config) (sync : Nat → Bool)
    (data : Nat → TV) (t : Nat) :
    Casper.SampleAndHold.execute c (inputs sync data) t = some (held c sync data t) := by
  obtain ⟨v, hv⟩ := sample_present c sync data t
  simp [held, hv]

theorem held_history (c : Casper.SampleAndHold.Config) (sync : Nat → Bool)
    (data : Nat → TV) (t : Nat) :
    held c sync data t = holdSpec (zeroLike (data 0)) data (period c) sync t := by
  rw [held, Casper.SampleAndHold.execute_history]
  rfl

def firstHeld (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) : Nat → TV := held c ctl.firstSync data

def middleHeld (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) : Nat → TV := held c ctl.middleSync (firstHeld c ctl data)

def outputHeld (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) : Nat → TV := held c ctl.outputSync (middleHeld c ctl data)

def registerState (initial : TV) (data : Nat → TV) : Nat → TV
  | 0 => initial
  | t + 1 => data t

def execute (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) : Option TV :=
  some (registerState (zeroLike (data 0)) (outputHeld c ctl data) t)

def firstSpec (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) : Nat → TV :=
  holdSpec (zeroLike (data 0)) data (period c) ctl.firstSync

def middleSpec (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) : Nat → TV :=
  holdSpec (zeroLike (data 0)) (firstSpec c ctl data) (period c) ctl.middleSync

def outputSpec (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) : Nat → TV :=
  holdSpec (zeroLike (data 0)) (middleSpec c ctl data) (period c) ctl.outputSync

def contract (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) : TV :=
  if t = 0 then zeroLike (data 0) else outputSpec c ctl data (t - 1)

theorem first_history (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) : firstHeld c ctl data t = firstSpec c ctl data t :=
  held_history c ctl.firstSync data t

theorem middle_history (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) : middleHeld c ctl data t = middleSpec c ctl data t := by
  have hf : firstHeld c ctl data = firstSpec c ctl data :=
    funext (first_history c ctl data)
  unfold middleHeld
  rw [held_history, hf]
  have hz : zeroLike (firstSpec c ctl data 0) = zeroLike (data 0) := rfl
  rw [hz]
  rfl

theorem output_history (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) : outputHeld c ctl data t = outputSpec c ctl data t := by
  have hm : middleHeld c ctl data = middleSpec c ctl data :=
    funext (middle_history c ctl data)
  unfold outputHeld
  rw [held_history, hm]
  have hz : zeroLike (middleSpec c ctl data 0) = zeroLike (data 0) := rfl
  rw [hz]
  rfl

theorem all_stages_refine (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) :
    firstHeld c ctl data t = firstSpec c ctl data t ∧
    middleHeld c ctl data t = middleSpec c ctl data t ∧
    outputHeld c ctl data t = outputSpec c ctl data t :=
  ⟨first_history c ctl data t, middle_history c ctl data t, output_history c ctl data t⟩

theorem register_startup (initial : TV) (data : Nat → TV) :
    registerState initial data 0 = initial := rfl

theorem register_step (initial : TV) (data : Nat → TV) (t : Nat) :
    registerState initial data (t + 1) = data t := rfl

theorem execute_history (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) : execute c ctl data t = some (contract c ctl data t) := by
  cases t with
  | zero => rfl
  | succ t => simp [execute, registerState, contract, output_history]

theorem register_exact_delay (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) (ht : 0 < t) :
    execute c ctl data t = some (outputHeld c ctl data (t - 1)) := by
  cases t with
  | zero => omega
  | succ t => rfl

/-- Original first-stage trigger identity, selected through all three actual
sampling times. Each hold samples at its selected trigger's successor. -/
def selectedEvent (c : Casper.SampleAndHold.Config) (ctl : Controls) (t : Nat) : Option Nat :=
  if t = 0 then none else
    (eventAt (period c) ctl.outputSync (t - 1)).bind (fun s3 =>
      (eventAt (period c) ctl.middleSync (s3 + 1)).bind (fun s2 =>
        eventAt (period c) ctl.firstSync (s2 + 1)))

theorem selected_event_contract (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) :
    execute c ctl data t = some (match selectedEvent c ctl t with
      | none => zeroLike (data 0)
      | some s => data (s + 1)) := by
  rw [execute_history]
  by_cases ht : t = 0
  · simp [contract, selectedEvent, ht]
  · simp only [contract, selectedEvent, ht, ↓reduceIte]
    cases h3 : eventAt (period c) ctl.outputSync (t - 1) with
    | none => simp [outputSpec, holdSpec, h3]
    | some s3 =>
      cases h2 : eventAt (period c) ctl.middleSync (s3 + 1) with
      | none => simp [outputSpec, middleSpec, holdSpec, h3, h2]
      | some s2 =>
        cases h1 : eventAt (period c) ctl.firstSync (s2 + 1) <;>
          simp [outputSpec, middleSpec, firstSpec, holdSpec, h3, h2, h1]

theorem nested_selected (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t s3 s2 s1 : Nat) (ht : t ≠ 0)
    (h3 : eventAt (period c) ctl.outputSync (t - 1) = some s3)
    (h2 : eventAt (period c) ctl.middleSync (s3 + 1) = some s2)
    (h1 : eventAt (period c) ctl.firstSync (s2 + 1) = some s1) :
    selectedEvent c ctl t = some s1 ∧ execute c ctl data t = some (data (s1 + 1)) := by
  have he : selectedEvent c ctl t = some s1 := by simp [selectedEvent, ht, h3, h2, h1]
  refine ⟨he, ?_⟩
  rw [selected_event_contract, he]

theorem selected_event_age (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (t s : Nat) (h : selectedEvent c ctl t = some s) : s + 5 ≤ t := by
  unfold selectedEvent at h
  split at h
  · contradiction
  · cases h3 : eventAt (period c) ctl.outputSync (t - 1) with
    | none => simp [h3] at h
    | some s3 =>
      cases h2 : eventAt (period c) ctl.middleSync (s3 + 1) with
      | none => simp [h3, h2] at h
      | some s2 =>
        have h1 : eventAt (period c) ctl.firstSync (s2 + 1) = some s := by
          simpa [h3, h2] using h
        have hb3 := ((eventAt_some_iff (period c) ctl.outputSync (t - 1) s3).mp h3).1
        have hb2 := ((eventAt_some_iff (period c) ctl.middleSync (s3 + 1) s2).mp h2).1
        have hb1 := ((eventAt_some_iff (period c) ctl.firstSync (s2 + 1) s).mp h1).1
        omega

theorem startup_through_four (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t : Nat) (ht : t ≤ 4) :
    selectedEvent c ctl t = none ∧ execute c ctl data t = some (zeroLike (data 0)) := by
  have he : selectedEvent c ctl t = none := by
    cases hh : selectedEvent c ctl t with
    | none => rfl
    | some s => have hb := selected_event_age c ctl t s hh; omega
  refine ⟨he, ?_⟩
  rw [selected_event_contract, he]

/-- Exact typed payload, including all metadata and the signed fixed-point
decode, is copied from the identified input event. -/
theorem selected_numerical (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (t s : Nat) (h : selectedEvent c ctl t = some s) :
    (execute c ctl data t).map
      (fun v => (v.ty, v.bits, v.val, (v.val : ℚ) / (2 : ℚ) ^ v.ty.bp)) =
    some ((data (s + 1)).ty, (data (s + 1)).bits, (data (s + 1)).val,
      ((data (s + 1)).val : ℚ) / (2 : ℚ) ^ (data (s + 1)).ty.bp) := by
  rw [selected_event_contract, h]
  rfl

def allSync : Controls := ⟨fun _ => true, fun _ => true, fun _ => true⟩

theorem all_sync_event (c : Casper.SampleAndHold.Config) (t : Nat) :
    selectedEvent c allSync (t + 5) = some t := by
  have hn : t + 5 ≠ 0 := by omega
  unfold selectedEvent
  rw [if_neg hn, show t + 5 - 1 = (t + 2) + 2 by omega]
  change (eventAt (period c) (fun _ => true) ((t + 2) + 2)).bind _ = _
  rw [eventAt_all_sync]
  simp only [Option.bind_some, allSync]
  rw [show t + 2 + 1 = (t + 1) + 2 by omega, eventAt_all_sync]
  simp only [Option.bind_some]
  simpa only [Nat.add_assoc] using eventAt_all_sync (period c) t

/-- Productive for every resolved period, with exact event identity and no
child-correctness or output-side service hypothesis. -/
theorem all_sync_delivery (c : Casper.SampleAndHold.Config) (data : Nat → TV) (t : Nat) :
    selectedEvent c allSync (t + 5) = some t ∧
    execute c allSync data (t + 5) = some (data (t + 1)) := by
  refine ⟨all_sync_event c t, ?_⟩
  rw [selected_event_contract, all_sync_event]

theorem delayed_control_counterexample (c : Casper.SampleAndHold.Config) :
    execute c allSync (fun t => bit (decide (t = 1))) 5 = some (bit true) ∧
    execute c allSync (fun t => bit (decide (t = 1))) 5 ≠ some (bit false) := by
  have he : execute c allSync (fun t => bit (decide (t = 1))) 5 = some (bit true) := by
    simpa using (all_sync_delivery c (fun t => bit (decide (t = 1))) 0).2
  refine ⟨he, ?_⟩
  rw [he]
  decide

def run (c : Casper.SampleAndHold.Config) (ctl : Controls) (data : Nat → TV)
    (horizon : Nat) : List (Option TV) :=
  (List.range (horizon + 1)).map (execute c ctl data)

theorem run_history (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (horizon : Nat) :
    run c ctl data horizon =
      (List.range (horizon + 1)).map (fun t => some (contract c ctl data t)) := by
  unfold run
  congr 1
  funext t
  exact execute_history c ctl data t

theorem run_length (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (horizon : Nat) : (run c ctl data horizon).length = horizon + 1 := by
  simp [run]

theorem run_sample (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (horizon t : Nat) (ht : t ≤ horizon) :
    (run c ctl data horizon)[t]? = some (execute c ctl data t) := by
  simp [run, show t < horizon + 1 by omega]

theorem run_prefix_consistent (c : Casper.SampleAndHold.Config) (ctl : Controls)
    (data : Nat → TV) (left right t : Nat) (hl : t ≤ left) (hr : t ≤ right) :
    (run c ctl data left)[t]? = (run c ctl data right)[t]? := by
  rw [run_sample c ctl data left t hl, run_sample c ctl data right t hr]

end Casper.Xeng.Metadata
