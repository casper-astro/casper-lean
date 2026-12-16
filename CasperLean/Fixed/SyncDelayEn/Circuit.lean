import CasperLean.Fixed.SyncDelayEn.Graph

namespace Casper.Fixed.SyncDelayEn
open SyncDelay (State Value Input Stream Graph Storage counterUpdate)

def Legal (c : Config) (x : Stream) : Prop :=
  c.programmable = true → ∀ t, (x t).delay < 2^width c

theorem fixed_legal (k : Storage) (d : Nat) (x : Stream) : Legal (fixed k d) x := by
  simp [Legal, fixed]

def load (c : Config) (a : Input) := if counted c then a.sync && a.en else a.sync
def lengthAt (c : Config) (a : Input) := if c.programmable then a.delay else c.delayLen

def advance (c : Config) (s : State) (a : Input) :=
  (load c a || decide (s.count ≠ 0)) && a.en

def strobe (s : State) := decide (1 = s.count) && s.advanced

def clock (g : Graph) (c : Config) (s : State) (a : Input) :=
  SyncDelay.clock g s (SyncDelay.ports (shared c) a)

/-- Reduce both register inputs and the public output by following actual
    wires. Only counted drawings contain the ungated advance register. -/
theorem routed_clock (c : Config) (s : State) (a : Input) :
    clock (generate c) c s a =
    (⟨counterUpdate (width c) s.count (load c a) (lengthAt c a) (advance c s a),
      if counted c then advance c s a else false⟩,
     .bit (if c.programmable then strobe s || (load c a && decide (a.delay = 0))
           else if c.delayLen = 0 then a.sync else strobe s)) := by
  rw [clock, shared_generator, SyncDelay.routed_clock]
  rcases c with ⟨k, d, p⟩
  cases p <;> cases d <;> rfl

def run (c : Config) (x : Stream) : Nat → State
  | 0 => ⟨0, false⟩
  | t+1 => (clock (generate c) c (run c x t) (x t)).1

def output (c : Config) (x : Stream) (t : Nat) : Value :=
  (clock (generate c) c (run c x t) (x t)).2

theorem run_shared (c : Config) (x : Stream) (t : Nat) :
    run c x t = SyncDelay.run (shared c) x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, clock, shared_generator, ih, SyncDelay.run]

theorem counter_bound (c : Config) (x : Stream) (t : Nat) :
    (run c x t).count < 2^width c := by
  rw [run_shared]
  exact SyncDelay.counter_bound (shared c) x t

theorem load_shared (c : Config) (a : Input) :
    load c a = SyncDelay.accepted (shared c) a := by
  rcases c with ⟨k, d, p⟩
  cases p <;> cases d <;> rfl

theorem sample_fits (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    lengthAt c (x t) < 2^width c :=
  SyncDelay.sample_fits (shared c) x hx t

theorem count_step (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    (run c x (t+1)).count =
      if load c (x t) then lengthAt c (x t)
      else (run c x t).count - (x t).en.toNat := by
  rw [run_shared, run_shared, load_shared]
  exact SyncDelay.count_step (shared c) x hx t

theorem advance_step (c : Config) (x : Stream) (t : Nat) :
    (run c x (t+1)).advanced =
      if counted c then advance c (run c x t) (x t) else false := by
  rw [run, routed_clock]

theorem qualified_load (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hc : counted c = true) :
    (run c x (t+1)).count =
      if (x t).en then
        if (x t).sync then lengthAt c (x t) else (run c x t).count - 1
      else (run c x t).count := by
  rw [count_step c x hx]
  cases he : (x t).en <;> simp [load, hc, he]

/-- The strobe on the current cycle can still be due when en is low.
    A low en prevents the next strobe even if the held count is one. -/
theorem disabled_stall (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hc : counted c = true) (he : (x t).en = false) :
    load c (x t) = false ∧ (run c x (t+1)).count = (run c x t).count ∧
    (run c x (t+1)).advanced = false ∧ strobe (run c x (t+1)) = false := by
  simp [qualified_load c x hx t hc, advance_step, advance, load, strobe, hc, he]

theorem due_service (c : Config) (x : Stream) (t : Nat) (hc : counted c = true) :
    strobe (run c x (t+1)) =
      (decide (1 = (run c x (t+1)).count) && (x t).en) := by
  have hu : SyncDelay.useCounter (shared c) = true := by
    rcases c with ⟨k, d, p⟩
    cases p <;> cases d <;> first | rfl | contradiction
  rw [run_shared]
  have h := SyncDelay.due_service (shared c) x (t+1) hu
  rw [SyncDelay.due, SyncDelay.gated, hu] at h
  exact h

theorem output_pins (c : Config) (x : Stream) (t : Nat) :
    output c x t = .bit
      (if c.programmable then strobe (run c x t) || (load c (x t) && decide ((x t).delay = 0))
       else if c.delayLen = 0 then (x t).sync else strobe (run c x t)) := by
  rw [output, routed_clock]

theorem programmable_zero (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hp : c.programmable = true) (hs : (x t).sync = true) (he : (x t).en = true)
    (hz : (x t).delay = 0) :
    output c x t = .bit true ∧ (run c x (t+1)).count = 0 := by
  simp [output_pins, count_step c x hx, lengthAt, load, counted, hp, hs, he, hz]

theorem due_survives_reload (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hc : counted c = true) (hd : strobe (run c x t) = true)
    (hs : (x t).sync = true) (he : (x t).en = true) :
    output c x t = .bit true ∧ (run c x (t+1)).count = lengthAt c (x t) := by
  refine ⟨?_, by simp [qualified_load c x hx t hc, he, hs]⟩
  rw [output_pins, hd]
  cases hp : c.programmable
  · have : c.delayLen ≠ 0 := by simp [counted, hp] at hc; omega
    simp [this]
  · rfl

end Casper.Fixed.SyncDelayEn
