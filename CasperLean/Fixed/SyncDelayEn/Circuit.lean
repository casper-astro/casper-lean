import CasperLean.Fixed.SyncDelayEn.Graph

namespace Casper.Fixed.SyncDelayEn
open SyncDelay (State Value Input Stream Graph Storage counterUpdate)

def Legal (c : Config) (x : Stream) : Prop :=
  c.programmable = true → ∀ t, (x t).delay < 2^width c

theorem fixed_legal (k : Storage) (d : Nat) (x : Stream) : Legal (fixed k d) x := by
  simp [Legal, fixed]

def load (_c : Config) (a : Input) : Bool := a.sync
def lengthAt (c : Config) (a : Input) := if c.programmable then a.delay else c.delayLen

def advance (_c : Config) (s : State) (a : Input) : Bool :=
  a.sync || ((a.sync || decide (s.count ≠ 0)) && a.en)

def due (s : State) : Bool := decide (1 = s.count)

def clock (g : Graph) (c : Config) (s : State) (a : Input) :=
  SyncDelay.clock g s (SyncDelay.ports (shared c) a)

/-- Reduce the counter state update and public output by following actual
    wires of SID 238 / fixed `sync_delay_init.m` (no ungated advance register). -/
theorem routed_clock (c : Config) (s : State) (a : Input) :
    clock (generate c) c s a =
    (⟨counterUpdate (width c) s.count (load c a) (lengthAt c a) (advance c s a)⟩,
     .bit (if c.programmable then due s || (load c a && decide (a.delay = 0))
           else if c.delayLen = 0 then a.sync else due s)) := by
  rw [clock, shared_generator, SyncDelay.routed_clock]
  rcases c with ⟨k, d, p⟩
  cases p <;> cases d <;> rfl

def run (c : Config) (x : Stream) : Nat → State
  | 0 => ⟨0⟩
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
    load c a = SyncDelay.accepted (shared c) a := rfl

theorem sample_fits (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    lengthAt c (x t) < 2^width c :=
  SyncDelay.sample_fits (shared c) x hx t

theorem count_step (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    (run c x (t+1)).count =
      if load c (x t) then lengthAt c (x t)
      else (run c x t).count - (x t).en.toNat := by
  rw [run_shared, run_shared, load_shared]
  exact SyncDelay.count_step (shared c) x hx t

/-- Real `.slx` SID 238 loads `DelayLen` whenever `In = 1` (even when `en = 0` via `Logical2`)
    and freezes the counter whenever `In = 0` and `en = 0`. -/
theorem sync_load_priority (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    (run c x (t+1)).count =
      if (x t).sync then lengthAt c (x t)
      else if (x t).en then (run c x t).count - 1
      else (run c x t).count := by
  rw [count_step c x hx]
  cases hs : (x t).sync <;> cases (x t).en <;> simp [load, hs]

/-- During an `en = 0` stall without reload, the counter freezes and `due` (`count = 1`)
    is held rather than dropped! -/
theorem disabled_stall (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hs : (x t).sync = false) (he : (x t).en = false) :
    (run c x (t+1)).count = (run c x t).count ∧
    due (run c x (t+1)) = due (run c x t) := by
  have hcnt : (run c x (t+1)).count = (run c x t).count := by
    simp [sync_load_priority c x hx t, hs, he]
  exact ⟨hcnt, by simp [due, hcnt]⟩

theorem output_pins (c : Config) (x : Stream) (t : Nat) :
    output c x t = .bit
      (if c.programmable then due (run c x t) || (load c (x t) && decide ((x t).delay = 0))
       else if c.delayLen = 0 then (x t).sync else due (run c x t)) := by
  rw [output, routed_clock]

theorem programmable_zero (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hp : c.programmable = true) (hs : (x t).sync = true) (hz : (x t).delay = 0) :
    output c x t = .bit true ∧ (run c x (t+1)).count = 0 := by
  simp [output_pins, count_step c x hx, lengthAt, load, hp, hs, hz]

theorem due_survives_reload (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hc : counted c = true) (hd : due (run c x t) = true) (hs : (x t).sync = true) :
    output c x t = .bit true ∧ (run c x (t+1)).count = lengthAt c (x t) := by
  refine ⟨?_, by simp [sync_load_priority c x hx t, hs]⟩
  rw [output_pins, hd]
  cases hp : c.programmable
  · have : c.delayLen ≠ 0 := by simp [counted, hp] at hc; omega
    simp [this]
  · rfl

end Casper.Fixed.SyncDelayEn
