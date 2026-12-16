import CasperLean.Fixed.SyncDelay.Timing

namespace Casper.Fixed.SyncDelay

/-- The library drawing has one physical input. A host result is explicit
    because the saved mask still computes ceil(log2(DelayLen+1)). -/
def savedClock (d host : Nat) (s : State) (x : Input) : State × Value :=
  clock (savedGraph d host) s (ports ⟨.floating, d, false, false⟩ x)

theorem saved_clock_pins (d host : Nat) (s : State) (x : Input) :
    savedClock d host s x =
      (⟨counterUpdate (savedWidth host) s.count x.sync d (x.sync || decide (s.count ≠ 0)), false⟩,
       .bit (if d = 0 then x.sync else decide (1 = s.count))) := by
  cases d <;> rfl

def savedRun (d host : Nat) (x : Stream) : Nat → State
  | 0 => ⟨0, false⟩
  | t+1 => (savedClock d host (savedRun d host x t) (x t)).1

def savedOutput (d host : Nat) (x : Stream) (t : Nat) :=
  (savedClock d host (savedRun d host x t) (x t)).2

/-- Residue under the model's unsigned counter load convention. This does
    not predict a vendor conversion or diagnostic for an oversized Constant. -/
def loaded (d host : Nat) := d % 2^savedWidth host

theorem saved_count (d host : Nat) (x : Stream) (t : Nat) :
    (savedRun d host x t).count =
    (run ⟨.floating, loaded d host, false, false⟩ x t).count := by
  let c : Config := ⟨.floating, loaded d host, false, false⟩
  have hx : Legal c x := by simp [Legal, c]
  induction t with
  | zero => rfl
  | succ t ih =>
    change (savedRun d host x (t+1)).count = (run c x (t+1)).count
    rw [savedRun, saved_clock_pins, count_step c x hx, ih]
    change counterUpdate (savedWidth host) (run c x t).count (x t).sync d
        ((x t).sync || decide ((run c x t).count ≠ 0)) =
        if (x t).sync then loaded d host else (run c x t).count - 1
    have hp : 0 < 2^savedWidth host := Nat.pow_pos (by decide)
    have hcap := (width_le_iff c (savedWidth host)).mpr
      ⟨by unfold savedWidth; omega, Nat.mod_lt _ hp⟩
    have hlt := Nat.lt_of_lt_of_le (counter_bound c x t) (Nat.pow_le_pow_right (by decide) hcap)
    cases (x t).sync
    · by_cases hz : (run c x t).count = 0
      · simp [counterUpdate, hz]
      simp only [counterUpdate, Bool.false_eq_true, ↓reduceIte, Bool.false_or, decide_eq_true_eq,
        ite_eq_left hz]
      rw [show (run c x t).count + 2^savedWidth host - 1 =
        (run c x t).count - 1 + 2^savedWidth host by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rfl

theorem saved_timing (d host : Nat) (x : Stream) (t : Nat)
    (fits : d < 2^savedWidth host) :
    savedOutput d host x t = .bit
      (if d = 0 then (x t).sync else
        match latest ⟨.floating,d,false,false⟩ x t with
        | none => false
        | some u => decide (t = u+d)) := by
  refine Eq.trans ?_ (fixed_timing .floating d x t)
  rw [savedOutput, saved_clock_pins, saved_count, loaded, Nat.mod_eq_of_lt fits,
      output, routed_clock]
  cases d <;> rfl

theorem saved_underwidth (n : Nat) (hn : 2 ≤ n) (x : Stream) (t : Nat) :
    loaded (2^n) n = 0 ∧ (savedRun (2^n) n x t).count = 0 ∧
    savedOutput (2^n) n x t = .bit false := by
  have hl : loaded (2^n) n = 0 := by
    rw [loaded, show savedWidth n = n by unfold savedWidth; omega, Nat.mod_self]
  have hc : (savedRun (2^n) n x t).count = 0 := by
    rw [saved_count, hl, count_history _ _ (by simp [Legal]), remaining]
    cases latest _ _ _ <;> simp [sample]
  refine ⟨hl, hc, ?_⟩
  rw [savedOutput, saved_clock_pins, hc]
  simp

end Casper.Fixed.SyncDelay
