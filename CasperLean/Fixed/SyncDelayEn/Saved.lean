import CasperLean.Fixed.SyncDelayEn.SavedGraph
import CasperLean.Fixed.SyncDelayEn.Timing

namespace Casper.Fixed.SyncDelayEn
open SyncDelay (Storage Stream Value counterUpdate)

def savedRun (d host : Nat) (x : Stream) : Nat → Nat
  | 0 => 0
  | t+1 => (savedClock (savedGraph d host) (savedRun d host x t) (x t)).1

def savedOutput (d host : Nat) (x : Stream) (t : Nat) : Value :=
  (savedClock (savedGraph d host) (savedRun d host x t) (x t)).2

/-- If the host supplies too small a width this is the modular model's
    interpretation only. The vendor may reject the oversized constant. -/
def residue (d host : Nat) := d % 2^savedWidth host

theorem saved_bound (d host : Nat) (x : Stream) (t : Nat) :
    savedRun d host x t < 2^savedWidth host := by
  have hp : 0 < 2^savedWidth host := Nat.pow_pos (by decide)
  induction t with
  | zero => exact hp
  | succ t ih =>
    rw [savedRun, saved_clock_pins]
    simp only [counterUpdate]
    split
    · split <;> exact Nat.mod_lt _ hp
    · exact ih

theorem saved_step (d host : Nat) (x : Stream) (t : Nat) :
    savedRun d host x (t+1) =
      if (x t).sync then residue d host else savedRun d host x t - (x t).en.toNat := by
  rw [savedRun, saved_clock_pins]
  cases (x t).sync
  · by_cases hz : savedRun d host x t = 0
    · simp [hz, counterUpdate]
    have h := saved_bound d host x t
    have hm : (savedRun d host x t + 2^savedWidth host - 1) % 2^savedWidth host =
        savedRun d host x t - 1 := by
      rw [show savedRun d host x t + 2^savedWidth host - 1 =
        savedRun d host x t - 1 + 2^savedWidth host by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    cases (x t).en <;> simp [hz, counterUpdate, hm]
  · rfl

def rawSync (x : Stream) (t : Nat) := (x t).sync

theorem saved_count (d host : Nat) (x : Stream) (t : Nat) :
    savedRun d host x t = balance x (rawSync x) (fun _ => residue d host) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [saved_step, balance_step, ih]; rfl

theorem saved_complete (d host : Nat) (x : Stream) (t : Nat) :
    savedGraph d host = savedLayout (savedRows d (max 2 host)) ∧
    savedRun d host x t < 2^savedWidth host ∧
    savedRun d host x t = balance x (rawSync x) (fun _ => residue d host) t ∧
    savedOutput d host x t = .bit
      (if d = 0 then (x t).sync
       else decide (1 = balance x (rawSync x) (fun _ => residue d host) t)) := by
  refine ⟨saved_layout d host, saved_bound d host x t, saved_count d host x t, ?_⟩
  rw [savedOutput, saved_clock_pins, saved_count]

/-- SID 238 retains a level output, with no previous-enable requirement. -/
theorem saved_timing (d host : Nat) (x : Stream) (t : Nat)
    (hd : 0 < d) (fits : d < 2^savedWidth host) :
    savedOutput d host x t = .bit true ↔
      ∃ u, Last (rawSync x) u t ∧ d = ticks x t - ticks x (u+1) + 1 := by
  rw [(saved_complete d host x t).2.2.2, ite_eq_right (Nat.ne_of_gt hd),
      Value.bit.injEq, decide_eq_true_eq, balance_one, residue, Nat.mod_eq_of_lt fits]

theorem saved_zero (host : Nat) (x : Stream) (t : Nat) :
    savedOutput 0 host x t = .bit (x t).sync := by
  rw [savedOutput, saved_clock_pins]; rfl

theorem saved_delivery (d host : Nat) (x : Stream) (u T : Nat)
    (hd : 0 < d) (fits : d < 2^savedWidth host)
    (hl : Last (rawSync x) u T) (hs : ticks x (u+1) + (d-1) ≤ ticks x T) :
    ∃ t, u < t ∧ t ≤ T ∧ savedOutput d host x t = .bit true := by
  obtain ⟨hu, ha, hq⟩ := hl
  have hit : ∃ t, u < t ∧ t ≤ T ∧ ticks x t = ticks x (u+1) + (d-1) := by
    by_cases h : d = 1
    · exact ⟨u+1, by omega, hu, by omega⟩
    obtain ⟨t, ht, ht', _, hn⟩ :=
      service_reaches x (u+1) (ticks x (u+1) + (d-1)) T (by omega) hu hs
    exact ⟨t, by omega, ht', hn⟩
  obtain ⟨t, ht, ht', hn⟩ := hit
  refine ⟨t, ht, ht', (saved_timing d host x t hd fits).mpr ?_⟩
  exact ⟨u, ⟨ht, ha, fun j hj hj' => hq j hj (by omega)⟩, by omega⟩

/-- Exact state and output equivalence between `Casper.Fixed.SyncDelayEn` (`fixed k d`)
    and verbatim `.slx` SID 238 (`savedGraph d host`) whenever `d` fits in `savedWidth host`. -/
theorem saved_agreement (k : Storage) (d host : Nat) (x : Stream) (t : Nat)
    (fits : d < 2^savedWidth host) :
    (run (fixed k d) x t).count = savedRun d host x t ∧
    output (fixed k d) x t = savedOutput d host x t := by
  have hc : (run (fixed k d) x t).count = savedRun d host x t := by
    rw [count_history _ _ (fixed_legal k d x), saved_count, remaining, residue, Nat.mod_eq_of_lt fits]
    rfl
  refine ⟨hc, ?_⟩
  rw [output_pins, savedOutput, saved_clock_pins, ← hc]
  by_cases hd : d = 0 <;> simp [fixed, due, hd]

/-- Both `savedGraph` (SID 238) and fixed `SyncDelayEn` load `d` on `sync = true`
    even when `en = false`. -/
theorem saved_disabled_load (k : Storage) (d host : Nat) (x : Stream) (t : Nat)
    (fits : d < 2^savedWidth host) (hs : (x t).sync = true) (_he : (x t).en = false) :
    savedRun d host x (t+1) = d ∧ (run (fixed k d) x (t+1)).count = d := by
  have h1 : savedRun d host x (t+1) = d := by
    rw [saved_step, hs, residue, Nat.mod_eq_of_lt fits]; rfl
  exact ⟨h1, (saved_agreement k d host x (t+1) fits).1.trans h1⟩

theorem saved_held_due (d host : Nat) (x : Stream) (t : Nat) (hd : 0 < d)
    (hone : savedRun d host x t = 1) (hs : (x t).sync = false) (he : (x t).en = false) :
    savedOutput d host x t = .bit true ∧ savedOutput d host x (t+1) = .bit true := by
  simp [savedOutput, saved_clock_pins, saved_step, hone, hs, he, Nat.ne_of_gt hd]

def isolated (initialEnable : Bool) : Stream :=
  fun j => ⟨decide (j = 0), initialEnable && decide (j = 0), 0⟩

theorem saved_isolated_agreement (k : Storage) (initialEnable : Bool) :
    savedOutput 1 1 (isolated initialEnable) 1 = .bit true ∧
    savedOutput 1 1 (isolated initialEnable) 2 = .bit true ∧
    output (fixed k 1) (isolated initialEnable) 1 = .bit true ∧
    output (fixed k 1) (isolated initialEnable) 2 = .bit true := by
  rw [(saved_agreement k 1 1 (isolated initialEnable) 1 (by decide)).2,
    (saved_agreement k 1 1 (isolated initialEnable) 2 (by decide)).2]
  cases initialEnable <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem saved_rounding_gap (k : Storage) (n : Nat) (hn : 2 ≤ n) :
    savedWidth n = n ∧ ¬ (2^n < 2^savedWidth n : Prop) ∧
    width (fixed k (2^n)) = n+1 ∧ 2^n < 2^width (fixed k (2^n)) := by
  have hw : savedWidth n = n := Nat.max_eq_right hn
  exact ⟨hw, by rw [hw]; exact Nat.lt_irrefl _, power_boundary k false n hn,
    (load_capacity (fixed k (2^n))).2⟩

theorem saved_underwidth (n : Nat) (hn : 2 ≤ n) (x : Stream) (t : Nat) :
    residue (2^n) n = 0 ∧ savedRun (2^n) n x t = 0 ∧
    savedOutput (2^n) n x t = .bit false := by
  have hz : residue (2^n) n = 0 := by
    rw [residue, show savedWidth n = n from Nat.max_eq_right hn, Nat.mod_self]
  have h : savedRun (2^n) n x t = 0 := by
    rw [saved_count, balance, hz]
    cases latest _ _ <;> simp
  exact ⟨hz, h, by rw [savedOutput, saved_clock_pins, h]; simp⟩

end Casper.Fixed.SyncDelayEn
