import CasperLean.Fixed.SyncDelayEn.Circuit

namespace Casper.Fixed.SyncDelayEn
open SyncDelay (Stream)

def ticks (x : Stream) : Nat → Nat
  | 0 => 0
  | t+1 => ticks x t + (x t).en.toNat

def moved (x : Stream) : Nat → Bool
  | 0 => false
  | t+1 => (x t).en

theorem ticks_mono (x : Stream) (a b : Nat) (h : a ≤ b) : ticks x a ≤ ticks x b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]; exact Nat.le_refl _
    have := ih (by omega)
    rw [ticks]
    omega

theorem ticks_strict (x : Stream) (a b : Nat) (h : a < b) (hm : moved x b = true) :
    ticks x a < ticks x b := by
  cases b with
  | zero => omega
  | succ b =>
    have := ticks_mono x a b (by omega)
    rw [moved] at hm
    rw [ticks, hm]
    exact Nat.lt_succ_of_le this

/-- Last event before t. The generator supplies qualified events and
    the saved subsystem supplies raw triggers. -/
def latest (q : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | t+1 => if q t then some t else latest q t

def Last (q : Nat → Bool) (u t : Nat) : Prop :=
  u < t ∧ q u = true ∧ ∀ j, u < j → j < t → q j = false

theorem latest_iff (q : Nat → Bool) (u t : Nat) :
    latest q t = some u ↔ Last q u t := by
  induction t with
  | zero => simp [latest, Last]
  | succ t ih =>
    rw [latest]
    cases h : q t
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨hu, ha, hq⟩
        refine ⟨by omega, ha, ?_⟩
        intro j hj hj'
        by_cases he : j = t
        · exact he.symm ▸ h
        exact hq j hj (by omega)
      · rintro ⟨hu, ha, hq⟩
        have : u ≠ t := by intro he; subst u; simp [ha] at h
        exact ⟨by omega, ha, fun j hj hj' => hq j hj (by omega)⟩
    · simp only [↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, h, by intros; omega⟩
      · rintro ⟨hu, _, hq⟩
        by_cases he : u < t
        · have := hq t he (by omega)
          simp [h] at this
        omega

def balance (x : Stream) (q : Nat → Bool) (size : Nat → Nat) (t : Nat) : Nat :=
  match latest q t with
  | none => 0
  | some u => size u - (ticks x t - ticks x (u+1))

theorem balance_step (x : Stream) (q : Nat → Bool) (size : Nat → Nat) (t : Nat) :
    balance x q size (t+1) =
      if q t then size t else balance x q size t - (x t).en.toNat := by
  unfold balance
  rw [latest]
  cases h : q t
  · cases hu : latest q t with
    | none => simp
    | some u =>
      have hm := ticks_mono x (u+1) t ((latest_iff q u t).mp hu).1
      simp only [Bool.false_eq_true, ↓reduceIte, ticks]
      rw [ticks] at hm
      omega
  · simp

theorem balance_one (x : Stream) (q : Nat → Bool) (size : Nat → Nat) (t : Nat) :
    1 = balance x q size t ↔
      ∃ u, Last q u t ∧ size u = ticks x t - ticks x (u+1) + 1 := by
  unfold balance
  simp only [← latest_iff]
  cases latest q t with
  | none => simp
  | some u =>
    simp
    omega

def triggers (c : Config) (x : Stream) (t : Nat) := load c (x t)
def remaining (c : Config) (x : Stream) :=
  balance x (triggers c x) (fun u => lengthAt c (x u))

theorem count_history (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    (run c x t).count = remaining c x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count_step c x hx, ih]
    exact (balance_step x (triggers c x) (fun u => lengthAt c (x u)) t).symm

def expiry (c : Config) (x : Stream) (t : Nat) : Bool :=
  decide (1 = remaining c x t) && moved x t

def contract (c : Config) (x : Stream) (t : Nat) : Bool :=
  if c.programmable then expiry c x t || (triggers c x t && decide ((x t).delay = 0))
  else if c.delayLen = 0 then (x t).sync else expiry c x t

theorem strobe_history (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (hc : counted c = true) : strobe (run c x t) = expiry c x t := by
  cases t with
  | zero => rfl
  | succ t => rw [due_service c x t hc, count_history c x hx]; rfl

theorem output_history (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    output c x t = .bit (contract c x t) := by
  rw [output_pins, contract]
  by_cases hc : counted c = true
  · rw [strobe_history c x hx t hc]; rfl
  have h := (config_coverage c).2.2.mp (by simpa using hc)
  simp [h.1, h.2]

/-- Characterization of every counted expiry, including sampled delays.
    The accepting edge counts as the first service edge. -/
theorem expiry_iff (c : Config) (x : Stream) (t : Nat) (hc : counted c = true) :
    expiry c x t = true ↔ moved x t = true ∧
    ∃ u, Last (triggers c x) u t ∧ ticks x t = ticks x u + lengthAt c (x u) := by
  rw [expiry, Bool.and_eq_true, decide_eq_true_eq, remaining, balance_one]
  rw [and_comm]
  apply and_congr_right
  intro _
  apply exists_congr
  intro u
  apply and_congr_right
  intro hl
  have hm := ticks_mono x (u+1) t hl.1
  have he : (x u).en = true := by
    have := hl.2.1
    simp [triggers, load, hc] at this
    exact this.2
  simp only [ticks, he, Bool.toNat_true] at hm ⊢
  omega

end Casper.Fixed.SyncDelayEn
