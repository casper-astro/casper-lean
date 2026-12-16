import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-!
# Exact optional-history semantics of a cascade of one-cycle delays

The repository's ordinary Delay primitive first requires its *current* input
to be present, then reads its preceding input (or zeroes the current payload
at time zero). This is not a physical valid signal. The independent closed
form below records the resulting finite presence window, including arbitrary
holes and changing payload metadata.
-/

namespace Casper.Blocks.DelayTree

universe u

open scoped Classical

/-- One ordinary one-cycle Delay, with the repository's current-presence guard. -/
def delaySample {α : Type u} (zero : α → α) (x : ℕ → Option α) (t : ℕ) : Option α :=
  (x t).bind fun v => if t = 0 then some (zero v) else x (t - 1)

/-- Executable composition of primitive delays. No public contract is called here. -/
def cascade {α : Type u} (zero : α → α) : ℕ → (ℕ → Option α) → ℕ → Option α
  | 0, x => x
  | d + 1, x => delaySample zero (cascade zero d x)

/-- Every source sample in the closed, saturated lookback interval exists. -/
def PresentWindow {α : Type u} (x : ℕ → Option α) (d t : ℕ) : Prop :=
  ∀ s, t - d ≤ s → s ≤ t → (x s).isSome = true

/-- Independent input-history specification, without recursive circuit evaluation. -/
noncomputable def historySpec {α : Type u} (zero : α → α) (d : ℕ)
    (x : ℕ → Option α) (t : ℕ) : Option α := by
  classical
  exact if PresentWindow x d t then
    if d ≤ t then x (t - d) else (x 0).map zero
  else none

@[simp] theorem presentWindow_zero_delay {α : Type u} (x : ℕ → Option α) (t : ℕ) :
    PresentWindow x 0 t ↔ (x t).isSome = true := by
  constructor
  · intro h
    exact h t (by omega) (by omega)
  · intro h s hlo hhi
    have hs : s = t := by omega
    simpa [hs] using h

@[simp] theorem presentWindow_zero_time {α : Type u} (x : ℕ → Option α) (d : ℕ) :
    PresentWindow x d 0 ↔ (x 0).isSome = true := by
  constructor
  · intro h
    exact h 0 (by omega) (by omega)
  · intro h s hlo hhi
    have hs : s = 0 := by omega
    simpa [hs] using h

theorem presentWindow_succ {α : Type u} (x : ℕ → Option α) (d t : ℕ) :
    PresentWindow x (d + 1) (t + 1) ↔
      PresentWindow x d (t + 1) ∧ PresentWindow x d t := by
  constructor
  · intro h
    constructor <;> intro s hlo hhi <;> apply h s <;> omega
  · rintro ⟨hnow, hpast⟩ s hlo hhi
    by_cases hs : s ≤ t
    · exact hpast s (by omega) hs
    · have hs' : s = t + 1 := by omega
      exact hnow s (by omega) hhi

theorem historySpec_isSome {α : Type u} (zero : α → α) (d : ℕ)
    (x : ℕ → Option α) (t : ℕ) :
    (historySpec zero d x t).isSome = true ↔ PresentWindow x d t := by
  classical
  unfold historySpec
  by_cases hw : PresentWindow x d t
  · simp only [hw, ↓reduceIte, iff_true]
    split_ifs with hdt
    · exact hw (t - d) (by omega) (by omega)
    · simpa using hw 0 (by omega) (by omega)
  · simp [hw]

@[simp] theorem historySpec_zero_delay {α : Type u} (zero : α → α)
    (x : ℕ → Option α) (t : ℕ) : historySpec zero 0 x t = x t := by
  classical
  cases hx : x t <;> simp [historySpec, hx]

theorem historySpec_zero_time {α : Type u} (zero : α → α)
    (d : ℕ) (x : ℕ → Option α) :
    historySpec zero (d + 1) x 0 = (x 0).map zero := by
  classical
  cases hx : x 0 <;> simp [historySpec, hx]

theorem historySpec_succ {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → Option α) (t : ℕ) :
    historySpec zero (d + 1) x t = delaySample zero (historySpec zero d x) t := by
  classical
  cases t with
  | zero =>
    rw [historySpec_zero_time]
    cases d with
    | zero => cases hx : x 0 <;> simp [delaySample, hx]
    | succ d =>
      simp only [delaySample, historySpec_zero_time, ↓reduceIte]
      cases hx : x 0 <;> simp [hzero]
  | succ t =>
    have hs : PresentWindow x (d + 1) (t + 1) ↔
        PresentWindow x d (t + 1) ∧ PresentWindow x d t := presentWindow_succ x d t
    by_cases hn : PresentWindow x d (t + 1)
    · have hex : ∃ v, historySpec zero d x (t + 1) = some v :=
        Option.isSome_iff_exists.mp ((historySpec_isSome zero d x (t + 1)).mpr hn)
      obtain ⟨v, hv⟩ := hex
      simp only [delaySample, hv, Option.bind_some, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      unfold historySpec
      by_cases hp : PresentWindow x d t
      · have hw := hs.mpr ⟨hn, hp⟩
        simp only [hw, hp, ↓reduceIte]
        by_cases hdt : d ≤ t
        · simp [hdt, show d + 1 ≤ t + 1 by omega]
        · simp [hdt, show ¬d + 1 ≤ t + 1 by omega]
      · have hw : ¬PresentWindow x (d + 1) (t + 1) := by
          intro h
          exact hp (hs.mp h).2
        simp [hp, hw]
    · have hw : ¬PresentWindow x (d + 1) (t + 1) := by
        intro h
        exact hn (hs.mp h).1
      simp [historySpec, hw, delaySample, hn]

/-- All finite histories, all depths and times, including startup and absent inputs. -/
theorem cascade_eq_historySpec {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → Option α) (t : ℕ) :
    cascade zero d x t = historySpec zero d x t := by
  induction d generalizing t with
  | zero => simp [cascade]
  | succ d ih =>
    rw [cascade, historySpec_succ zero hzero]
    have hf : cascade zero d x = historySpec zero d x := funext ih
    rw [hf]

/-- Presence is characterized by input history, not by assuming an output exists. -/
theorem cascade_isSome_iff {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → Option α) (t : ℕ) :
    (cascade zero d x t).isSome = true ↔ PresentWindow x d t := by
  rw [cascade_eq_historySpec zero hzero]
  exact historySpec_isSome zero d x t

/-- Every missing source sample in the relevant window suppresses the output. -/
theorem cascade_none_iff {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → Option α) (t : ℕ) :
    cascade zero d x t = none ↔ ∃ s, t - d ≤ s ∧ s ≤ t ∧ x s = none := by
  classical
  have hsome := cascade_isSome_iff zero hzero d x t
  have hn : cascade zero d x t = none ↔ ¬PresentWindow x d t := by
    simpa using not_congr hsome
  rw [hn]
  simp only [PresentWindow, not_forall, Bool.not_eq_true]
  simp [and_left_comm]

/-- Exact event delivery after d clocks, with its explicit service window. -/
theorem cascade_delivery {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → Option α) (k : ℕ) (hservice : PresentWindow x d (k + d)) :
    cascade zero d x (k + d) = x k := by
  rw [cascade_eq_historySpec zero hzero]
  simp [historySpec, hservice]

/-- Startup zeroing uses the first sample's metadata, with the same presence guard. -/
theorem cascade_startup {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → Option α) (t : ℕ) (ht : t < d) :
    cascade zero d x t =
      if PresentWindow x d t then (x 0).map zero else none := by
  classical
  rw [cascade_eq_historySpec zero hzero]
  simp [historySpec, show ¬d ≤ t by omega]

/-- All-present operation is productive for every depth, without fixed-type assumptions. -/
theorem cascade_total {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → α) (t : ℕ) :
    cascade zero d (fun k => some (x k)) t =
      some (if d ≤ t then x (t - d) else zero (x 0)) := by
  rw [cascade_eq_historySpec zero hzero]
  have hw : PresentWindow (fun k => some (x k)) d t := by
    intro s hlo hhi
    rfl
  simp only [historySpec, hw, ↓reduceIte]
  split_ifs <;> rfl

/-- Arbitrary input events are delivered; equal payloads are not used as identities. -/
theorem cascade_total_delivery {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → α) (k : ℕ) :
    cascade zero d (fun s => some (x s)) (k + d) = some (x k) := by
  simp [cascade_total zero hzero]

/-- The output only depends on the finite input prefix through the observed clock. -/
theorem cascade_prefix_congr {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d t : ℕ)
    (x y : ℕ → Option α) (hxy : ∀ s, s ≤ t → x s = y s) :
    cascade zero d x t = cascade zero d y t := by
  classical
  have hw : PresentWindow x d t ↔ PresentWindow y d t := by
    constructor <;> intro h s hlo hhi
    · rw [← hxy s hhi]
      exact h s hlo hhi
    · rw [hxy s hhi]
      exact h s hlo hhi
  rw [cascade_eq_historySpec zero hzero, cascade_eq_historySpec zero hzero]
  simp only [historySpec, hw]
  rw [hxy (t - d) (by omega), hxy 0 (by omega)]

/-- Ghost tags are reset at startup; mature events retain their original tag. -/
def taggedZero {α : Type u} (zero : α → α) (v : ℕ × α) : ℕ × α :=
  (0, zero v.2)

theorem taggedZero_idempotent {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (v : ℕ × α) :
    taggedZero zero (taggedZero zero v) = taggedZero zero v := by
  simp [taggedZero, hzero]

/-- A mature output identifies its contributing source clock, even for equal payloads. -/
theorem cascade_tagged_origin {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → α) (t : ℕ) (ht : d ≤ t) :
    cascade (taggedZero zero) d (fun k => some (k, x k)) t =
      some (t - d, x (t - d)) := by
  rw [cascade_total (taggedZero zero) (taggedZero_idempotent zero hzero)]
  simp [ht]

/-- Per-lane temporal delivery is unique and complete. Cross-lane copies are intentional. -/
theorem cascade_tagged_delivery_iff {α : Type u} (zero : α → α)
    (hzero : ∀ a, zero (zero a) = zero a) (d : ℕ)
    (x : ℕ → α) (t k : ℕ) (v : α) (ht : d ≤ t) :
    cascade (taggedZero zero) d (fun s => some (s, x s)) t = some (k, v) ↔
      t = k + d ∧ v = x k := by
  rw [cascade_tagged_origin zero hzero d x t ht]
  simp only [Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, hv⟩
    constructor
    · omega
    · simpa [hk] using hv.symm
  · rintro ⟨htk, hv⟩
    have hk : t - d = k := by omega
    exact ⟨hk, by simpa [hk] using hv.symm⟩

/-- The unique delivery-clock map strictly preserves source event order. -/
theorem delivery_clock_strictMono (d i j : ℕ) (hij : i < j) : i + d < j + d := by
  omega

/-- No two distinct input clocks share a mature delivery clock. -/
theorem delivery_clock_injective (d : ℕ) : Function.Injective (fun k : ℕ => k + d) := by
  intro i j hij
  change i + d = j + d at hij
  omega

end Casper.Blocks.DelayTree
