/-
  Family-local clocked register semantics for fir_dbl_tap.

  `pipeline` is the executable composition of one-clock registers. `delayed`
  and `origin` are independent closed-form contracts over input clock indices.
  A seed is an explicit model initialization value. In particular, an optional
  `none` seed denotes logical fill/absence, not a physical voltage or HDL X.
-/
import Std

namespace Casper.FirDblTap

abbrev Stream (α : Type u) := Nat → α

/-- One register: the input at clock `t` becomes visible at clock `t + 1`. -/
def register (seed : α) (x : Stream α) : Stream α
  | 0 => seed
  | t + 1 => x t

/-- Executable cascade of `d` registers, each initially containing `seed`. -/
def pipeline (seed : α) : Nat → Stream α → Stream α
  | 0, x => x
  | d + 1, x => register seed (pipeline seed d x)

/-- Public contract indexed directly by the contributing input clock. -/
def delayed (seed : α) (d : Nat) (x : Stream α) (t : Nat) : α :=
  if t < d then seed else x (t - d)

/-- Every register cascade implements the independent input-index contract. -/
theorem pipeline_eq_delayed (seed : α) (d : Nat) (x : Stream α) (t : Nat) :
    pipeline seed d x t = delayed seed d x t := by
  induction d generalizing t with
  | zero => simp [pipeline, delayed]
  | succ d ih =>
    cases t with
    | zero => simp [pipeline, register, delayed]
    | succ t => simpa [pipeline, register, delayed] using ih t

theorem pipeline_zero (seed : α) (x : Stream α) : pipeline seed 0 x = x := rfl

theorem pipeline_step (seed : α) (d : Nat) (x : Stream α) (t : Nat) :
    pipeline seed (d + 1) x (t + 1) = pipeline seed d x t := rfl

theorem pipeline_startup (seed : α) (d : Nat) (x : Stream α) (t : Nat)
    (h : t < d) : pipeline seed d x t = seed := by
  rw [pipeline_eq_delayed]
  simp [delayed, h]

theorem pipeline_delivery (seed : α) (d : Nat) (x : Stream α) (n : Nat) :
    pipeline seed d x (n + d) = x n := by
  rw [pipeline_eq_delayed]
  have h : ¬ n + d < d := by omega
  simp [delayed, h]

/-- A pointwise transformation commutes with registers when it also maps fill. -/
theorem pipeline_map (seed : α) (d : Nat) (x : Stream α) (f : α → β) (t : Nat) :
    pipeline (f seed) d (fun n => f (x n)) t = f (pipeline seed d x t) := by
  rw [pipeline_eq_delayed, pipeline_eq_delayed]
  by_cases h : t < d <;> simp [delayed, h]

/-- Cascading two groups of identically initialized registers adds latency. -/
theorem pipeline_compose (seed : α) (a m : Nat) (x : Stream α) (t : Nat) :
    pipeline seed m (pipeline seed a x) t = pipeline seed (a + m) x t := by
  rw [pipeline_eq_delayed seed m (pipeline seed a x) t,
    pipeline_eq_delayed seed (a + m) x t]
  unfold delayed
  by_cases hm : t < m
  · have ht : t < a + m := by omega
    simp [hm, ht]
  · simp only [ite_eq_right hm]
    rw [pipeline_eq_delayed]
    unfold delayed
    by_cases ha : t - m < a
    · have ht : t < a + m := by omega
      simp [ha, ht]
    · have ht : ¬ t < a + m := by omega
      have heq : t - m - a = t - (a + m) := by omega
      simp [ha, ht, heq]

/-- Exact operational contents of the `d` individual registers at a clock. -/
def stageState (seed : α) (d : Nat) (x : Stream α) (t : Nat) : Fin d → α :=
  fun i => pipeline seed (i.val + 1) x t

/-- All registers update simultaneously from the preceding register. -/
def nextStageState {d : Nat} (input : α) (state : Fin d → α) : Fin d → α :=
  fun i => if h : i.val = 0 then input else state ⟨i.val - 1, by omega⟩

theorem stageState_initial (seed : α) (d : Nat) (x : Stream α) :
    stageState seed d x 0 = fun _ => seed := by
  funext i
  exact pipeline_startup seed (i.val + 1) x 0 (by omega)

theorem stageState_step (seed : α) (d : Nat) (x : Stream α) (t : Nat) :
    stageState seed d x (t + 1) = nextStageState (x t) (stageState seed d x t) := by
  funext i
  unfold nextStageState
  by_cases h : i.val = 0
  · simp [h, stageState, pipeline, register]
  · simp only [dite_eq_right h]
    change pipeline seed i.val x t = pipeline seed (i.val - 1 + 1) x t
    have heq : i.val - 1 + 1 = i.val := by omega
    rw [heq]

theorem pipeline_lastStage (seed : α) (d : Nat) (x : Stream α) (t : Nat)
    (h : 0 < d) :
    pipeline seed d x t = stageState seed d x t ⟨d - 1, by omega⟩ := by
  have heq : d - 1 + 1 = d := by omega
  simp [stageState, heq]

/-- A finite input prefix is expressed without choosing any continuation. -/
def PrefixAgree (n : Nat) (x y : Stream α) : Prop := ∀ t, t < n → x t = y t

/-- The first `n + d` output clocks depend only on the first `n` input clocks. -/
theorem pipeline_prefix (seed : α) (d n : Nat) (x y : Stream α)
    (h : PrefixAgree n x y) :
    PrefixAgree (n + d) (pipeline seed d x) (pipeline seed d y) := by
  intro t ht
  rw [pipeline_eq_delayed, pipeline_eq_delayed]
  by_cases hd : t < d
  · simp [delayed, hd]
  · simp only [delayed, ite_eq_right hd]
    apply h
    omega

/-- Clock causality also holds when arbitrary later inputs are replaced. -/
theorem pipeline_causal (seed : α) (d t : Nat) (x y : Stream α)
    (h : ∀ n, n ≤ t → x n = y n) : pipeline seed d x t = pipeline seed d y t := by
  rw [pipeline_eq_delayed, pipeline_eq_delayed]
  by_cases hd : t < d
  · simp [delayed, hd]
  · simp only [delayed, ite_eq_right hd]
    exact h (t - d) (by omega)

/-- Ghost event identity. Fill has no input-clock origin. -/
def origin (d t : Nat) : Option Nat := if t < d then none else some (t - d)

theorem origin_none_iff (d t : Nat) : origin d t = none ↔ t < d := by
  by_cases h : t < d <;> simp [origin, h]

theorem origin_some_iff (d t n : Nat) : origin d t = some n ↔ t = n + d := by
  by_cases h : t < d
  · constructor
    · intro impossible
      simp [origin, h] at impossible
    · intro impossible
      omega
  · simp only [origin, ite_eq_right h, Option.some.injEq]
    omega

/-- Every input-clock identity is delivered at a finite, exact output clock. -/
theorem origin_delivery (d n : Nat) : origin d (n + d) = some n := by
  apply (origin_some_iff d (n + d) n).2
  rfl

/-- One input event cannot occur at two output clocks. -/
theorem origin_injective (d t₁ t₂ n : Nat)
    (h₁ : origin d t₁ = some n) (h₂ : origin d t₂ = some n) : t₁ = t₂ := by
  have e₁ := (origin_some_iff d t₁ n).1 h₁
  have e₂ := (origin_some_iff d t₂ n).1 h₂
  omega

/-- Relative order is determined by event identities, independently of payload. -/
theorem origin_order (d t₁ t₂ n₁ n₂ : Nat)
    (h₁ : origin d t₁ = some n₁) (h₂ : origin d t₂ = some n₂) :
    (t₁ < t₂ ↔ n₁ < n₂) := by
  have e₁ := (origin_some_iff d t₁ n₁).1 h₁
  have e₂ := (origin_some_iff d t₂ n₂).1 h₂
  omega

theorem pipeline_from_origin (seed : α) (d t n : Nat) (x : Stream α)
    (h : origin d t = some n) : pipeline seed d x t = x n := by
  have heq := (origin_some_iff d t n).1 h
  rw [heq, pipeline_delivery]

/-- Useful operation for every latency; no output-side service premise is needed. -/
theorem optional_productive (d n : Nat) (value : α) :
    pipeline none d (fun _ => some value) (n + d) = some value ∧
      origin d (n + d) = some n := by
  exact ⟨pipeline_delivery none d (fun _ => some value) n, origin_delivery d n⟩

theorem pipeline_map_none (d : Nat) (x : Stream (Option α)) (f : α → β) (t : Nat) :
    pipeline none d (fun n => (x n).map f) t = (pipeline none d x t).map f := by
  simpa using pipeline_map (none : Option α) d x (Option.map f) t

theorem optional_gap_preserved (d n : Nat) (x : Stream (Option α)) (h : x n = none) :
    pipeline none d x (n + d) = none := by
  rw [pipeline_delivery, h]

/-- Equal data cannot conceal distinct contributing clock identities. -/
theorem equal_payload_distinct_origins (seed value : α) (d n₁ n₂ : Nat)
    (hne : n₁ ≠ n₂) :
    pipeline seed d (fun _ => value) (n₁ + d) =
      pipeline seed d (fun _ => value) (n₂ + d) ∧
      origin d (n₁ + d) ≠ origin d (n₂ + d) := by
  constructor
  · rw [pipeline_delivery, pipeline_delivery]
  · rw [origin_delivery, origin_delivery]
    simpa using hne

/-- A distinguishing boundary witness rejects an accidental one-clock bypass. -/
theorem zero_one_distinguished :
    pipeline false 0 (fun _ => true) 0 = true ∧
      pipeline false 1 (fun _ => true) 0 = false := by
  decide

end Casper.FirDblTap
