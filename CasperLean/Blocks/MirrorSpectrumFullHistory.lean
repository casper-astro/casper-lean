import CasperLean.Blocks.ComplexConjFullContract

/-! Clock primitives for the source-shaped mirror_spectrum interpreter.
All buses are present at every clock. The Counter model is explicitly
reset-dominant and observes its pre-transition state. These are represented
primitive choices; the initializer does not establish vendor reset priority.
-/
namespace CasperLean.MirrorSpectrumFull

open Casper.BusNegateFull (tap tap_history registers registers_history)

/-- Two unconditional zero-initialized delays compose in wall-clock time. -/
theorem delay_composition {α : Type} (a b : Nat) (z : α) (x : Nat → α) (t : Nat) :
    tap b z (fun s => tap a z x s) t = tap (a + b) z x t := by
  simp only [tap_history]
  by_cases h : a + b ≤ t
  · have hb : b ≤ t := by omega
    have ha : a ≤ t - b := by omega
    have hs : t - b - a = t - (a + b) := by omega
    simp [h, hb, ha, hs]
  · by_cases hb : b ≤ t
    · have ha : ¬ a ≤ t - b := by omega
      simp [h, hb, ha]
    · simp [h, hb]

theorem delay_prefix {α : Type} (d : Nat) (z : α) (x y : Nat → α)
    (T t : Nat) (ht : t ≤ T) (h : ∀ s ≤ T, x s = y s) :
    tap d z x t = tap d z y t := by
  simp only [tap_history]
  split
  · exact h _ (by omega)
  · rfl

structure Control where
  reset : Bool
  enabled : Bool
  deriving DecidableEq, Repr

/-- The operational finite-width counter, not a count supplied as a premise. -/
def counter (width : Nat) (controls : Nat → Control) : Nat → Nat
  | 0 => 0
  | t + 1 => if (controls t).reset then 0
      else if (controls t).enabled then (counter width controls t + 1) % 2 ^ width
      else counter width controls t

/-- A reversed finite prefix of input controls. No circuit state is consulted. -/
def controlHistory (controls : Nat → Control) : Nat → List Control
  | 0 => []
  | t + 1 => controls t :: controlHistory controls t

/-- Mathematical count of enabled events strictly after the last reset.
The first reset in the reversed list ends the count; the reset clock never
contributes an increment even when its enable is true. -/
def sinceReset : List Control → Nat
  | [] => 0
  | c :: cs => if c.reset then 0 else if c.enabled then sinceReset cs + 1 else sinceReset cs

def counterSpec (width : Nat) (controls : Nat → Control) (t : Nat) : Nat :=
  sinceReset (controlHistory controls t) % 2 ^ width

theorem history_is_reverse_prefix (controls : Nat → Control) (t : Nat) :
    controlHistory controls t = (List.range t).reverse.map controls := by
  induction t with
  | zero => rfl
  | succ t ih => simp [controlHistory, List.range_succ, List.reverse_append, ih]

/-- Complete counter refinement for arbitrary reset/enable histories and
unbounded operation, with no output-side assumption. -/
theorem counter_correct (width : Nat) (controls : Nat → Control) (t : Nat) :
    counter width controls t = counterSpec width controls t := by
  induction t with
  | zero => simp [counter, counterSpec, controlHistory, sinceReset]
  | succ t ih =>
    simp only [counter, counterSpec, controlHistory, sinceReset]
    cases hr : (controls t).reset <;> cases he : (controls t).enabled <;>
      simp [ih, counterSpec, Nat.add_mod]

theorem counter_range (width : Nat) (controls : Nat → Control) (t : Nat) :
    counter width controls t < 2 ^ width := by
  rw [counter_correct]
  exact Nat.mod_lt _ (by positivity)

theorem counter_reset_priority (width : Nat) (controls : Nat → Control) (t : Nat)
    (hr : (controls t).reset = true) : counter width controls (t + 1) = 0 := by
  simp [counter, hr]

theorem counter_stall (width : Nat) (controls : Nat → Control) (t : Nat)
    (hr : (controls t).reset = false) (he : (controls t).enabled = false) :
    counter width controls (t + 1) = counter width controls t := by
  simp [counter, hr, he]

theorem counter_increment (width : Nat) (controls : Nat → Control) (t : Nat)
    (hr : (controls t).reset = false) (he : (controls t).enabled = true) :
    counter width controls (t + 1) = (counter width controls t + 1) % 2 ^ width := by
  simp [counter, hr, he]

theorem counter_free_running (width t : Nat) :
    counter width (fun _ => ⟨false, true⟩) t = t % 2 ^ width := by
  induction t with
  | zero => simp [counter]
  | succ t ih => simp [counter, ih, Nat.add_mod]

theorem counter_prefix (width : Nat) (x y : Nat → Control) (T t : Nat)
    (ht : t ≤ T) (h : ∀ s < T, x s = y s) :
    counter width x t = counter width y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := h t (by omega)
    simp only [counter, he, ih (by omega)]

/-- The strict threshold has a substantive one-bit boundary: no conjugate bin. -/
theorem one_bit_never_selects (controls : Nat → Control) (t : Nat) :
    ¬ 2 ^ (1 - 1) < counter 1 controls t := by
  have h := counter_range 1 controls t
  norm_num at h ⊢
  omega

theorem strict_threshold_boundary :
    decide (2 ^ (3 - 1) < (4 : Nat)) = false ∧
    decide (2 ^ (3 - 1) < (5 : Nat)) = true := by decide

theorem simultaneous_reset_enable_witness :
    counter 3 (fun t => if t = 2 then ⟨true, false⟩ else ⟨false, true⟩) 3 = 0 ∧
    counter 3 (fun _ => ⟨false, true⟩) 3 = 3 := by decide

/-- Source bus_replicate is a layered graph of unit registers. The parent of
each noninitial node is the source's modulo-indexed predecessor. Stage widths
are parameters, so this proof covers every rounding choice for the source's
intermediate fanout counts; it does not assume a leaf's behavior. -/
def fanoutNode (widths : Nat → Nat) (x : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, t => x t
  | stage + 1, node, t =>
      tap 1 false (fun s => fanoutNode widths x stage (node % widths stage) s) t

theorem fanoutNode_correct (widths : Nat → Nat) (x : Nat → Bool)
    (stage node t : Nat) :
    fanoutNode widths x stage node t = tap stage false x t := by
  induction stage generalizing node t with
  | zero => simp [fanoutNode, Casper.BusNegateFull.tap]
  | succ stage ih =>
    simp only [fanoutNode]
    have he : (fun s => fanoutNode widths x stage (node % widths stage) s) =
        (fun s => tap stage false x s) := funext (fun s => ih _ s)
    rw [he, delay_composition]

def replicateSelect (count latency : Nat) (widths : Nat → Nat)
    (x : Nat → Bool) (t : Nat) : List Bool :=
  (List.range count).map (fun node => fanoutNode widths x latency node t)

theorem replicateSelect_correct (count latency : Nat) (widths : Nat → Nat)
    (x : Nat → Bool) (t : Nat) :
    replicateSelect count latency widths x t = List.replicate count (tap latency false x t) := by
  simp [replicateSelect, fanoutNode_correct]

theorem replicateSelect_shape (count latency : Nat) (widths : Nat → Nat)
    (x : Nat → Bool) (t : Nat) : (replicateSelect count latency widths x t).length = count := by
  simp [replicateSelect]

end CasperLean.MirrorSpectrumFull
