import Std

/-!
Clocked, zero-initialized register semantics used only by the spect_power family.
The implementation is a stage/time recurrence; the public specification indexes
the original input directly. There is no physical valid or enable pin.
-/
namespace Casper.SpectPower

def pipeline {α : Type} (initial : α) (input : Nat → α) : Nat → Nat → α
  | 0, t => input t
  | _ + 1, 0 => initial
  | d + 1, t + 1 => pipeline initial input d t

def delayed {α : Type} (initial : α) (input : Nat → α) (d t : Nat) : α :=
  if t < d then initial else input (t - d)

theorem pipeline_contract {α : Type} (initial : α) (input : Nat → α) (d t : Nat) :
    pipeline initial input d t = delayed initial input d t := by
  induction d generalizing t with
  | zero => simp [pipeline, delayed]
  | succ d ih =>
    cases t with
    | zero => simp [pipeline, delayed]
    | succ t => simpa [pipeline, delayed] using ih t

theorem pipeline_startup {α : Type} (initial : α) (input : Nat → α) (d t : Nat)
    (h : t < d) : pipeline initial input d t = initial := by
  rw [pipeline_contract]
  simp [delayed, h]

theorem pipeline_delivery {α : Type} (initial : α) (input : Nat → α) (d t : Nat) :
    pipeline initial input d (t + d) = input t := by
  rw [pipeline_contract]
  simp [delayed, show ¬ t + d < d by omega]

theorem pipeline_composition {α : Type} (initial : α) (input : Nat → α) (a b t : Nat) :
    pipeline initial (pipeline initial input b) a t =
      pipeline initial input (a + b) t := by
  induction a generalizing t with
  | zero => simp [pipeline]
  | succ a ih =>
    cases t with
    | zero => simp [pipeline, Nat.succ_add]
    | succ t => simpa [pipeline, Nat.succ_add] using ih t

theorem pipeline_map {α β : Type} (initial : α) (f : α → β)
    (input : Nat → α) (d t : Nat) :
    pipeline (f initial) (fun s => f (input s)) d t =
      f (pipeline initial input d t) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

theorem pipeline_pair {α β : Type} (za : α) (zb : β) (a : Nat → α) (b : Nat → β)
    (d t : Nat) :
    pipeline (za, zb) (fun s => (a s, b s)) d t =
      (pipeline za a d t, pipeline zb b d t) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

def binaryPipeline {α : Type} (f : Int → Int → α) (lhs rhs : Nat → Int)
    (multDelay addDelay t : Nat) : α :=
  pipeline (f 0 0)
    (fun s => f (pipeline 0 lhs multDelay s) (pipeline 0 rhs multDelay s)) addDelay t

theorem binaryPipeline_contract {α : Type} (f : Int → Int → α)
    (lhs rhs : Nat → Int) (m a t : Nat) :
    binaryPipeline f lhs rhs m a t =
      if t < a + m then f 0 0 else f (lhs (t - (a + m))) (rhs (t - (a + m))) := by
  let pairInput := fun s => (lhs s, rhs s)
  let pairFn := fun p : Int × Int => f p.1 p.2
  have h (s : Nat) :
      f (pipeline 0 lhs m s) (pipeline 0 rhs m s) =
        pairFn (pipeline (0, 0) pairInput m s) := by
    rw [pipeline_pair]
  unfold binaryPipeline
  have hfun : (fun s => f (pipeline 0 lhs m s) (pipeline 0 rhs m s)) =
      (fun s => pairFn (pipeline (0, 0) pairInput m s)) := funext h
  rw [hfun]
  change pipeline (pairFn (0, 0))
    (fun s => pairFn (pipeline (0, 0) pairInput m s)) a t = _
  rw [pipeline_map, pipeline_composition, pipeline_contract]
  unfold delayed
  split <;> rfl

theorem binaryPipeline_delivery {α : Type} (f : Int → Int → α)
    (lhs rhs : Nat → Int) (m a t : Nat) :
    binaryPipeline f lhs rhs m a (t + (a + m)) = f (lhs t) (rhs t) := by
  rw [binaryPipeline_contract]
  simp [show ¬ t + (a + m) < a + m by omega]

theorem dsp_cascade_alignment {α : Type} (z : α) (input : Nat → α) (t : Nat) :
    pipeline z (pipeline z (pipeline z input 1) 1) 1 t = pipeline z input 3 t ∧
    pipeline z (pipeline z input 2) 1 t = pipeline z input 3 t ∧
    pipeline z (pipeline z input 3) 1 t = pipeline z input 4 t := by
  simp [pipeline_composition]

theorem pipeline_prefix {α : Type} (initial : α) (a b : Nat → α) (d t : Nat)
    (h : ∀ s, s ≤ t → a s = b s) :
    pipeline initial a d t = pipeline initial b d t := by
  rw [pipeline_contract, pipeline_contract]
  unfold delayed
  split
  · rfl
  · exact h _ (Nat.sub_le _ _)

theorem pipeline_state_initial {α : Type} (initial : α) (input : Nat → α) (d : Nat) :
    pipeline initial input (d + 1) 0 = initial := rfl

theorem pipeline_state_step {α : Type} (initial : α) (input : Nat → α) (d t : Nat) :
    pipeline initial input (d + 1) (t + 1) = pipeline initial input d t := rfl

/-- Ghost provenance. This is not an output-valid wire. -/
def eventOrigin (d t : Nat) : Option Nat :=
  pipeline none (fun s => some s) d t

theorem eventOrigin_iff (d t s : Nat) : eventOrigin d t = some s ↔ t = s + d := by
  rw [eventOrigin, pipeline_contract]
  unfold delayed
  by_cases h : t < d
  · simp [h]
    omega
  · simp [h]
    omega

theorem eventOrigin_startup (d t : Nat) : eventOrigin d t = none ↔ t < d := by
  rw [eventOrigin, pipeline_contract]
  simp [delayed]

theorem eventOrigin_delivery (d s : Nat) : eventOrigin d (s + d) = some s := by
  exact pipeline_delivery none (fun s => some s) d s

theorem eventOrigin_no_duplication (d t u s : Nat)
    (ht : eventOrigin d t = some s) (hu : eventOrigin d u = some s) : t = u := by
  rw [eventOrigin_iff] at ht hu
  omega

theorem eventOrigin_order (d t u s r : Nat)
    (ht : eventOrigin d t = some s) (hu : eventOrigin d u = some r) :
    t < u ↔ s < r := by
  rw [eventOrigin_iff] at ht hu
  omega

theorem eventOrigin_productive (d s : Nat) :
    ∃ t, eventOrigin d t = some s ∧ ∀ u, eventOrigin d u = some s → u = t := by
  refine ⟨s + d, eventOrigin_delivery d s, ?_⟩
  intro u hu
  exact eventOrigin_no_duplication d u (s + d) s hu (eventOrigin_delivery d s)

theorem equal_payload_distinct_events (d : Nat) :
    pipeline (0 : Int) (fun _ => 7) d d = 7 ∧
    pipeline (0 : Int) (fun _ => 7) d (1 + d) = 7 ∧
    eventOrigin d d = some 0 ∧ eventOrigin d (1 + d) = some 1 := by
  simpa using And.intro (pipeline_delivery (0 : Int) (fun _ => 7) d 0)
    (And.intro (pipeline_delivery (0 : Int) (fun _ => 7) d 1)
      (And.intro (eventOrigin_delivery d 0) (eventOrigin_delivery d 1)))

end Casper.SpectPower
