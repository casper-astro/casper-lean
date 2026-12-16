import CasperLean.Blocks.DecFirArithmetic
import CasperLean.Blocks.FirDblTapPipeline

namespace Casper.DecFir

structure Origin where
  lane : Nat
  side : Side
  clock : Nat
  deriving DecidableEq, Repr

structure Token where
  value : Word
  origins : List Origin
  deriving DecidableEq, Repr

abbrev Sample := Option Token
abbrev Signal := Nat → Sample
abbrev Inputs := Nat → Side → Nat → Option Word

def inputSignal (x : Inputs) (lane : Nat) (side : Side) : Signal :=
  fun t => (x lane side t).map fun w => ⟨w, [⟨lane, side, t⟩]⟩

def mapSample (f : Word → Word) (x : Sample) : Sample :=
  x.map fun token => { token with value := f token.value }

def combineSamples (f : Word → Word → Word) (x y : Sample) : Sample := do
  let a ← x
  let b ← y
  pure ⟨f a.value b.value, a.origins ++ b.origins⟩

def pipe (d : Nat) (x : Signal) : Signal := Casper.FirDblTap.pipeline none d x

def history (d : Nat) (x : Signal) : Signal :=
  fun t => if t < d then none else x (t - d)

theorem pipe_history (d : Nat) (x : Signal) (t : Nat) :
    pipe d x t = history d x t := Casper.FirDblTap.pipeline_eq_delayed none d x t

theorem pipe_delivery (d n : Nat) (x : Signal) : pipe d x (n + d) = x n :=
  Casper.FirDblTap.pipeline_delivery none d x n

theorem pipe_compose (a b : Nat) (x : Signal) :
    pipe b (pipe a x) = pipe (a + b) x := by
  funext t
  exact Casper.FirDblTap.pipeline_compose none a b x t

theorem pipe_none (d : Nat) : pipe d (fun _ => none) = (fun _ => none) := by
  funext t
  rw [pipe_history]
  simp [history]

theorem pipe_map (d : Nat) (x : Signal) (f : Word → Word) :
    (fun t => mapSample f (pipe d x t)) = pipe d (fun t => mapSample f (x t)) := by
  funext t
  rw [pipe_history, pipe_history]
  by_cases h : t < d <;> simp [history, h, mapSample]

theorem pipe_combine (d : Nat) (x y : Signal) (f : Word → Word → Word) :
    (fun t => combineSamples f (pipe d x t) (pipe d y t)) =
      pipe d (fun t => combineSamples f (x t) (y t)) := by
  funext t
  rw [pipe_history, pipe_history, pipe_history]
  by_cases h : t < d <;> simp [history, h, combineSamples]

/-- One source adder-tree level; the odd tail is delayed just like paired leaves. -/
def pairValues (f : Word → Word → Word) : List Sample → List Sample
  | [] => []
  | [x] => [x]
  | x :: y :: rest => combineSamples f x y :: pairValues f rest

def pairSignals (f : Word → Word → Word) : List Signal → List Signal
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (fun t => combineSamples f (x t) (y t)) :: pairSignals f rest

def treeExec (f : Word → Word → Word) (latency : Nat) : Nat → List Signal → Signal
  | 0, xs => xs.headD (fun _ => none)
  | fuel + 1, xs => treeExec f latency fuel ((pairSignals f xs).map (pipe latency))

/-- Pure arithmetic reduction at one input frame, independent of pipeline execution. -/
def treeValue (f : Word → Word → Word) : Nat → List Sample → Sample
  | 0, xs => xs.headD none
  | fuel + 1, xs => treeValue f fuel (pairValues f xs)

theorem listPairInduction {α : Type} {P : List α → Prop}
    (empty : P []) (singleton : ∀ x, P [x])
    (cons_cons : ∀ x y rest, P rest → P (x :: y :: rest)) : ∀ xs, P xs := by
  suffices h : ∀ xs, P xs ∧ ∀ x, P (x :: xs) from fun xs => (h xs).1
  intro xs
  induction xs with
  | nil => exact ⟨empty, singleton⟩
  | cons y rest ih => exact ⟨ih.2 y, fun x => cons_cons x y rest ih.1⟩

theorem pair_samples (f : Word → Word → Word) (xs : List Signal) (t : Nat) :
    (pairSignals f xs).map (fun s => s t) = pairValues f (xs.map (fun s => s t)) := by
  induction xs using listPairInduction with
  | empty => rfl
  | singleton x => rfl
  | cons_cons x y rest ih => simp [pairSignals, pairValues, ih]

theorem pair_absent (f : Word → Word → Word) (xs : List Sample)
    (h : ∀ x ∈ xs, x = none) : ∀ x ∈ pairValues f xs, x = none := by
  induction xs using listPairInduction with
  | empty => simp [pairValues]
  | singleton x => simpa [pairValues] using h
  | cons_cons x y rest ih =>
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hr : ∀ z ∈ rest, z = none := fun z hz => h z (by simp [hz])
    simpa [pairValues, hx, hy, combineSamples] using ih hr

theorem tree_absent (f : Word → Word → Word) (fuel : Nat) (xs : List Sample)
    (h : ∀ x ∈ xs, x = none) : treeValue f fuel xs = none := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x rest => exact h x (by simp)
  | succ fuel ih => exact ih _ (pair_absent f xs h)

/-- Every generated stage is operationally clocked; its public numerical
contract reduces the original frame once and indexes that frame directly. -/
theorem tree_timing_contract (f : Word → Word → Word) (latency fuel : Nat)
    (xs : List Signal) (t : Nat) :
    treeExec f latency fuel xs t =
      if t < fuel * latency then none
      else treeValue f fuel (xs.map (fun s => s (t - fuel * latency))) := by
  induction fuel generalizing xs t with
  | zero => cases xs <;> simp [treeExec, treeValue]
  | succ fuel ih =>
    rw [treeExec, ih]
    by_cases h₁ : t < fuel * latency
    · have h₂ : t < (fuel + 1) * latency := by
        rw [Nat.add_mul]; omega
      simp [h₁, h₂]
    · simp only [ite_eq_right h₁]
      by_cases h₂ : t - fuel * latency < latency
      · have h₃ : t < (fuel + 1) * latency := by
          rw [Nat.add_mul]; omega
        simp only [h₃, ite_true]
        apply tree_absent
        intro value hv
        obtain ⟨stream, hs, rfl⟩ := List.mem_map.mp hv
        obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hs
        rw [pipe_history]
        simp [history, h₂]
      · have h₃ : ¬t < (fuel + 1) * latency := by
          rw [Nat.add_mul]; omega
        have heq : t - fuel * latency - latency = t - (fuel + 1) * latency := by
          rw [Nat.add_mul]; omega
        simp only [h₃, ite_false, treeValue, List.map_map, Function.comp_def]
        have hm : ((pairSignals f xs).map (fun s => pipe latency s (t - fuel * latency))) =
            (pairSignals f xs).map (fun s => s (t - (fuel + 1) * latency)) := by
          apply List.map_congr_left
          intro s hs
          rw [pipe_history]
          simp [history, h₂, heq]
        rw [hm, pair_samples]

theorem tree_pipeline_contract (f : Word → Word → Word) (latency fuel : Nat)
    (xs : List Signal) :
    treeExec f latency fuel xs =
      pipe (fuel * latency) (fun t => treeValue f fuel (xs.map (fun s => s t))) := by
  funext t
  rw [tree_timing_contract, pipe_history]
  rfl

theorem pair_pipeline (f : Word → Word → Word) (d : Nat) (xs : List Signal) :
    pairSignals f (xs.map (pipe d)) = (pairSignals f xs).map (pipe d) := by
  induction xs using listPairInduction with
  | empty => rfl
  | singleton x => rfl
  | cons_cons x y rest ih => simp [pairSignals, ih, pipe_combine]

theorem tree_value_pipeline (f : Word → Word → Word) (fuel d : Nat)
    (xs : List Signal) :
    (fun t => treeValue f fuel ((xs.map (pipe d)).map (fun s => s t))) =
      pipe d (fun t => treeValue f fuel (xs.map (fun s => s t))) := by
  funext t
  rw [pipe_history]
  by_cases hd : t < d
  · simp only [history, hd, ite_true]
    apply tree_absent
    intro value hv
    obtain ⟨stream, hs, rfl⟩ := List.mem_map.mp hv
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hs
    rw [pipe_history]
    simp [history, hd]
  · simp only [history, hd, ite_false, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro stream hs
    rw [pipe_history]
    simp [history, hd]

theorem tree_uniform_pipeline (f : Word → Word → Word) (fuel latency d : Nat)
    (xs : List Signal) :
    treeExec f latency fuel (xs.map (pipe d)) =
      pipe (d + fuel * latency)
        (fun t => treeValue f fuel (xs.map (fun s => s t))) := by
  rw [tree_pipeline_contract, tree_value_pipeline, pipe_compose]

end Casper.DecFir
