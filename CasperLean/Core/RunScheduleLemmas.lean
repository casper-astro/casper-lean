import CasperLean.Core.AcyclicRunLemmas

namespace Casper.HW.Netlist

variable {ι : Type} [DecidableEq ι]

private theorem forIn_fixed {α β : Type} (xs : List α) (s : β)
    (f : α → β → Id (ForInStep β))
    (hf : ∀ x ∈ xs, f x s = .yield s) :
    forIn xs s f = (pure s : Id β) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, hf x (by simp)]
    exact ih (fun y hy => hf y (by simp [hy]))

theorem runResidual_complete (nl : Netlist ι) (ins : Array (Array (Option TV)))
    (T : ℕ) (st : RunState) (_hs : st.size = nl.blocks.length)
    (hc : ∀ i < nl.blocks.length, (st[i]!).isSome = true) :
    runResidual nl ins T st = .done st := by
  have hr : (List.range nl.blocks.length).toArray.map (fun i => (st[i]!).isNone) =
      Array.replicate nl.blocks.length false := by
    apply Array.ext
    · simp
    · intro i hi hj
      simp only [Array.size_map, List.size_toArray, List.length_range] at hi
      have hnone : (st[i]!).isNone = false := by
        have hci := hc i hi
        cases h : st[i]! with
        | none => rw [h] at hci; cases hci
        | some v => rfl
      simp [hnone]
  simp only [runResidual, List.size_toArray, hr]
  let scan := fun R : Array Bool =>
    forIn (List.range nl.blocks.length) (R,false) fun (i : ℕ) (acc : Array Bool × Bool) =>
      if acc.1[i]! then
        if !((runDrivers nl)[i]!).all (fun d => match d with
          | some (s,_) => (st[s]!).isSome || acc.1[s]!
          | none => true) then
          (pure (.yield (acc.1.set! i false,true)) : Id (ForInStep (Array Bool × Bool)))
        else pure (.yield acc)
      else pure (.yield acc)
  have hscan : scan (Array.replicate nl.blocks.length false) =
      (pure (Array.replicate nl.blocks.length false,false) : Id (Array Bool × Bool)) := by
    apply forIn_fixed
    intro i hi
    have hi' : i < nl.blocks.length := List.mem_range.mp hi
    simp [hi']
    rfl
  let step := fun (_ : ℕ) (R : Array Bool) => do
    let acc ← scan R
    if !acc.2 then (pure (.done acc.1) : Id (ForInStep (Array Bool)))
    else pure (.yield acc.1)
  have htrim : forIn (List.range (nl.blocks.length+1))
      (Array.replicate nl.blocks.length false) step =
      (pure (Array.replicate nl.blocks.length false) : Id (Array Bool)) := by
    rw [List.range_succ_eq_map, List.forIn_cons]
    simp [step, hscan]
  change ((do
    let R ← forIn (List.range (nl.blocks.length+1))
      (Array.replicate nl.blocks.length false) step
    if !R.any id then pure (ForInStep.done st) else _) : Id (ForInStep RunState)).run = _
  rw [htrim]
  simp

/-- A completed table is a fixed point of the forward scan. -/
theorem runScan_complete (nl : Netlist ι) (ins : Array (Array (Option TV)))
    (T : ℕ) (st : RunState)
    (hc : ∀ i < nl.blocks.length, (st[i]!).isSome = true) :
    runScan nl ins T st = (st,false) := by
  unfold runScan
  change (forIn (List.range nl.blocks.length) (st,false) _ : Id (RunState × Bool)) =
    pure (st,false)
  apply forIn_fixed
  intro i hi
  have hci := hc i (List.mem_range.mp hi)
  simp [hci]
  rfl

private theorem forIn_reach {α β : Type} (k : ℕ) (xs : List α) (states : ℕ → β)
    (f : β → Id (ForInStep β)) (hk : k ≤ xs.length)
    (hf : ∀ i < k, f (states i) = .yield (states (i+1)))
    (hstop : f (states k) = .done (states k)) :
    forIn xs (states 0) (fun _ => f) = (pure (states k) : Id β) := by
  induction k generalizing xs states with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a xs => rw [List.forIn_cons, hstop]; rfl
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons a xs =>
      rw [List.forIn_cons, hf 0 (by omega)]
      change forIn xs (states 1) (fun _ => f) = pure (states (k+1))
      exact ih xs (fun i => states (i+1)) (by simpa using hk)
        (fun i hi => hf (i+1) (by omega)) hstop

/-- A finite sequence of successful forward scans ending in a complete table
is a certificate for the actual runner schedule. The bound is the existing
runner's number of passes, not an added execution assumption. -/
theorem runSchedule_of_scans (nl : Netlist ι) (ins : Array (Array (Option TV)))
    (T k : ℕ) (states : ℕ → RunState) (hk : k ≤ nl.blocks.length+2)
    (h0 : states 0 = Array.replicate nl.blocks.length none)
    (hsteps : ∀ i < k, runScan nl ins T (states i) = (states (i+1),true))
    (hs : (states k).size = nl.blocks.length)
    (hc : ∀ i < nl.blocks.length, ((states k)[i]!).isSome = true) :
    runSchedule nl ins T = states k := by
  unfold runSchedule
  simp only [List.size_toArray]
  rw [← h0]
  apply forIn_reach k _ states
  · simpa using hk
  · intro i hi
    rw [hsteps i hi]
    rfl
  · rw [runScan_complete nl ins T (states k) hc,
      runResidual_complete nl ins T (states k) hs hc]
    rfl

/-- Once a short prefix has been processed, the rest of a scan is inert when
all remaining block slots are already computed. -/
theorem runScan_of_prefix (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ)
    (initial : RunState) (k : ℕ) (states : ℕ → RunState × Bool)
    (hk : k ≤ nl.blocks.length) (h0 : states 0 = (initial,false))
    (hsteps : ∀ i < k, runStep nl ins T (states i) i = states (i+1))
    (htail : ∀ i, k ≤ i → i < nl.blocks.length → ((states k).1[i]!).isSome = true) :
    runScan nl ins T initial = states k := by
  let extended : ℕ → RunState × Bool := fun i => states (min i k)
  have h0' : extended 0 = (initial,false) := by simpa [extended] using h0
  have hs' : ∀ i < nl.blocks.length,
      runStep nl ins T (extended i) i = extended (i+1) := by
    intro i hi
    by_cases hik : i < k
    · simpa [extended, Nat.min_eq_left (Nat.le_of_lt hik),
        Nat.min_eq_left (show i+1 ≤ k by omega)] using hsteps i hik
    · have hki : k ≤ i := by omega
      simp [extended, Nat.min_eq_right hki, Nat.min_eq_right (show k ≤ i+1 by omega),
        runStep, htail i hki hi]
  have he := runScan_of_steps nl ins T initial extended h0' hs'
  simpa [extended, Nat.min_eq_right hk] using he

end Casper.HW.Netlist
