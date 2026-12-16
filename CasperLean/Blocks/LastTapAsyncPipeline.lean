import CasperLean.Blocks.LastTapAsyncArithmetic

/-!
Finite register banks and the paired/odd-lane adder tree.  The executable tree
has one bank after every pair-addition level, including the unpaired residual
lane.  Its specification is a flat sum at a directly indexed input clock.
Startup zero is an explicit model convention, not a vendor power-up claim.
-/

namespace Casper.Blocks.LastTapAsync

universe u

def Registers (depth : Nat) (α : Type u) := Fin depth → α

def shift {depth : Nat} (s : Registers depth α) (x : α) : Registers depth α :=
  fun i => if i.val = 0 then x else s ⟨i.val - 1, by omega⟩

def registerState (depth : Nat) (initial : α) (input : Nat → α) :
    Nat → Registers depth α
  | 0 => fun _ => initial
  | t + 1 => shift (registerState depth initial input t) (input t)

def readRegisters {depth : Nat} (s : Registers depth α) (current : α) : α :=
  if h : depth = 0 then current else s ⟨depth - 1, by omega⟩

def clockPipe (depth : Nat) (initial : α) (input : Nat → α) (t : Nat) : α :=
  readRegisters (registerState depth initial input t) (input t)

theorem register_initial (depth : Nat) (initial : α) (input : Nat → α) :
    registerState depth initial input 0 = fun _ => initial := rfl

theorem register_step (depth : Nat) (initial : α) (input : Nat → α) (t : Nat) :
    registerState depth initial input (t + 1) =
      shift (registerState depth initial input t) (input t) := rfl

theorem register_history (depth : Nat) (initial : α) (input : Nat → α)
    (t : Nat) (i : Fin depth) :
    registerState depth initial input t i =
      if i.val < t then input (t - 1 - i.val) else initial := by
  induction t generalizing i with
  | zero => simp [registerState]
  | succ t ih =>
    by_cases hi : i.val = 0
    · simp [registerState, shift, hi]
    · simp only [registerState, shift, hi, ↓reduceIte]
      rw [ih]
      have ht : (i.val - 1 < t) ↔ (i.val < t + 1) := by omega
      have hn : t - 1 - (i.val - 1) = t + 1 - 1 - i.val := by omega
      simp only [ht, hn]

theorem clockPipe_contract (depth : Nat) (initial : α) (input : Nat → α) (t : Nat) :
    clockPipe depth initial input t =
      if depth ≤ t then input (t - depth) else initial := by
  by_cases hd : depth = 0
  · simp [clockPipe, readRegisters, hd]
  · simp only [clockPipe, readRegisters, hd, ↓reduceDIte]
    rw [register_history]
    have ht : (depth - 1 < t) ↔ (depth ≤ t) := by omega
    have hn : t - 1 - (depth - 1) = t - depth := by omega
    simp only [ht, hn]

theorem clockPipe_delivery (depth : Nat) (initial : α) (input : Nat → α) (n : Nat) :
    clockPipe depth initial input (n + depth) = input n := by
  rw [clockPipe_contract]
  simp

theorem clockPipe_zero (initial : α) (input : Nat → α) (t : Nat) :
    clockPipe 0 initial input t = input t := by simp [clockPipe_contract]

theorem clockPipe_compose (a b : Nat) (initial : α) (input : Nat → α) (t : Nat) :
    clockPipe b initial (clockPipe a initial input) t =
      clockPipe (a + b) initial input t := by
  simp only [clockPipe_contract]
  by_cases hb : b ≤ t
  · simp only [hb, ↓reduceIte]
    by_cases ha : a ≤ t - b
    · have hab : a + b ≤ t := by omega
      simp [ha, hab, Nat.sub_sub, Nat.add_comm]
    · have hab : ¬ a + b ≤ t := by omega
      simp [ha, hab]
  · have hab : ¬ a + b ≤ t := by omega
    simp [hb, hab]

theorem clockPipe_map (f : α → β) (depth : Nat) (initial : α)
    (input : Nat → α) (t : Nat) :
    clockPipe depth (f initial) (fun n => f (input n)) t =
      f (clockPipe depth initial input t) := by
  simp only [clockPipe_contract]
  split <;> rfl

theorem clockPipe_prefix (depth : Nat) (initial : α) (x y : Nat → α) (t : Nat)
    (h : ∀ n, n ≤ t → x n = y n) :
    clockPipe depth initial x t = clockPipe depth initial y t := by
  simp only [clockPipe_contract]
  split
  · exact h _ (by omega)
  · rfl

def sumPairs : List Pair → Pair
  | [] => zeroPair
  | x :: xs => addPair x (sumPairs xs)

def pairReduce : List Pair → List Pair
  | [] => []
  | [x] => [x]
  | x :: y :: xs => addPair x y :: pairReduce xs

theorem addPair_associative (x y z : Pair) :
    addPair (addPair x y) z = addPair x (addPair y z) := by
  simp [addPair, Int.add_assoc]

theorem pairReduce_sum : ∀ xs : List Pair, sumPairs (pairReduce xs) = sumPairs xs := by
  intro xs
  have h : sumPairs (pairReduce xs) = sumPairs xs ∧
      ∀ x : Pair, sumPairs (pairReduce (x :: xs)) = sumPairs (x :: xs) := by
    induction xs with
    | nil => exact ⟨rfl, fun _ => rfl⟩
    | cons y ys ih =>
      refine ⟨ih.2 y, ?_⟩
      intro x
      simp only [pairReduce, sumPairs, ih.1, addPair_associative]
  exact h.1

theorem pairReduce_length : ∀ xs : List Pair,
    (pairReduce xs).length = (xs.length + 1) / 2 := by
  intro xs
  have h : (pairReduce xs).length = (xs.length + 1) / 2 ∧
      ∀ x : Pair, (pairReduce (x :: xs)).length = ((x :: xs).length + 1) / 2 := by
    induction xs with
    | nil =>
      refine ⟨rfl, ?_⟩
      intro x
      simp [pairReduce]
    | cons y ys ih =>
      refine ⟨ih.2 y, ?_⟩
      intro x
      simp only [pairReduce, List.length_cons, ih.1]
      omega
  exact h.1

theorem pairReduce_zeros : ∀ n : Nat,
    pairReduce (List.replicate n zeroPair) = List.replicate ((n + 1) / 2) zeroPair := by
  intro n
  have h :
      pairReduce (List.replicate n zeroPair) = List.replicate ((n + 1) / 2) zeroPair ∧
      pairReduce (List.replicate (n + 1) zeroPair) =
        List.replicate ((n + 1 + 1) / 2) zeroPair := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hn : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      change pairReduce (List.replicate (n + 2) zeroPair) =
        List.replicate ((n + 2 + 1) / 2) zeroPair
      simp [List.replicate_succ, pairReduce, ih.1, hn, addPair_zero]
  exact h.1

theorem sumPairs_zeros (n : Nat) : sumPairs (List.replicate n zeroPair) = zeroPair := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, sumPairs, ih, addPair_zero]

def levelWidth (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => levelWidth ((n + 1) / 2) k

def reduceLevels : Nat → List Pair → List Pair
  | 0, xs => xs
  | k + 1, xs => reduceLevels k (pairReduce xs)

theorem reduceLevels_sum (k : Nat) (xs : List Pair) :
    sumPairs (reduceLevels k xs) = sumPairs xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => rw [reduceLevels, ih, pairReduce_sum]

theorem reduceLevels_length (k : Nat) (xs : List Pair) :
    (reduceLevels k xs).length = levelWidth xs.length k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => simp [reduceLevels, ih, pairReduce_length, levelWidth]

theorem reduceLevels_zeros (k n : Nat) :
    reduceLevels k (List.replicate n zeroPair) =
      List.replicate (levelWidth n k) zeroPair := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [reduceLevels, pairReduce_zeros, ih, levelWidth]

theorem levelWidth_positive (k n : Nat) (hn : 0 < n) : 0 < levelWidth n k := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih _ (by omega)

theorem levelWidth_at_most_one (k n : Nat) (hn : n ≤ 2 ^ k) : levelWidth n k ≤ 1 := by
  induction k generalizing n with
  | zero => simpa [levelWidth] using hn
  | succ k ih =>
    apply ih
    rw [Nat.pow_succ] at hn
    omega

theorem reduceLevels_singleton (k : Nat) (xs : List Pair)
    (hpos : 0 < xs.length) (hbound : xs.length ≤ 2 ^ k) :
    reduceLevels k xs = [sumPairs xs] := by
  have hl := reduceLevels_length k xs
  have hp := levelWidth_positive k xs.length hpos
  have hu := levelWidth_at_most_one k xs.length hbound
  have hs := reduceLevels_sum k xs
  have he : (reduceLevels k xs).length = 1 := by omega
  cases hx : reduceLevels k xs with
  | nil => simp [hx] at he
  | cons a tail =>
    have ht : tail = [] := by
      cases tail with
      | nil => rfl
      | cons b rest => simp [hx] at he
    subst tail
    simp [hx, sumPairs, addPair_zero] at hs
    simp [hs]

/-- The source pairs adjacent lanes; an odd terminal lane enters the same
    latency bank unchanged.  Subsequent levels consume the prior bank outputs. -/
def treeExecute (n : Nat) : Nat → Nat → (Nat → List Pair) → Nat → List Pair
  | 0, _, input, t => input t
  | k + 1, delay, input, t =>
    treeExecute ((n + 1) / 2) k delay
      (clockPipe delay (List.replicate ((n + 1) / 2) zeroPair)
        (fun s => pairReduce (input s))) t

/-- Complete startup and filled behavior of every tree level, with no input
    enable, reset, arithmetic, or child-correctness hypothesis. -/
theorem treeExecute_contract (k n delay : Nat) (input : Nat → List Pair) (t : Nat) :
    treeExecute n k delay input t =
      if k * delay ≤ t then reduceLevels k (input (t - k * delay))
      else List.replicate (levelWidth n k) zeroPair := by
  induction k generalizing n input t with
  | zero => simp [treeExecute, reduceLevels]
  | succ k ih =>
    rw [treeExecute, ih]
    have hstep : (k + 1) * delay = k * delay + delay := by
      simp [Nat.add_mul]
    by_cases hk : k * delay ≤ t
    · simp only [hk, ↓reduceIte, clockPipe_contract]
      by_cases hd : delay ≤ t - k * delay
      · have htot : (k + 1) * delay ≤ t := by rw [hstep]; omega
        have hi : t - k * delay - delay = t - (k + 1) * delay := by rw [hstep]; omega
        simp only [hd, htot, ↓reduceIte, hi, reduceLevels]
      · have htot : ¬ (k + 1) * delay ≤ t := by rw [hstep]; omega
        simp [hd, htot, reduceLevels_zeros, levelWidth]
    · have htot : ¬ (k + 1) * delay ≤ t := by rw [hstep]; omega
      simp [hk, htot, levelWidth]

theorem treeExecute_sum (k n delay : Nat) (input : Nat → List Pair) (t : Nat) :
    sumPairs (treeExecute n k delay input t) =
      if k * delay ≤ t then sumPairs (input (t - k * delay)) else zeroPair := by
  rw [treeExecute_contract]
  split
  · exact reduceLevels_sum k _
  · exact sumPairs_zeros _

theorem treeExecute_output (k n delay : Nat) (hn : 0 < n) (hb : n ≤ 2 ^ k)
    (input : Nat → List Pair) (hshape : ∀ t, (input t).length = n) (t : Nat) :
    (treeExecute n k delay input t).headD zeroPair =
      if k * delay ≤ t then sumPairs (input (t - k * delay)) else zeroPair := by
  rw [treeExecute_contract]
  split
  · rw [reduceLevels_singleton k _ (by rw [hshape]; exact hn)
        (by rw [hshape]; exact hb)]
    rfl
  · have hp := levelWidth_positive k n hn
    cases hh : levelWidth n k with
    | zero => omega
    | succ j => simp [List.replicate_succ]

theorem odd_lane_preserved (x : Pair) : pairReduce [x] = [x] := rfl

theorem three_lane_schedule (x y z : Pair) :
    pairReduce [x, y, z] = [addPair x y, z] := rfl

theorem two_levels_three_lanes (x y z : Pair) :
    reduceLevels 2 [x, y, z] = [addPair (addPair x y) z] := rfl

end Casper.Blocks.LastTapAsync
