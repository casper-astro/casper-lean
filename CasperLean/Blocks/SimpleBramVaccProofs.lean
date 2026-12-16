import CasperLean.Blocks.SimpleBramVaccArithmetic

namespace Casper.SimpleBramVacc

theorem replicate_append (zero : α) (n m : Nat) :
    List.replicate n zero ++ List.replicate m zero = List.replicate (n + m) zero := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_add]

theorem initial_flatten (c : Config) :
    (State.initial c).data.flatten = List.replicate c.length (0 : BitVec c.width) := by
  change List.replicate 2 (0 : BitVec c.width) ++
    (List.replicate c.memorySize 0 ++ List.replicate 2 0) = _
  rw [replicate_append, replicate_append]
  congr 1
  simp [Config.length]
  omega

theorem flattened_size (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (run c input newAcc t).data.flatten.length = c.length := by
  rw [flatten_size, memory_size]
  rfl

/-- The actual state holds precisely the pending chronological injections.
This derives all startup, fill and drain behavior for arbitrary histories. -/
theorem flattened_slots (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool)
    (t i : Nat) (hi : i < c.length) :
    slot 0 (run c input newAcc t).data.flatten i =
      if t + i < c.length then 0 else injected c input newAcc (t + i - c.length) := by
  induction t generalizing i with
  | zero =>
    rw [show run c input newAcc 0 = State.initial c from rfl, initial_flatten, slot_replicate]
    simp [hi]
  | succ t ih =>
    have hs := flattened_size c input newAcc t
    rw [flattened_transition, slot_queueStep 0 _ _ i (by omega), hs]
    by_cases hin : i + 1 < c.length
    · rw [ite_eq_left hin, ih (i + 1) hin]
      have he : t + (i + 1) = t + 1 + i := by omega
      simp only [he]
    · rw [ite_eq_right hin]
      have he : i + 1 = c.length := by omega
      have hlate : ¬t + 1 + i < c.length := by omega
      have ht : t + 1 + i - c.length = t := by omega
      simp [hlate, ht]

theorem dout_startup (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool)
    (t : Nat) (ht : t < c.length) : (output c input newAcc t).dout = 0 := by
  have h := flattened_slots c input newAcc t 0 (length_positive c)
  simpa [DataState.flatten, slot, output, ht] using h

/-- The two adder stages, read-before-write ring, and two RAM output stages
deliver the exact injection at clock t+L, without a child-correctness premise. -/
theorem dout_delayed (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (output c input newAcc (t + c.length)).dout = injected c input newAcc t := by
  have h := flattened_slots c input newAcc (t + c.length) 0 (length_positive c)
  have hlate : ¬ t + c.length < c.length := by omega
  simpa [DataState.flatten, slot, output, hlate] using h

theorem output_valid (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (output c input newAcc t).valid = validSpec c.length newAcc t := by
  simp only [output, control_projection, control_valid_refinement]

/-- Source-grounded recurrence, derived from the explicit machine state. -/
theorem feedback_equation (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (output c input newAcc (t + c.length)).dout =
      BitVec.ofInt c.width (scaledInput c (input t)) +
        if validSpec c.length newAcc t then 0 else (output c input newAcc t).dout := by
  rw [dout_delayed]
  simp only [injected, addWord_bits, control_projection, control_valid_refinement, output]

/-- Independent public specification: input-event identities along one vector
lane, cut by the input-only valid window. It contains no machine states,
registers, BRAM reads, execution calls, or output values. -/
def contributors (c : Config) (newAcc : Nat → Bool) (t : Nat) : List Nat :=
  if _h : t < c.length then [] else
    (if validSpec c.length newAcc (t - c.length) then []
      else contributors c newAcc (t - c.length)) ++ [t - c.length]
termination_by t
decreasing_by have := length_positive c; omega

def contributionSum (c : Config) (input : Nat → Sample) : List Nat → Int
  | [] => 0
  | e :: es => scaledInput c (input e) + contributionSum c input es

def specification (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) : BitVec c.width :=
  BitVec.ofInt c.width (contributionSum c input (contributors c newAcc t))

theorem contributors_startup (c : Config) (newAcc : Nat → Bool) (t : Nat) (ht : t < c.length) :
    contributors c newAcc t = [] := by rw [contributors, dite_eq_left ht]

theorem contributors_delayed (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    contributors c newAcc (t + c.length) =
      (if validSpec c.length newAcc t then [] else contributors c newAcc t) ++ [t] := by
  rw [contributors, dite_eq_right (by omega)]
  simp

theorem contributionSum_append (c : Config) (input : Nat → Sample) (xs ys : List Nat) :
    contributionSum c input (xs ++ ys) = contributionSum c input xs + contributionSum c input ys := by
  induction xs with
  | nil => simp [contributionSum]
  | cons x xs ih => simp [contributionSum, ih, Int.add_assoc]

/-- Principal arbitrary-history value refinement. It is quantified over ALL
resolved configurations, upstream input formats, controls and unbounded clocks. -/
theorem arbitrary_history (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (output c input newAcc t).dout = specification c input newAcc t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < c.length
    · rw [dout_startup c input newAcc t ht]
      simp [specification, contributors_startup c newAcc t ht, contributionSum]
    · have hL := length_positive c
      have hs : t - c.length < t := by omega
      have he : t = (t - c.length) + c.length := by omega
      conv => lhs; rw [he, feedback_equation]
      unfold specification
      rw [contributors, dite_eq_right ht, contributionSum_append]
      cases hv : validSpec c.length newAcc (t - c.length)
      · simp only [Bool.false_eq_true, ↓reduceIte, contributionSum, Int.add_zero]
        rw [ih (t - c.length) hs]
        simp only [specification, BitVec.ofInt_add]
        exact BitVec.add_comm _ _
      · simp [contributionSum]

/-- A new input event appears once, at the end of its first delivered sum. -/
theorem newest_event (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (contributors c newAcc (t + c.length)).getLast? = some t := by
  rw [contributors_delayed]
  simp

theorem contribution_before_output (c : Config) (newAcc : Nat → Bool) (t e : Nat)
    (he : e ∈ contributors c newAcc t) : e + c.length ≤ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < c.length
    · rw [contributors_startup c newAcc t ht] at he
      simp at he
    · rw [contributors, dite_eq_right ht, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · cases hv : validSpec c.length newAcc (t - c.length)
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at he
          have hL := length_positive c
          have hh := ih (t - c.length) (by omega) he
          omega
        · simp [hv] at he
      · omega

theorem contributors_nodup (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (contributors c newAcc t).Nodup := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < c.length
    · simp [contributors_startup c newAcc t ht]
    · rw [contributors, dite_eq_right ht]
      have hL := length_positive c
      cases hv : validSpec c.length newAcc (t - c.length)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hn := ih (t - c.length) (by omega)
        have hnot : t - c.length ∉ contributors c newAcc (t - c.length) := by
          intro he
          have hb := contribution_before_output c newAcc (t - c.length) (t - c.length) he
          omega
        apply List.nodup_append.mpr
        refine ⟨hn, by simp, ?_⟩
        intro a ha b hb hab
        have hb' := List.mem_singleton.mp hb
        exact hnot (hab.trans hb' ▸ ha)
      · simp

/-- Every contributing event remains in its original vector lane. -/
theorem contribution_lane (c : Config) (newAcc : Nat → Bool) (t e : Nat)
    (he : e ∈ contributors c newAcc t) : e % c.length = t % c.length := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < c.length
    · simp [contributors_startup c newAcc t ht] at he
    · have hL := length_positive c
      have heq : t = t - c.length + c.length := by omega
      have hm : (t - c.length) % c.length = t % c.length := by
        conv => rhs; rw [heq]
        simp
      rw [contributors, dite_eq_right ht, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · cases hv : validSpec c.length newAcc (t - c.length)
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at he
          exact (ih (t - c.length) (by omega) he).trans hm
        · simp [hv] at he
      · simpa [he] using hm

/-- Absolute first-delivery clocks strictly preserve input-event order. -/
theorem first_delivery_order (c : Config) (s t : Nat) :
    s + c.length < t + c.length ↔ s < t := by omega

theorem first_delivery_identity (c : Config) (s t : Nat) :
    s + c.length = t + c.length ↔ s = t := by omega

theorem input_is_delivered (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    t ∈ contributors c newAcc (t + c.length) := by
  rw [contributors_delayed]
  simp

/-- A valid-high input clock replaces the complete old lane accumulation. -/
theorem clear_cuts_history (c : Config) (newAcc : Nat → Bool) (t : Nat)
    (hv : validSpec c.length newAcc t = true) :
    contributors c newAcc (t + c.length) = [t] := by
  simp [contributors_delayed, hv]

/-- Strict chronological ordering of contributing identities inside each sum,
in addition to the separate no-duplication and vector-lane results. -/
theorem contributors_ordered (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (contributors c newAcc t).Pairwise (fun a b => a < b) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < c.length
    · simp [contributors_startup c newAcc t ht]
    · rw [contributors, dite_eq_right ht]
      have hL := length_positive c
      cases hv : validSpec c.length newAcc (t - c.length)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.pairwise_append]
        refine ⟨ih (t - c.length) (by omega), by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst b
        have h := contribution_before_output c newAcc (t - c.length) a ha
        omega
      · simp

end Casper.SimpleBramVacc
