/- Primitive-to-event refinement for the complete frame-length family. -/
import CasperLean.Blocks.FrameLenCheckerSpec

namespace Casper.Blocks.FrameLenChecker
open Casper.HW Casper.Fixed

/-- Present Boolean values on the three public control ports. -/
def booleanInp (input : Nat → Input) : Nat → Nat → Option TV
  | 1, t => some (bit (input t).valid)
  | 2, t => some (bit (input t).eof)
  | 3, t => some (bit (input t).badFrame)
  | _, _ => none

theorem gate_and_bits (a b : Bool) :
    gate .and (some (bit a)) (some (bit b)) = some (bit (a && b)) := by
  cases a <;> cases b <;>
    simp [gate, bit, boolTy, Prim.evalComb, List.range_succ]

theorem gate_or_bits (a b : Bool) :
    gate .or (some (bit a)) (some (bit b)) = some (bit (a || b)) := by
  cases a <;> cases b <;>
    simp [gate, bit, boolTy, Prim.evalComb, List.range_succ]

theorem markerTrace_boolean (input : Nat → Input) (t : Nat) :
    markerTrace (booleanInp input) t =
      some (bit ((input t).eof || (input t).badFrame)) := by
  simp [markerTrace, booleanInp, gate_or_bits, Bool.or_comm]

theorem terminalTrace_boolean (input : Nat → Input) (t : Nat) :
    terminalTrace (booleanInp input) t = some (bit (terminal (input t))) := by
  simp [terminalTrace, markerTrace_boolean, booleanInp, gate_and_bits,
    terminal, Bool.and_comm]

/-- The unsigned counter starts at zero for every resolved width, including zero. -/
theorem counter_initial (w : Nat) :
    (counter w).initState [] = some (word w 0) := by
  simp [counter, Prim.initState, word]

/-- All reset/enable priorities are discharged from the actual primitive. -/
theorem counter_step_bits (w q : Nat) (rst en : Bool) :
    (counter w).stepState (some (word w q)) [some (bit rst), some (bit en)] =
      some (word w (if rst then 0 else if en then (q+1) % 2^w else q)) := by
  cases rst <;> cases en <;> simp [counter, Prim.stepState, word, bit, boolTy]

/-- Saturation of every resolved integer constant, with negative and zero-width
extensions retained. This is the primitive's policy, not a MATLAB validator. -/
theorem constant_value (w : Nat) (threshold : Int) :
    (constant w threshold).evalComb [] = some (word w (limit w threshold)) := by
  have hp : (0 : Int) < 2^w := by positivity
  have hcast : ((2^w : Nat) : Int) = (2 : Int)^w := by norm_cast
  have h0 : (0 : Int) ≤ max 0 (min ((2 : Int)^w - 1) threshold) := le_max_left _ _
  have hlt : max 0 (min ((2 : Int)^w - 1) threshold) < (2 : Int)^w := by
    apply max_lt_iff.mpr
    exact ⟨hp, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  have hvalue : (max 0 (min ((2 : Int)^w - 1) threshold)).toNat =
      limit w threshold := by
    unfold limit
    omega
  simp [constant, Prim.evalComb, word, fit, lo, hi, toBits,
    Int.emod_eq_of_lt h0 hlt, hvalue]

/-- The relational primitive reads the actual unsigned words, independently of
the counter invariant. No fixed width or bounded-history hypothesis is used. -/
theorem relation_words (w q k : Nat) :
    (Prim.relational "a!=b" 0).evalComb [word w q, word w k] =
      some (bit (decide (q ≠ k))) := by
  simp [Prim.evalComb, word, bit, boolTy, TV.val, ofBits]

/-- Unbounded finite-prefix induction from primitive state to event count. -/
theorem countTrace_boolean (w : Nat) (input : Nat → Input) (t : Nat) :
    countTrace w (booleanInp input) t =
      some (word w (openWords input t % 2^w)) := by
  induction t with
  | zero => simp [countTrace, counter_initial, openWords]
  | succ t ih =>
    simp only [countTrace, ih, terminalTrace_boolean, booleanInp, counter_step_bits]
    cases ht : terminal (input t) <;> cases hv : (input t).valid <;>
      simp [openWords, ht, hv, Nat.add_mod]

theorem mismatchTrace_boolean (w : Nat) (threshold : Int)
    (input : Nat → Input) (t : Nat) :
    mismatchTrace w threshold (booleanInp input) t =
      some (bit (decide (openWords input t % 2^w ≠ limit w threshold))) := by
  simp [mismatchTrace, countTrace_boolean, constant_value, relation_words]

/-- Every public value of the primitive composition equals the independently
defined current-clock event predicate, for arbitrary Boolean histories. -/
theorem outputTrace_boolean (w : Nat) (threshold : Int)
    (input : Nat → Input) (t : Nat) :
    outputTrace w threshold (booleanInp input) t =
      some (bit (errorSpec w threshold input t)) := by
  simp [outputTrace, terminalTrace_boolean, mismatchTrace_boolean,
    gate_and_bits, errorSpec]

/-- Present Boolean contracts include exact metadata and one-bit boundedness. -/
theorem bit_metadata (b : Bool) :
    (bit b).ty = boolTy ∧ (bit b).bits < 2 := by
  cases b <;> decide

theorem markerTrace_congr (a b : Nat → Nat → Option TV) (t : Nat)
    (h2 : a 2 t = b 2 t) (h3 : a 3 t = b 3 t) :
    markerTrace a t = markerTrace b t := by
  simp only [markerTrace, h2, h3]

theorem terminalTrace_congr (a b : Nat → Nat → Option TV) (t : Nat)
    (h1 : a 1 t = b 1 t) (h2 : a 2 t = b 2 t) (h3 : a 3 t = b 3 t) :
    terminalTrace a t = terminalTrace b t := by
  rw [terminalTrace, terminalTrace, markerTrace_congr a b t h2 h3, h1]

/-- Optional typed inputs after the requested clock cannot affect counter state. -/
theorem countTrace_prefix (w : Nat) (a b : Nat → Nat → Option TV) (t : Nat)
    (h : ∀ u < t, ∀ p ∈ [1, 2, 3], a p u = b p u) :
    countTrace w a t = countTrace w b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [countTrace, countTrace, ih (fun u hu p hp => h u (by omega) p hp)]
    rw [terminalTrace_congr a b t (h t (by omega) 1 (by simp))
      (h t (by omega) 2 (by simp)) (h t (by omega) 3 (by simp))]
    rw [h t (by omega) 1 (by simp)]

/-- Exact finite-horizon consistency of optional outputs, including failures. -/
theorem outputTrace_prefix (w : Nat) (threshold : Int)
    (a b : Nat → Nat → Option TV) (t : Nat)
    (h : ∀ u ≤ t, ∀ p ∈ [1, 2, 3], a p u = b p u) :
    outputTrace w threshold a t = outputTrace w threshold b t := by
  rw [outputTrace, outputTrace, terminalTrace_congr a b t
    (h t le_rfl 1 (by simp)) (h t le_rfl 2 (by simp)) (h t le_rfl 3 (by simp))]
  simp only [mismatchTrace, countTrace_prefix w a b t
    (fun u hu p hp => h u (by omega) p hp)]

theorem gate_none_left (fn : LogicFn) (b : Option TV) :
    gate fn none b = none := by simp [gate]

theorem gate_none_right (fn : LogicFn) (a : Option TV) :
    gate fn a none = none := by cases a <;> simp [gate]

/-- An absent control is not silently interpreted as a false hardware signal. -/
theorem terminalTrace_none_of_missing (inp : Nat → Nat → Option TV) (t : Nat)
    (h : inp 1 t = none ∨ inp 2 t = none ∨ inp 3 t = none) :
    terminalTrace inp t = none := by
  rcases h with h | h | h
  · simp [terminalTrace, h, gate_none_right]
  · simp [terminalTrace, markerTrace, h, gate_none_right, gate_none_left]
  · simp [terminalTrace, markerTrace, h, gate_none_left]

theorem countTrace_none_succ (w : Nat) (inp : Nat → Nat → Option TV) (t : Nat)
    (h : countTrace w inp t = none) : countTrace w inp (t+1) = none := by
  simp [countTrace, counter, Prim.stepState, h]

/-- The repository's absent-state convention is absorbing, even if a later
present terminal would physically reset the register. -/
theorem countTrace_none_future (w : Nat) (inp : Nat → Nat → Option TV) (t n : Nat)
    (h : countTrace w inp t = none) : countTrace w inp (t+n) = none := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa [Nat.add_assoc] using countTrace_none_succ w inp (t+n) ih

theorem countTrace_none_of_missing (w : Nat) (inp : Nat → Nat → Option TV) (t : Nat)
    (h : inp 1 t = none ∨ inp 2 t = none ∨ inp 3 t = none) :
    countTrace w inp (t+1) = none := by
  have ht := terminalTrace_none_of_missing inp t h
  cases hs : countTrace w inp t <;> simp [countTrace, counter, Prim.stepState, hs, ht]

theorem outputTrace_none_of_missing (w : Nat) (threshold : Int)
    (inp : Nat → Nat → Option TV) (t : Nat)
    (h : inp 1 t = none ∨ inp 2 t = none ∨ inp 3 t = none) :
    outputTrace w threshold inp t = none := by
  simp [outputTrace, terminalTrace_none_of_missing inp t h, gate_none_left]

theorem outputTrace_none_of_count (w : Nat) (threshold : Int)
    (inp : Nat → Nat → Option TV) (t : Nat) (h : countTrace w inp t = none) :
    outputTrace w threshold inp t = none := by
  simp [outputTrace, mismatchTrace, h, gate_none_right]

/-- Missingness affects the current output and all later counter-dependent
outputs; this is separately stated from the present-Boolean hardware contract. -/
theorem missing_control_absorbing (w : Nat) (threshold : Int)
    (inp : Nat → Nat → Option TV) (t : Nat)
    (h : inp 1 t = none ∨ inp 2 t = none ∨ inp 3 t = none) :
    ∀ n, outputTrace w threshold inp (t+n) = none := by
  intro n
  cases n with
  | zero => simpa using outputTrace_none_of_missing w threshold inp t h
  | succ n =>
    apply outputTrace_none_of_count
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      countTrace_none_future w inp (t+1) n (countTrace_none_of_missing w inp t h)

end Casper.Blocks.FrameLenChecker
