/-
Independent total optional-word contract for frame_len_checker. The source's
inherited input types are retained: this specification includes missing ports,
malformed raw bits, changing metadata, zero widths and non-Boolean controls.
No specification definition calls a primitive, netlist, or execution recurrence.
-/
import CasperLean.Blocks.FrameLenCheckerValues

namespace Casper.Blocks.FrameLenChecker
open Casper.HW

/-- Exact metadata-sensitive two-word AND, defined by natural-number bitwise
arithmetic rather than the primitive interpreter's bit-position fold. -/
def wordAnd (left right : Option TV) : Option TV := do
  let a ← left
  let b ← right
  if b.ty = a.ty then some ⟨a.ty, Nat.land a.bits b.bits % 2^a.ty.w⟩ else none

/-- Exact metadata-sensitive two-word OR; every raw value is reduced to width. -/
def wordOr (left right : Option TV) : Option TV := do
  let a ← left
  let b ← right
  if b.ty = a.ty then some ⟨a.ty, Nat.lor a.bits b.bits % 2^a.ty.w⟩ else none

/-- Source control topology at the independent bitwise-word level. -/
def wordTerminal (inp : Nat → Nat → Option TV) (t : Nat) : Option TV :=
  wordAnd (wordOr (inp 3 t) (inp 2 t)) (inp 1 t)

/-- Unbounded optional event count. Every prior-state/control must be present;
a low terminal bit resets, otherwise the low valid bit contributes one event.
The count itself is not a machine register and does not wrap. -/
def wordOpen (inp : Nat → Nat → Option TV) : Nat → Option Nat
  | 0 => some 0
  | t+1 => do
    let q ← wordOpen inp t
    let last ← wordTerminal inp t
    let valid ← inp 1 t
    some (if last.bits.testBit 0 then 0
      else q + if valid.bits.testBit 0 then 1 else 0)

def atLimit (w : Nat) (k : Int) (inp : Nat → Nat → Option TV) (t : Nat) :=
  (wordOpen inp t).map fun q => bit (decide (q % 2^w = limit w k))

/-- Optional metadata is checked on both gates driving the sticky enable.
Missing state remains missing even on a subsequent terminal. -/
def wordSticky (w : Nat) (k : Int) (inp : Nat → Nat → Option TV) : Nat → Option TV
  | 0 => some (bit false)
  | t+1 => do
    let prev ← wordSticky w k inp t
    let hit ← atLimit w k inp t
    let last ← wordTerminal inp t
    let en ← wordOr (wordAnd (inp 1 t) (some hit)) (some last)
    some (if last.bits % 2 = 1 then bit false else if en.bits % 2 = 1 then hit else prev)

def wordContract (w : Nat) (threshold : Int) (inp : Nat → Nat → Option TV)
    (t : Nat) : Option TV :=
  wordAnd (wordTerminal inp t)
    (wordOr ((wordOpen inp t).map fun q => bit (decide (q % 2^w ≠ limit w threshold)))
      (wordSticky w threshold inp t))

/-- Reassembling the low w bits equals exact modular truncation. -/
theorem word_bit_fold (n w : Nat) :
    (List.range w).foldl (fun a i => a + if n.testBit i then 2^i else 0) 0 = n % 2^w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih]
    rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2^w) with h | h <;> simp [h]

theorem and_eval_words (a b : TV) :
    (Prim.logical .and 2 0).evalComb [a,b] =
      if b.ty = a.ty then some ⟨a.ty, Nat.land a.bits b.bits % 2^a.ty.w⟩ else none := by
  by_cases h : b.ty = a.ty
  · simp only [Prim.evalComb, List.all_cons, List.all_nil, Bool.and_true,
      h, decide_true, ite_true, List.map_cons, List.map_nil, id_eq]
    apply congrArg (fun n => some (⟨a.ty,n⟩ : TV))
    have hf := word_bit_fold (a.bits &&& b.bits) a.ty.w
    simp only [Nat.testBit_and] at hf
    simpa only [Nat.land_eq, Nat.testBit_eq_decide_div_mod_eq] using hf
  · simp [Prim.evalComb, h]

theorem or_eval_words (a b : TV) :
    (Prim.logical .or 2 0).evalComb [a,b] =
      if b.ty = a.ty then some ⟨a.ty, Nat.lor a.bits b.bits % 2^a.ty.w⟩ else none := by
  by_cases h : b.ty = a.ty
  · simp only [Prim.evalComb, List.all_cons, List.all_nil, Bool.and_true,
      h, decide_true, ite_true, List.map_cons, List.map_nil,
      List.any_cons, List.any_nil, Bool.or_false, id_eq]
    apply congrArg (fun n => some (⟨a.ty,n⟩ : TV))
    have hf := word_bit_fold (a.bits ||| b.bits) a.ty.w
    simp only [Nat.testBit_or] at hf
    simpa only [Nat.lor_eq, Nat.testBit_eq_decide_div_mod_eq] using hf
  · simp [Prim.evalComb, h]

theorem gate_and_word (a b : Option TV) : gate .and a b = wordAnd a b := by
  cases a <;> cases b <;> simp [gate, wordAnd, and_eval_words]

theorem gate_or_word (a b : Option TV) : gate .or a b = wordOr a b := by
  cases a <;> cases b <;> simp [gate, wordOr, or_eval_words]

theorem terminalTrace_word (inp : Nat → Nat → Option TV) (t : Nat) :
    terminalTrace inp t = wordTerminal inp t := by
  simp [terminalTrace, markerTrace, gate_and_word, gate_or_word, wordTerminal]

theorem counter_step_words (w q : Nat) (rst en : TV) :
    (counter w).stepState (some (word w q)) [some rst, some en] =
      some (word w (if rst.bits.testBit 0 then 0
        else if en.bits.testBit 0 then (q+1)%2^w else q)) := by
  by_cases hr : rst.bits % 2 = 1 <;> by_cases he : en.bits % 2 = 1 <;>
    simp [counter, Prim.stepState, word, Nat.testBit_zero, hr, he]

/-- Arbitrary raw input histories, with no hidden well-typedness or service
hypothesis: the executable register is the residue of the optional event count. -/
theorem countTrace_word (w : Nat) (inp : Nat → Nat → Option TV) (t : Nat) :
    countTrace w inp t = (wordOpen inp t).map (fun q => word w (q%2^w)) := by
  induction t with
  | zero => simp [countTrace, counter_initial, wordOpen]
  | succ t ih =>
    rw [countTrace, ih, terminalTrace_word]
    cases hq : wordOpen inp t with
    | none => simp [wordOpen, hq, counter, Prim.stepState]
    | some q =>
      cases hr : wordTerminal inp t with
      | none => simp [wordOpen, hq, hr, counter, Prim.stepState]
      | some last =>
        cases he : inp 1 t with
        | none => simp [wordOpen, hq, hr, he, counter, Prim.stepState]
        | some valid =>
          simp only [Option.map_some, counter_step_words]
          cases hl : last.bits.testBit 0 <;> cases hv : valid.bits.testBit 0 <;>
            simp [wordOpen, hq, hr, he, hl, hv, Nat.add_mod, -Nat.testBit_zero]

theorem word_mod_two (n : Nat) : n%2 = if n.testBit 0 then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]

/-- The final source gate compares all four metadata fields with the Boolean
comparator result, and otherwise uses precisely the retained low control bit. -/
theorem wordAnd_bit (a : TV) (b : Bool) :
    wordAnd (some a) (some (bit b)) =
      if a.ty = boolTy then some (bit (a.bits.testBit 0 && b)) else none := by
  cases a with
  | mk ty raw =>
    by_cases h : ty = boolTy
    · cases b <;> simp [wordAnd, bit, h, boolTy, Nat.land_eq, -Nat.testBit_zero]
      exact word_mod_two raw
    · simp [wordAnd, bit, h, Ne.symm h]

theorem equalTrace_word (w : Nat) (k : Int) (inp : Nat → Nat → Option TV) (t : Nat) :
    equalTrace w k inp t = atLimit w k inp t := by
  simp only [equalTrace, countTrace_word, constant_value, atLimit]
  cases wordOpen inp t <;> simp [equal_words]

theorem stickyTrace_word (w : Nat) (k : Int) (inp : Nat → Nat → Option TV) (t : Nat) :
    stickyTrace w k inp t = wordSticky w k inp t := by
  induction t with
  | zero =>
    simp [stickyTrace, equalTrace_word, atLimit, wordOpen, wordSticky]
    rfl
  | succ t ih =>
    rw [stickyTrace, ih, enableTrace, hitTrace, equalTrace_word, terminalTrace_word,
      gate_or_word, gate_and_word, wordSticky]
    cases hp : wordSticky w k inp t with
    | none => simp [sticky, Prim.stepState]
    | some p =>
      cases hq : wordOpen inp t with
      | none => simp [atLimit, hq, sticky, Prim.stepState]
      | some q =>
        let b := bit (decide (q % 2^w = limit w k))
        have hb : atLimit w k inp t = some b := by simp [atLimit, hq, b]
        rw [hb]
        cases hl : wordTerminal inp t with
        | none => simp [sticky, Prim.stepState]
        | some last =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          cases he : wordOr (wordAnd (inp 1 t) (some b)) (some last) <;>
            simp [sticky, Prim.stepState, b, bit, boolTy, Casper.Fixed.toBits]
          split <;> first | rfl | split <;> rfl

theorem outputTrace_word (w : Nat) (threshold : Int)
    (inp : Nat → Nat → Option TV) (t : Nat) :
    outputTrace w threshold inp t = wordContract w threshold inp t := by
  rw [outputTrace, rejectTrace, terminalTrace_word, gate_and_word, gate_or_word, stickyTrace_word]
  simp only [wordContract, mismatchTrace, countTrace_word, constant_value]
  cases wordOpen inp t <;> simp [relation_words]

theorem word_bit_low (b : Bool) : (bit b).bits.testBit 0 = b := by
  cases b <;> decide

theorem wordTerminal_boolean (input : Nat → Input) (t : Nat) :
    wordTerminal (booleanInp input) t = some (bit (terminal (input t))) := by
  rw [← terminalTrace_word]
  exact terminalTrace_boolean input t

/-- The Boolean public contract is a productive specialization of the total
word specification, not an additional assumption in its main theorem. -/
theorem wordOpen_boolean (input : Nat → Input) (t : Nat) :
    wordOpen (booleanInp input) t = some (openWords input t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [wordOpen, ih, wordTerminal_boolean, booleanInp, word_bit_low, openWords, -Nat.testBit_zero]

theorem wordContract_boolean (w : Nat) (threshold : Int)
    (input : Nat → Input) (t : Nat) :
    wordContract w threshold (booleanInp input) t = some (bit (errorSpec w threshold input t)) := by
  rw [← outputTrace_word, outputTrace_boolean]

theorem wordContract_shape (w : Nat) (threshold : Int)
    (inp : Nat → Nat → Option TV) (t : Nat) (v : TV)
    (h : wordContract w threshold inp t = some v) : v.ty = boolTy ∧ v.bits < 2 := by
  unfold wordContract at h
  cases ht : wordTerminal inp t <;> cases hq : wordOpen inp t <;>
    cases hs : wordSticky w threshold inp t <;>
      simp [wordAnd, wordOr, ht, hq, hs, bit] at h
  rename_i last q s
  by_cases hty : s.ty = boolTy
  · by_cases hl : boolTy = last.ty
    · simp [hty, hl.symm] at h
      subst v
      exact ⟨rfl, Nat.mod_lt _ (by decide)⟩
    · simp [hty, hl] at h
  · simp [hty] at h

theorem wordOpen_none_succ (inp : Nat → Nat → Option TV) (t : Nat)
    (h : wordOpen inp t = none) : wordOpen inp (t+1) = none := by
  simp [wordOpen, h]

theorem wordOpen_absorbing (inp : Nat → Nat → Option TV) (t n : Nat)
    (h : wordOpen inp t = none) : wordOpen inp (t+n) = none := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa [Nat.add_assoc] using wordOpen_none_succ inp (t+n) ih

/-- Failed optional state is absorbing even when future input would reset a
physical counter; this is the repository interpreter's explicitly scoped rule. -/
theorem wordContract_absorbing (w : Nat) (threshold : Int)
    (inp : Nat → Nat → Option TV) (t : Nat) (h : wordOpen inp t = none) :
    ∀ n, wordContract w threshold inp (t+n) = none := by
  intro n
  cases wordTerminal inp (t+n) <;> simp [wordContract, wordOpen_absorbing inp t n h, wordAnd, wordOr]

end Casper.Blocks.FrameLenChecker
