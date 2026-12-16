import CasperLean.Blocks.ConvProofs
import CasperLean.Blocks.ConvArithmetic

namespace Casper.Blocks.Conv
open Casper.HW

/-- Public output lookup, using the repository's optional-value convention. -/
def outputAt (outs : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  (outs[0]?.bind (·[t]?)).getD none

/-- Exactly one stream of T+1 samples is returned, including absent/error slots. -/
theorem output_shape (ins : Array (Array (Option TV))) (T : ℕ) :
    (run ins T).size = 1 ∧ ((run ins T)[0]?.getD #[]).size = T+1 := by
  simp [run_contract, trace]

/-- All clocks are classified, including requests beyond the returned prefix. -/
theorem run_lookup (ins : Array (Array (Option TV))) (T t : ℕ) :
    outputAt (run ins T) t = if t ≤ T then sample (inputAt ins t) else none := by
  rw [run_contract]
  by_cases ht : t ≤ T <;> simp [outputAt,trace,ht,show (t < T+1) ↔ t ≤ T by omega]

/-- Zero-latency delivery at every cycle, including cycle zero. -/
theorem run_sample (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    outputAt (run ins T) t = sample (inputAt ins t) := by
  simp [run_lookup, ht]

/-- Principal output/progress clause: every current present sufficiently wide
input produces the exact canonical signed Q1.7 word at the same clock. -/
theorem run_delivers (ins : Array (Array (Option TV))) (T t : ℕ) (v : TV)
    (ht : t ≤ T) (hx : inputAt ins t = some v) (hw : 7 ≤ v.ty.w) :
    outputAt (run ins T) t = some (word v) ∧
    (word v).ty = outputTy ∧ (word v).bits < 256 ∧
    (word v).val = ((v.bits % 128 : ℕ) : ℤ) - 128 * (1 - highBit v : ℕ) := by
  refine ⟨?_,word_ty v,word_bits_lt v,word_val v⟩
  simp [run_sample ins T t ht, hx, sample, hw]

/-- Principal source-intended numerical clause against the actual runner.
Only the current input event is assumed; no premise mentions an output. -/
theorem run_intended (ins : Array (Array (Option TV))) (T t : ℕ) (v : TV)
    (ht : t ≤ T) (hx : inputAt ins t = some v) (hv : Intended v) :
    ∃ y, outputAt (run ins T) t = some y ∧ y.ty = outputTy ∧
      y.bits < 256 ∧ y.val = (v.bits : ℤ) - 128 ∧
      decode y = ((v.bits : ℚ) - 128) / 128 := by
  refine ⟨word v, ?_,word_ty v,word_bits_lt v,
    intended_word_val v hv,intended_word_decode v hv⟩
  exact (run_delivers ins T t v ht hx (by rw [intended_width v hv]; decide)).1

/-- Exact presence equivalence rules out spurious outputs and withheld legal
inputs. Optional absence is not a physical ready/valid or error signal. -/
theorem run_presence (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (outputAt (run ins T) t).isSome = true ↔
      ∃ v, inputAt ins t = some v ∧ 7 ≤ v.ty.w := by
  rw [run_sample ins T t ht]
  cases hx : inputAt ins t with
  | none => simp [sample]
  | some v => by_cases hw : 7 ≤ v.ty.w <;> simp [sample,hw]

/-- Exhaustive error/absence partition, including widths zero through six. -/
theorem run_absence (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    outputAt (run ins T) t = none ↔ inputAt ins t = none ∨
      ∃ v, inputAt ins t = some v ∧ v.ty.w < 7 := by
  rw [run_sample ins T t ht]
  cases hx : inputAt ins t with
  | none => simp [sample]
  | some v => by_cases hw : 7 ≤ v.ty.w <;> simp [sample,hw] <;> omega

/-- Same-sample dependence for arbitrary histories, horizons and clock indices.
Thus startup, restart prefixes and changes to other samples cannot add state. -/
theorem same_sample (ins ins' : Array (Array (Option TV))) (T T' t t' : ℕ)
    (ht : t ≤ T) (ht' : t' ≤ T') (hx : inputAt ins t = inputAt ins' t') :
    outputAt (run ins T) t = outputAt (run ins' T') t' := by
  rw [run_sample ins T t ht,run_sample ins' T' t' ht',hx]

/-- Every finite prefix of an arbitrary infinite history has the same
pointwise semantics, uniformly for unbounded clock indices. -/
theorem history (h : ℕ → Option TV) (T t : ℕ) (ht : t ≤ T) :
    outputAt (run #[(List.range (T+1)).toArray.map h] T) t = sample (h t) := by
  rw [run_sample _ T t ht]
  simp [inputAt,show t < T+1 by omega]

theorem prefix_consistent (ins : Array (Array (Option TV))) (T U t : ℕ)
    (ht : t ≤ T) (hTU : T ≤ U) :
    outputAt (run ins T) t = outputAt (run ins U) t :=
  same_sample ins ins T U t t ht (by omega) rfl

/-- Admitted input events retain their original natural clock identities. -/
def admittedEvents (ins : Array (Array (Option TV))) (T : ℕ) : List (ℕ × TV) :=
  (List.range (T+1)).filterMap fun t => do
    let v ← inputAt ins t
    if 7 ≤ v.ty.w then some (t,v) else none

/-- Delivered events are read from the actual output; the tag is the output
clock, so equality of payloads cannot collapse distinct occurrences. -/
def deliveredEvents (outs : Array (Array (Option TV))) (T : ℕ) : List (ℕ × TV) :=
  (List.range (T+1)).filterMap fun t => (outputAt outs t).map (t,·)

/-- Principal identity/order contract: the complete ordered event list is a
one-for-one recoding of admitted events, preserving every clock identity. -/
theorem run_events (ins : Array (Array (Option TV))) (T : ℕ) :
    deliveredEvents (run ins T) T =
      (admittedEvents ins T).map (fun e => (e.1,word e.2)) := by
  unfold deliveredEvents admittedEvents
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro t ht
  have ht' : t ≤ T := by have := List.mem_range.mp ht; omega
  rw [run_sample ins T t ht']
  cases hx : inputAt ins t with
  | none => rfl
  | some v => by_cases hw : 7 ≤ v.ty.w <;> simp [sample,hw]

/-- No event is lost or duplicated, even when all payloads are equal. -/
theorem event_count (ins : Array (Array (Option TV))) (T : ℕ) :
    (deliveredEvents (run ins T) T).length = (admittedEvents ins T).length := by
  rw [run_events,List.length_map]

/-- The ordered list of source/output clock tags is exactly equal. -/
theorem event_order (ins : Array (Array (Option TV))) (T : ℕ) :
    (deliveredEvents (run ins T) T).map Prod.fst = (admittedEvents ins T).map Prod.fst := by
  simp [run_events,List.map_map,Function.comp_def]

/-- Every admissible width has a legal productive infinite history, delivering
a nonzero result immediately and at every arbitrary later clock. -/
theorem productive_history (w T t : ℕ) (hw : 7 ≤ w) (ht : t ≤ T) :
    outputAt (run #[(List.range (T+1)).toArray.map
      (fun _ => some (⟨{w := w},0⟩ : TV))] T) t = some ⟨outputTy,128⟩ := by
  rw [history _ T t ht]
  exact (productive_each_width w hw).1

/-- A present/absent/present trace distinguishes polarity, unintended delay,
state hold and reordering; only the same clock's input may contribute. -/
theorem boundary_trace :
    run #[#[some ⟨{w := 8},0⟩,none,some ⟨{w := 8},255⟩]] 2 =
      #[#[some ⟨outputTy,128⟩,none,some ⟨outputTy,127⟩]] := by
  rw [run_contract]
  norm_num [trace,inputAt,sample,word,highBit,outputTy,List.range_succ]

/-- Model errors do not retain a previous successful value. Width seven is
accepted, width six fails, and the next width-eight input succeeds immediately. -/
theorem width_boundary_trace :
    run #[#[some ⟨{w := 7},64⟩,some ⟨{w := 6},63⟩,
      some ⟨{w := 8},128⟩]] 2 =
      #[#[some ⟨outputTy,64⟩,none,some ⟨outputTy,0⟩]] := by
  rw [run_contract]
  norm_num [trace,inputAt,sample,word,highBit,outputTy,List.range_succ]

/-- Empty input arrays are fully defined and do not manufacture output events. -/
theorem empty_input (T : ℕ) :
    run #[] T = #[(List.range (T+1)).toArray.map (fun _ => none)] := by
  simp [run_contract,trace,inputAt,sample]

end Casper.Blocks.Conv
