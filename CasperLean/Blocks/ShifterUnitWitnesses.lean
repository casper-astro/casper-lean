/- Productive parameterized histories and distinguishing boundary/control witnesses.
All checks are Lean proofs; no native_decide or trusted test oracle is used. -/
import CasperLean.Blocks.ShifterUnitContract

namespace Casper.Blocks.ShifterUnit
open Casper.HW

def word (width bits : ℕ) : TV := ⟨{w := width},bits⟩
def control (b : Bool) : TV := ⟨{w := 1,bool := true},if b then 1 else 0⟩

/-- Present unsigned histories with valid slice ranges for every width/offset.
Raw-word numerical fit is a separate premise; the helper does not truncate prev. -/
def wordInputs (width offset : ℕ) (sel en : ℕ → Bool)
    (prev pin : ℕ → ℕ) (T : ℕ) : Array (Array (Option TV)) :=
  #[samplePrefix (fun t => some (control (sel t))) (T+1),
    samplePrefix (fun t => some (word width (prev t))) (T+1),
    samplePrefix (fun t => some (word (width+offset) (pin t * 2^offset))) (T+1),
    samplePrefix (fun t => some (control (en t))) (T+1)]

theorem wordInputs_ready (width offset : ℕ) (sel en : ℕ → Bool)
    (prev pin : ℕ → ℕ) (T t : ℕ) (ht : t ≤ T) :
    InputReady width offset (wordInputs width offset sel en prev pin T) t := by
  refine ⟨control (sel t),word width (prev t),
    word (width+offset) (pin t * 2^offset),control (en t),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [raw,wordInputs,samplePrefix,word,control,
    show t < T+1 by omega,add_comm]
  all_goals cases sel t <;> simp

theorem wordInputs_selected (width offset : ℕ) (sel en : ℕ → Bool)
    (prev pin : ℕ → ℕ) (T t : ℕ) (ht : t ≤ T) (hp : pin t < 2^width) :
    selectedSample width offset (wordInputs width offset sel en prev pin T) t =
      some (word width (if sel t then pin t else prev t)) := by
  have hb : (0:ℤ) ≤ (offset:ℤ) ∧ (offset:ℤ)+(width:ℤ) ≤ (width+offset:ℕ) := by omega
  have hpow : 0 < (2:ℕ)^offset := by positivity
  cases hs : sel t <;>
    simp [selectedSample,slicedSample,raw,wordInputs,samplePrefix,show t < T+1 by omega,
      control,word,sliceValue,slicePayload,hb,selectValue,promote,hs,
      Nat.mul_div_cancel _ hpow,Nat.mod_eq_of_lt hp,add_comm]

/-- Every positive word width and nonnegative offset has a nonzero legal capture.
The enable at observation clock 1 is false, exposing wrong enabled-event latency. -/
theorem positive_width_nonzero_delivery (width offset : ℕ) (hw : 0 < width) :
    let ins := wordInputs width offset (fun _ => true) (fun t => t == 0)
      (fun _ => 0) (fun _ => 1) 1
    (((drawing width offset).run ins 1)[0]?.bind (·[1]?)).getD none =
      some (word width 1) := by
  intro ins
  have hp : (1:ℕ) < 2^width := by exact one_lt_pow₀ (by decide) (by omega)
  rw [capture_delivery width offset ins 1 0 (by omega)]
  · exact wordInputs_selected width offset _ _ _ _ 1 0 (by omega) hp
  · intro j hj
    exact wordInputs_ready width offset _ _ _ _ 1 j (by omega)
  · simp [ins,wordInputs,raw,samplePrefix,control,asserted]

/-- Any enable history with arbitrarily late assertions has arbitrarily late,
distinct nonzero captures in compatible finite executions of every positive
width and nonnegative offset. Fairness concerns the input enable alone. -/
theorem positive_width_unbounded_delivery (width offset : ℕ) (hw : 0 < width)
    (en : ℕ → Bool) (fair : ∀ n, ∃ t, n ≤ t ∧ en t = true) :
    ∀ n, ∃ t, n ≤ t ∧ lastEnabled en (t+1) = some t ∧
      let ins := wordInputs width offset (fun _ => true) en
        (fun _ => 0) (fun _ => 1) (t+1)
      (((drawing width offset).run ins (t+1))[0]?.bind (·[t+1]?)).getD none =
        some (word width 1) := by
  intro n
  obtain ⟨t,ht,he⟩ := fair n
  refine ⟨t,ht,?_,?_⟩
  · simp [lastEnabled,he]
  · intro ins
    have hp : (1:ℕ) < 2^width := one_lt_pow₀ (by decide) (by omega)
    rw [capture_delivery width offset ins (t+1) t (by omega)]
    · exact wordInputs_selected width offset _ _ _ _ (t+1) t (by omega) hp
    · intro j hj
      exact wordInputs_ready width offset _ _ _ _ (t+1) j (by omega)
    · simp [ins,wordInputs,raw,samplePrefix,control,asserted,he,
        show t < t+1+1 by omega]

theorem boundary_slice_one : sliceValue 1 7 (word 8 128) = some (word 1 1) := by decide
theorem boundary_slice_zero : sliceValue 0 8 (word 8 255) = some (word 0 0) := by decide
theorem boundary_zero_outside : sliceValue 0 9 (word 8 255) = none := by decide
theorem boundary_negative_offset : sliceValue 4 (-1) (word 8 255) = none := by decide
theorem boundary_oversize_slice : sliceValue 5 4 (word 8 255) = none := by decide
theorem boundary_selector_two : selectValue (word 2 2) (word 4 9) (word 4 3) = none := by decide
theorem boundary_selector_fractional :
    selectValue ⟨{w:=1,bp:=1},1⟩ (word 4 9) (word 4 3) = none := by decide

theorem signed_previous :
    selectValue (control false) ⟨{w:=4,arith:=.signed},15⟩ (word 4 3) =
      some ⟨{w:=5,arith:=.signed},31⟩ := by decide
theorem fractional_previous :
    selectValue (control false) ⟨{w:=4,arith:=.signed,bp:=2},15⟩ (word 4 3) =
      some ⟨{w:=7,arith:=.signed,bp:=2},127⟩ := by decide
theorem fractional_parallel :
    selectValue (control true) ⟨{w:=4,arith:=.signed,bp:=2},15⟩ (word 4 3) =
      some ⟨{w:=7,arith:=.signed,bp:=2},12⟩ := by decide
theorem negative_binary_point :
    selectValue (control false) ⟨{w:=4,arith:=.signed,bp:= -2},15⟩ (word 4 3) =
      some ⟨{w:=6,arith:=.signed},60⟩ := by decide
theorem slice_ignores_input_numeric_format :
    sliceValue 4 0 ⟨{w:=8,arith:=.signed,bp:=3},165⟩ = some (word 4 5) := by decide
theorem same_type_malformed_passthrough :
    selectValue (control false) (word 4 99) (word 4 3) = some (word 4 99) := by decide

/-- A signed Boolean-tagged word is represented by the raw model, but cannot
satisfy an unconditional numerical-preservation claim. Its input decoder treats
the bits as unsigned; the unequal-format mux produces an ordinary signed type. -/
theorem signed_boolean_numeric_obstruction :
    let prev : TV := ⟨{w:=2,arith:=.signed,bool:=true},3⟩
    let out : TV := ⟨{w:=2,arith:=.signed},3⟩
    selectValue (control false) prev (word 1 0) = some out ∧
      prev.val = 3 ∧ out.val = -1 := by decide

/-- Equal payloads cannot erase distinct capture times in the identity contract. -/
theorem equal_payload_distinct_events :
    let en := fun _ : ℕ => true
    let data := fun _ : ℕ => some (word 4 7)
    let ctl := fun _ : ℕ => some (control true)
    historySpec data ctl 1 = historySpec data ctl 2 ∧
    lastEnabled en 1 = some 0 ∧ lastEnabled en 2 = some 1 ∧ (0:ℕ) ≠ 1 := by decide

/-- Equal payloads on prev and pin cannot erase which public port and clock
contributed: selector0 at capture0 and selector1 at capture1 remain distinct. -/
theorem equal_payload_distinct_sources :
    let ins := wordInputs 4 0 (fun t => t == 1) (fun _ => true)
      (fun _ => 7) (fun _ => 7) 2
    (drawing 4 0).run ins 2 =
      #[#[some (word 4 0),some (word 4 7),some (word 4 7)]] ∧
      (raw ins 0 0).map (·.bits) = some 0 ∧
      (raw ins 0 1).map (·.bits) = some 1 ∧
      lastEnabled (fun j => asserted (raw ins 3 j)) 1 = some 0 ∧
      lastEnabled (fun j => asserted (raw ins 3 j)) 2 = some 1 := by
  dsimp only
  rw [run_eq_contract]
  decide +kernel

theorem simultaneous_selection_and_enable :
    let ins := wordInputs 4 0 (fun t => t == 1) (fun _ => true)
      (fun _ => 9) (fun _ => 3) 2
    (drawing 4 0).run ins 2 =
      #[#[some (word 4 0),some (word 4 9),some (word 4 3)]] := by
  dsimp only
  rw [run_eq_contract]
  decide +kernel

theorem stalled_capture_is_visible :
    let ins := wordInputs 4 0 (fun _ => true) (fun t => t == 0)
      (fun _ => 9) (fun t => if t = 0 then 3 else 5) 3
    (drawing 4 0).run ins 3 =
      #[#[some (word 4 0),some (word 4 3),some (word 4 3),some (word 4 3)]] := by
  dsimp only
  rw [run_eq_contract]
  decide +kernel

/-- Signed fractional promotion is captured by the actual register and held on a stall. -/
theorem signed_fractional_capture :
    let ins : Array (Array (Option TV)) :=
      #[#[some (control false),some (control true),some (control false)],
        #[some ⟨{w:=4,arith:=.signed,bp:=1},13⟩,
          some ⟨{w:=4,arith:=.signed,bp:=1},13⟩,
          some ⟨{w:=4,arith:=.signed,bp:=1},13⟩],
        #[some (word 3 5),some (word 3 5),some (word 3 5)],
        #[some (control true),some (control false),some (control true)]]
    (drawing 3 0).run ins 2 =
      #[#[some ⟨{w:=5,arith:=.signed,bp:=1},0⟩,
        some ⟨{w:=5,arith:=.signed,bp:=1},29⟩,
        some ⟨{w:=5,arith:=.signed,bp:=1},29⟩]] := by
  dsimp only
  rw [run_eq_contract]
  decide +kernel

/-- A zero-width represented circuit still has a register and one public output. -/
theorem zero_width_runner :
    let ins := wordInputs 0 0 (fun _ => true) (fun _ => true)
      (fun _ => 0) (fun _ => 0) 1
    (drawing 0 0).run ins 1 = #[#[some (word 0 0),some (word 0 0)]] := by
  dsimp only
  rw [run_eq_contract]
  decide +kernel

/-- Width zero describes the Slice, not a forced register format: a signed
previous input still requests the full-precision union's extra sign position. -/
theorem zero_width_signed_runner :
    let ins : Array (Array (Option TV)) :=
      #[#[some (control false),some (control false)],
        #[some ⟨{w:=0,arith:=.signed},0⟩,some ⟨{w:=0,arith:=.signed},0⟩],
        #[some (word 0 0),some (word 0 0)],
        #[some (control true),some (control true)]]
    (drawing 0 0).run ins 1 =
      #[#[some ⟨{w:=1,arith:=.signed},0⟩,some ⟨{w:=1,arith:=.signed},0⟩]] := by
  dsimp only
  rw [run_eq_contract]
  decide +kernel

/-- Even with a zero-width Slice, the inherited previous-stage input can
carry a nonzero word through the same actual register path. -/
theorem zero_width_previous_delivery :
    let ins : Array (Array (Option TV)) :=
      #[#[some (control false),some (control false)],
        #[some (word 4 9),some (word 4 9)],
        #[some (word 0 0),some (word 0 0)],
        #[some (control true),some (control true)]]
    (drawing 0 0).run ins 1 = #[#[some (word 4 0),some (word 4 9)]] := by
  dsimp only
  rw [run_eq_contract]
  decide +kernel

theorem missing_unselected_pin_poison :
    let ins : Array (Array (Option TV)) :=
      #[#[some (control false),some (control false),some (control false)],
        #[some (word 4 9),some (word 4 9),some (word 4 9)],
        #[some (word 4 3),none,some (word 4 3)],
        #[some (control true),some (control false),some (control true)]]
    (drawing 4 0).run ins 2 = #[#[some (word 4 0),some (word 4 9),none]] := by
  dsimp only
  rw [run_eq_contract]
  decide +kernel

theorem absent_startup_never_recovers :
    historySpec (fun t => if t = 0 then none else some (word 4 7))
      (fun _ => some (control true)) 2 = none := by decide

/-- Startup infers its type from data without reading enable. The missing
enable poisons the following state, even when enable subsequently recovers. -/
theorem missing_enable_startup :
    let ins : Array (Array (Option TV)) :=
      #[#[some (control false),some (control false)],
        #[some (word 4 9),some (word 4 9)],
        #[some (word 4 3),some (word 4 3)],
        #[none,some (control true)]]
    (drawing 4 0).run ins 1 = #[#[some (word 4 0),none]] := by
  dsimp only
  rw [run_eq_contract]
  decide +kernel

theorem non_boolean_enable_parity :
    historySpec (fun _ => some (word 4 7)) (fun _ => some (word 8 3)) 1 = some (word 4 7) ∧
    historySpec (fun _ => some (word 4 7)) (fun _ => some (word 8 2)) 1 = some (word 4 0) := by decide

end Casper.Blocks.ShifterUnit
