import CasperLean.Blocks.DecFirAsyncConfig

/-! The two Shift precisions are inherited. The Convert mode comes from the menu.
The relational operators compare the shifted sample at its actual binary point. -/

namespace CasperLean.DecFirAsync

open CasperLean.FirTapAsync CasperLean.FirColAsync

structure OutputConfig where
  width : Nat
  point : Int
  shift : Nat
  convLatency : Nat
  mode : Quantization
  deriving DecidableEq, Repr

structure OutputPolicies where
  realShiftPrecision : Precision
  imagShiftPrecision : Precision
  deriving DecidableEq, Repr

def usualOutputPolicies : OutputPolicies := ⟨.full, .full⟩

def outputFormat (c : OutputConfig) : WordFormat := ⟨c.width, c.point, true⟩

def shiftOutputSample (precision : Precision) (shift : Nat) (x : Fixed) : Fixed :=
  mul precision x ⟨powerTwo shift, 0⟩

def specShiftOutputSample (precision : Precision) (shift : Nat) (x : Fixed) : Fixed :=
  applyPrecision precision ⟨x.code * powerTwo shift, x.point⟩

theorem output_shift_contract (precision : Precision) (shift : Nat) (x : Fixed) :
    shiftOutputSample precision shift x = specShiftOutputSample precision shift x := by
  simp [shiftOutputSample, specShiftOutputSample, mul, mulExact]

def convertedOutputCode (c : OutputConfig)
    (precision : Precision) (x : Fixed) : Int :=
  (applyPrecision (.quantized (outputFormat c) c.mode .wrap)
    (shiftOutputSample precision c.shift x)).code

/-- An explicit pre-overflow integer equation, independent of the executable
`applyPrecision` call that implements the final converter. -/
def specOutputRoundedCode (c : OutputConfig)
    (precision : Precision) (x : Fixed) : Int :=
  let z := specShiftOutputSample precision c.shift x
  if z.point ≤ c.point then z.code * powerTwo (c.point - z.point).toNat
  else z.code / powerTwo (z.point - c.point).toNat +
    if roundUp c.mode z.code (powerTwo (z.point - c.point).toNat) then 1 else 0

def specConvertedOutputCode (c : OutputConfig)
    (precision : Precision) (x : Fixed) : Int :=
  (specOutputRoundedCode c precision x - (outputFormat c).lower) %
    (outputFormat c).modulus + (outputFormat c).lower

theorem output_rounding_equation (c : OutputConfig)
    (precision : Precision) (x : Fixed) :
    rescaleCode c.mode (shiftOutputSample precision c.shift x) c.point =
      specOutputRoundedCode c precision x := by
  rw [output_shift_contract]
  rfl

theorem output_conversion_contract (c : OutputConfig)
    (precision : Precision) (x : Fixed) :
    convertedOutputCode c precision x = specConvertedOutputCode c precision x := by
  simp only [convertedOutputCode, applyPrecision, overflowCode,
    outputFormat, specConvertedOutputCode]
  rw [output_rounding_equation]

theorem output_conversion_range (c : OutputConfig)
    (precision : Precision) (x : Fixed) :
    (outputFormat c).Contains (convertedOutputCode c precision x) :=
  (applyPrecision_range (outputFormat c) c.mode .wrap _).1

theorem output_rounding_error (c : OutputConfig)
    (precision : Precision) (x : Fixed)
    (h : c.point < (shiftOutputSample precision c.shift x).point) :
    let z := shiftOutputSample precision c.shift x;
    let d := powerTwo (z.point - c.point).toNat;
    -d < specOutputRoundedCode c precision x * d - z.code ∧
      specOutputRoundedCode c precision x * d - z.code < d := by
  rw [← output_rounding_equation]
  exact rescaleCode_down_error c.mode _ _ h

def limitExp (c : OutputConfig) : Int := c.width - c.point - 1

/-- Compare in units of the finer of the bound and the sample. -/
def scaledCode (c : OutputConfig) (x : Fixed) : Int :=
  x.code * powerTwo (-(limitExp c + x.point)).toNat

def limitCode (c : OutputConfig) (x : Fixed) : Int :=
  powerTwo (limitExp c + x.point).toNat

def compareSide (c : OutputConfig) (upper : Bool) (x : Fixed) : Bool :=
  if upper then decide (limitCode c x ≤ scaledCode c x)
  else decide (-limitCode c x > scaledCode c x)

def outputDetector (c : OutputConfig) (x : Fixed) : Bool :=
  compareSide c false x || compareSide c true x

theorem detector_range (c : OutputConfig) (x : Fixed) :
    outputDetector c x = false ↔
      -(2 : Int)^((c.width : Int) - c.point - 1 + x.point).toNat ≤
        x.code * (2 : Int)^(-((c.width : Int) - c.point - 1 + x.point)).toNat ∧
      x.code * (2 : Int)^(-((c.width : Int) - c.point - 1 + x.point)).toNat <
        (2 : Int)^((c.width : Int) - c.point - 1 + x.point).toNat := by
  change outputDetector c x = false ↔
    -limitCode c x ≤ scaledCode c x ∧ scaledCode c x < limitCode c x
  simp [outputDetector, compareSide]

structure OutputLaneInitial where
  code : Nat → Int
  flags : Bool → Nat → Bool

structure OutputInitial where
  realLane : OutputLaneInitial
  imagLane : OutputLaneInitial

def outputZeroInitial : OutputInitial :=
  ⟨⟨fun _ => 0, fun _ _ => false⟩, ⟨fun _ => 0, fun _ _ => false⟩⟩

def outputInitialCode (c : OutputConfig) (initial : OutputLaneInitial) : Nat → Int :=
  fun k => overflowCode .wrap (outputFormat c) (initial.code k)

def executeOutputCode (c : OutputConfig)
    (precision : Precision) (initial : OutputLaneInitial) (input : Nat → Fixed)
    (t : Nat) : Int :=
  pipeOut c.convLatency (outputInitialCode c initial) (fun _ => true)
    (fun n => convertedOutputCode c precision (input n)) t

def specOutputCode (c : OutputConfig)
    (precision : Precision) (initial : OutputLaneInitial) (input : Nat → Fixed)
    (t : Nat) : Int :=
  pipeSpec c.convLatency (outputInitialCode c initial) (fun _ => true)
    (fun n => specConvertedOutputCode c precision (input n)) t

theorem output_code_history_contract (c : OutputConfig)
    (precision : Precision) (initial : OutputLaneInitial) (input : Nat → Fixed)
    (t : Nat) :
    executeOutputCode c precision initial input t =
      specOutputCode c precision initial input t := by
  simp only [executeOutputCode, specOutputCode, pipeOut_contract,
    output_conversion_contract]

structure OutputValue where
  real : Fixed
  imag : Fixed
  packed : Nat
  packedWidth : Nat
  overflow : Bool
  deriving DecidableEq, Repr

def outputAssemble (c : OutputConfig) (realCode imagCode : Int) (overflow : Bool) : OutputValue :=
  let real : Fixed := ⟨realCode, c.point⟩
  let imag : Fixed := ⟨imagCode, c.point⟩
  ⟨real, imag, packBus c.width [encodeField (outputFormat c) real,
    encodeField (outputFormat c) imag], 2 * c.width, overflow⟩


def flagInput (c : OutputConfig) (pr : Precision) (input : Nat → Fixed)
    (upper : Bool) : Nat → Bool := fun n =>
  compareSide c upper (shiftOutputSample pr c.shift (input n))

theorem flag_equation (c : OutputConfig) (pr : Precision) (x : Nat → Fixed) (b : Bool) :
    flagInput c pr x b = fun n => compareSide c b (specShiftOutputSample pr c.shift (x n)) := by
  funext n
  rw [flagInput, output_shift_contract]

def executeFlags (c : OutputConfig) (pr : Precision) (init : OutputLaneInitial)
    (input : Nat → Fixed) (t : Nat) : Bool :=
  let bit := fun b => pipeOut c.convLatency (init.flags b) (fun _ => true) (flagInput c pr input b) t
  bit false || bit true

def specFlags (c : OutputConfig) (pr : Precision) (init : OutputLaneInitial)
    (input : Nat → Fixed) (t : Nat) : Bool :=
  let bit := fun b => pipeSpec c.convLatency (init.flags b) (fun _ => true)
    (fun n => compareSide c b (specShiftOutputSample pr c.shift (input n))) t
  bit false || bit true

def executeOutputLogical (c : OutputConfig) (p : OutputPolicies) (i : OutputInitial)
    (x : Nat → Pair) (t : Nat) : Bool :=
  executeFlags c p.realShiftPrecision i.realLane (fun u => (x u).real) t ||
    executeFlags c p.imagShiftPrecision i.imagLane (fun u => (x u).imag) t

def specOutputLogical (c : OutputConfig) (p : OutputPolicies) (i : OutputInitial)
    (x : Nat → Pair) (t : Nat) : Bool :=
  specFlags c p.realShiftPrecision i.realLane (fun u => (x u).real) t ||
    specFlags c p.imagShiftPrecision i.imagLane (fun u => (x u).imag) t

def executeOutput (c : OutputConfig) (p : OutputPolicies) (initial : OutputInitial)
    (input : Nat → Pair) (t : Nat) : OutputValue :=
  outputAssemble c
    (executeOutputCode c p.realShiftPrecision initial.realLane (fun k => (input k).real) t)
    (executeOutputCode c p.imagShiftPrecision initial.imagLane (fun k => (input k).imag) t)
    (executeOutputLogical c p initial input t)

def specOutput (c : OutputConfig) (p : OutputPolicies) (initial : OutputInitial)
    (input : Nat → Pair) (t : Nat) : OutputValue :=
  outputAssemble c
    (specOutputCode c p.realShiftPrecision initial.realLane (fun k => (input k).real) t)
    (specOutputCode c p.imagShiftPrecision initial.imagLane (fun k => (input k).imag) t)
    (specOutputLogical c p initial input t)

/-- Every clock and arbitrary startup contents; no enable, reset, output,
child-correctness, or refinement premise is assumed. -/
theorem output_stage_contract (c : OutputConfig) (p : OutputPolicies) (initial : OutputInitial)
    (input : Nat → Pair) (t : Nat) :
    executeOutput c p initial input t = specOutput c p initial input t := by
  simp only [executeOutput, specOutput, output_code_history_contract,
    executeOutputLogical, specOutputLogical, executeFlags, specFlags, pipeOut_contract,
    flag_equation]

theorem output_word_roundtrip (c : OutputConfig) (r i : Int) (overflow : Bool) :
    unpackBus c.width 2 (outputAssemble c r i overflow).packed =
      [encodeField (outputFormat c) ⟨r, c.point⟩,
       encodeField (outputFormat c) ⟨i, c.point⟩] := by
  have h := packed_bus_roundtrip c.width
      [encodeField (outputFormat c) ⟨r, c.point⟩,
       encodeField (outputFormat c) ⟨i, c.point⟩] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact encodeField_width _ _)
  simpa only [outputAssemble, List.length_cons, List.length_nil] using h

theorem output_word_width (c : OutputConfig) (r i : Int) (overflow : Bool) :
    (outputAssemble c r i overflow).packed < 2 ^ (2 * c.width) := by
  have h := packed_bus_width c.width
      [encodeField (outputFormat c) ⟨r, c.point⟩,
       encodeField (outputFormat c) ⟨i, c.point⟩] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact encodeField_width _ _)
  simpa [outputAssemble, Nat.mul_comm] using h

theorem output_pipeState_preserves (P : α → Prop) (initial : Nat → α)
    (input : Nat → α) (hi : ∀ k, P (initial k)) (hx : ∀ n, P (input n))
    (t k : Nat) : P (pipeState initial (fun _ => true) input t k) := by
  induction t generalizing k with
  | zero => exact hi k
  | succ t ih =>
      cases k with
      | zero => simpa [pipeState, pipeShift] using hx t
      | succ k => simpa [pipeState, pipeShift] using ih k

theorem output_pipe_preserves (P : α → Prop) (depth : Nat) (initial : Nat → α)
    (input : Nat → α) (hi : ∀ k, P (initial k)) (hx : ∀ n, P (input n))
    (t : Nat) : P (pipeOut depth initial (fun _ => true) input t) := by
  cases depth with
  | zero => exact hx t
  | succ d => exact output_pipeState_preserves P initial input hi hx t d

theorem output_code_range (c : OutputConfig) (precision : Precision)
    (initial : OutputLaneInitial) (input : Nat → Fixed) (t : Nat) :
    (outputFormat c).Contains (executeOutputCode c precision initial input t) := by
  apply output_pipe_preserves
  · intro k; exact overflowCode_range .wrap (outputFormat c) (initial.code k)
  · intro n; exact output_conversion_range c precision (input n)

theorem output_stage_widths (c : OutputConfig) (p : OutputPolicies) (initial : OutputInitial)
    (input : Nat → Pair) (t : Nat) :
    (outputFormat c).Contains (executeOutput c p initial input t).real.code ∧
    (outputFormat c).Contains (executeOutput c p initial input t).imag.code ∧
    (executeOutput c p initial input t).packed < 2 ^ (2 * c.width) := by
  dsimp only [executeOutput, outputAssemble]
  exact ⟨output_code_range c p.realShiftPrecision initial.realLane
      (fun k => (input k).real) t,
    output_code_range c p.imagShiftPrecision initial.imagLane
      (fun k => (input k).imag) t,
    output_word_width c
      (executeOutputCode c p.realShiftPrecision initial.realLane (fun k => (input k).real) t)
      (executeOutputCode c p.imagShiftPrecision initial.imagLane (fun k => (input k).imag) t)
      (executeOutputLogical c p initial input t)⟩

theorem output_pipe_delivery (depth : Nat) (initial : Nat → α) (input : Nat → α)
    (n : Nat) : pipeOut depth initial (fun _ => true) input (n + depth) = input n := by
  cases depth with
  | zero => rfl
  | succ d => simpa [Nat.add_assoc] using pipeOut_always_delivery d initial input n

theorem output_data_delivery (c : OutputConfig) (p : OutputPolicies) (initial : OutputInitial)
    (input : Nat → Pair) (n : Nat) :
    (executeOutput c p initial input (n + c.convLatency)).real =
      ⟨specConvertedOutputCode c p.realShiftPrecision (input n).real, c.point⟩ ∧
    (executeOutput c p initial input (n + c.convLatency)).imag =
      ⟨specConvertedOutputCode c p.imagShiftPrecision (input n).imag, c.point⟩ := by
  simp [executeOutput, outputAssemble, executeOutputCode, output_pipe_delivery,
    output_conversion_contract]

theorem output_flag_delivery (c : OutputConfig) (p : OutputPolicies) (initial : OutputInitial)
    (input : Nat → Pair) (n : Nat) :
    (executeOutput c p initial input (n + c.convLatency)).overflow =
      (outputDetector c (shiftOutputSample p.realShiftPrecision c.shift (input n).real) ||
       outputDetector c (shiftOutputSample p.imagShiftPrecision c.shift (input n).imag)) := by
  simp only [executeOutput, outputAssemble, executeOutputLogical, executeFlags, flagInput,
    output_pipe_delivery, outputDetector]

theorem output_stage_prefix (c : OutputConfig) (p : OutputPolicies) (initial : OutputInitial)
    (input input' : Nat → Pair) (t : Nat) (h : ∀ n, n ≤ t → input n = input' n) :
    executeOutput c p initial input t = executeOutput c p initial input' t := by
  unfold executeOutput executeOutputCode executeOutputLogical executeFlags flagInput
  simp only
  congr 1
  · apply pipeOut_prefix (he := fun _ _ => rfl)
    intro n hn; rw [h n hn]
  · apply pipeOut_prefix (he := fun _ _ => rfl)
    intro n hn; rw [h n hn]
  · congr 2 <;> apply pipeOut_prefix <;> first | exact fun _ _ => rfl | (intro n hn; rw [h n hn])

structure OutputLaneState where
  code : PipeState Int
  flags : Bool → PipeState Bool

abbrev OutputState := OutputLaneState × OutputLaneState

def laneState (c : OutputConfig) (pr : Precision) (i : OutputLaneInitial)
    (x : Nat → Fixed) (t : Nat) : OutputLaneState :=
  ⟨pipeState (outputInitialCode c i) (fun _ => true) (fun n => convertedOutputCode c pr (x n)) t,
   fun b => pipeState (i.flags b) (fun _ => true) (flagInput c pr x b) t⟩

def specLaneState (c : OutputConfig) (pr : Precision) (i : OutputLaneInitial)
    (x : Nat → Fixed) (t : Nat) : OutputLaneState :=
  let h := serviceHistory (fun _ => true) t
  ⟨historyRead (outputInitialCode c i) (fun n => specConvertedOutputCode c pr (x n)) h,
   fun b => historyRead (i.flags b) (fun n => compareSide c b (specShiftOutputSample pr c.shift (x n))) h⟩

def executeOutputState (c : OutputConfig) (p : OutputPolicies) (i : OutputInitial)
    (x : Nat → Pair) (t : Nat) : OutputState :=
  (laneState c p.realShiftPrecision i.realLane (fun n => (x n).real) t,
   laneState c p.imagShiftPrecision i.imagLane (fun n => (x n).imag) t)

def specOutputState (c : OutputConfig) (p : OutputPolicies) (i : OutputInitial)
    (x : Nat → Pair) (t : Nat) : OutputState :=
  (specLaneState c p.realShiftPrecision i.realLane (fun n => (x n).real) t,
   specLaneState c p.imagShiftPrecision i.imagLane (fun n => (x n).imag) t)

theorem output_state_contract (c : OutputConfig) (p : OutputPolicies) (i : OutputInitial)
    (x : Nat → Pair) (t : Nat) :
    executeOutputState c p i x t = specOutputState c p i x t := by
  have ps {α : Type} (init : PipeState α) (u : Nat → α) :
      pipeState init (fun _ => true) u t = historyRead init u (serviceHistory (fun _ => true) t) :=
    funext (pipeState_contract _ _ _ _)
  simp only [executeOutputState, specOutputState, laneState, specLaneState, ps,
    flag_equation, output_conversion_contract]

theorem signed_boundaries :
    let c : OutputConfig := ⟨3, 0, 0, 0, .nearestAway⟩
    outputDetector c ⟨-4,0⟩ = false ∧ outputDetector c ⟨4,0⟩ = true ∧
    outputDetector c ⟨-9,1⟩ = true ∧ outputDetector c ⟨7,1⟩ = false ∧
    convertedOutputCode c .full ⟨7,1⟩ = -4 ∧
    convertedOutputCode {c with mode := .truncate} .full ⟨7,1⟩ = 3 ∧
    convertedOutputCode {c with mode := .nearestEven} .full ⟨5,1⟩ = 2 ∧
    convertedOutputCode c .full ⟨5,1⟩ = 3 ∧
    outputDetector {c with point := 5} ⟨1,3⟩ = true ∧
    outputDetector {c with point := 5} ⟨-1,3⟩ = false := by decide

end CasperLean.DecFirAsync
