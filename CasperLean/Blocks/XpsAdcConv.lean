import Std

/-!
The static seven-node circuit of xps_library/ADCs/conv, SID 258:259.
The positive resolved widths are inputPred + 1 and outputPred + 1.
Zero-width and oversized low slices have explicit mathematical semantics here;
their admission by System Generator is an external correspondence boundary.
-/

namespace CasperLean.XpsAdcConv

structure Config where
  inputPred : Nat
  outputPred : Nat
  deriving DecidableEq

def Input (c : Config) := Fin (2 ^ (c.inputPred + 1))

structure Word where
  raw : Nat
  width : Nat
  signed : Bool
  binPoint : Nat
  deriving DecidableEq

inductive Node where
  | input
  | sliceHi
  | inverter
  | sliceLo
  | concat
  | reinterpret
  | output
  deriving DecidableEq

def nodes : List Node :=
  [.input, .sliceHi, .inverter, .sliceLo, .concat, .reinterpret, .output]

def arity : Node → Nat
  | .input => 0
  | .concat => 2
  | _ => 1

def source : Node → Nat → Option Node
  | .sliceHi, 1 => some .input
  | .inverter, 1 => some .sliceHi
  | .sliceLo, 1 => some .input
  | .concat, 1 => some .inverter
  | .concat, 2 => some .sliceLo
  | .reinterpret, 1 => some .concat
  | .output, 1 => some .reinterpret
  | _, _ => none

def zeroWord : Word := ⟨0, 0, false, 0⟩

def inputWord (c : Config) (u : Input c) : Word :=
  ⟨u.val, c.inputPred + 1, false, 0⟩

def msb (v : Word) : Word :=
  ⟨if v.raw < 2 ^ (v.width - 1) then 0 else 1, 1, false, 0⟩

def lowSlice (bits : Nat) (v : Word) : Word :=
  ⟨v.raw % 2 ^ bits, bits, false, 0⟩

def invert1 (v : Word) : Word :=
  ⟨1 - v.raw, 1, false, 0⟩

def concat (hi lo : Word) : Word :=
  ⟨hi.raw * 2 ^ lo.width + lo.raw, hi.width + lo.width, false, 0⟩

def reinterpret (binPoint : Nat) (v : Word) : Word :=
  ⟨v.raw, v.width, true, binPoint⟩

def eval (c : Config) (u : Input c) : Nat → Node → Word
  | 0, _ => zeroWord
  | fuel + 1, node =>
    let read (port : Nat) : Word :=
      match source node port with
      | none => zeroWord
      | some previous => eval c u fuel previous
    match node with
    | .input => inputWord c u
    | .sliceHi => msb (read 1)
    | .inverter => invert1 (read 1)
    | .sliceLo => lowSlice c.outputPred (read 1)
    | .concat => concat (read 1) (read 2)
    | .reinterpret => reinterpret c.outputPred (read 1)
    | .output => read 1

def run (c : Config) (u : Input c) : Word := eval c u 6 .output

def inputHalf (c : Config) : Nat := 2 ^ c.inputPred

def outputHalf (c : Config) : Nat := 2 ^ c.outputPred

def signedNumerator (v : Word) : Int :=
  if v.signed then
    if v.raw < 2 ^ (v.width - 1) then Int.ofNat v.raw
    else Int.ofNat v.raw - Int.ofNat (2 ^ v.width)
  else Int.ofNat v.raw

/- The public specification is arithmetic and does not call the circuit,
   its interpreter, or any of the represented primitive operations. -/
def publicSpec (c : Config) (u : Input c) : Word :=
  ⟨if u.val < inputHalf c then outputHalf c + u.val % outputHalf c
      else u.val % outputHalf c,
    c.outputPred + 1, true, c.outputPred⟩

def publicNumerator (c : Config) (u : Input c) : Int :=
  Int.ofNat (u.val % outputHalf c) -
    (if u.val < inputHalf c then Int.ofNat (outputHalf c) else 0)

/- These classify raw integer widths. They are not vendor rejection codes,
   and their order does not assert any vendor validation priority. -/
inductive RawWidthClass where
  | bothNonpositive
  | inputNonpositive
  | outputNonpositive
  | bothPositive
  deriving DecidableEq

def classifyWidths (inputWidth outputWidth : Int) : RawWidthClass :=
  if inputWidth ≤ 0 then
    if outputWidth ≤ 0 then .bothNonpositive else .inputNonpositive
  else if outputWidth ≤ 0 then .outputNonpositive else .bothPositive

theorem source_graph_contract :
    nodes.length = 7 ∧
    arity .input = 0 ∧ arity .concat = 2 ∧
    source .sliceHi 1 = some .input ∧
    source .inverter 1 = some .sliceHi ∧
    source .sliceLo 1 = some .input ∧
    source .concat 1 = some .inverter ∧
    source .concat 2 = some .sliceLo ∧
    source .reinterpret 1 = some .concat ∧
    source .output 1 = some .reinterpret := by
  decide

theorem no_zero_port (node : Node) : source node 0 = none := by
  cases node <;> rfl

theorem run_eq_composed (c : Config) (u : Input c) :
    run c u = reinterpret c.outputPred
      (concat (invert1 (msb (inputWord c u)))
        (lowSlice c.outputPred (inputWord c u))) := by
  rfl

theorem input_evaluation (c : Config) (u : Input c) (fuel : Nat) :
    eval c u (fuel + 1) .input = inputWord c u := by
  rfl

theorem graph_node_values (c : Config) (u : Input c) :
    eval c u 6 .input = inputWord c u ∧
    eval c u 6 .sliceHi = msb (inputWord c u) ∧
    eval c u 6 .inverter = invert1 (msb (inputWord c u)) ∧
    eval c u 6 .sliceLo = lowSlice c.outputPred (inputWord c u) ∧
    eval c u 6 .concat = concat (invert1 (msb (inputWord c u)))
      (lowSlice c.outputPred (inputWord c u)) ∧
    eval c u 6 .reinterpret = reinterpret c.outputPred
      (concat (invert1 (msb (inputWord c u)))
        (lowSlice c.outputPred (inputWord c u))) ∧
    eval c u 6 .output = run c u := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fuel_extension (c : Config) (u : Input c) (extra : Nat) :
    eval c u (extra + 6) .output = run c u := by
  rfl

theorem raw_classification_complete (inputWidth outputWidth : Int) :
    (inputWidth ≤ 0 ∧ outputWidth ≤ 0 ∧
      classifyWidths inputWidth outputWidth = .bothNonpositive) ∨
    (inputWidth ≤ 0 ∧ 0 < outputWidth ∧
      classifyWidths inputWidth outputWidth = .inputNonpositive) ∨
    (0 < inputWidth ∧ outputWidth ≤ 0 ∧
      classifyWidths inputWidth outputWidth = .outputNonpositive) ∨
    (0 < inputWidth ∧ 0 < outputWidth ∧
      classifyWidths inputWidth outputWidth = .bothPositive) := by
  by_cases hi : inputWidth ≤ 0 <;> by_cases ho : outputWidth ≤ 0 <;>
    simp [classifyWidths, hi, ho] <;> omega

theorem positive_widths_represented (inputWidth outputWidth : Int)
    (hi : 0 < inputWidth) (ho : 0 < outputWidth) :
    ∃ c : Config, Int.ofNat (c.inputPred + 1) = inputWidth ∧
      Int.ofNat (c.outputPred + 1) = outputWidth := by
  cases inputWidth with
  | ofNat iw =>
    cases outputWidth with
    | ofNat ow =>
      cases iw with
      | zero => simp at hi
      | succ ip =>
        cases ow with
        | zero => simp at ho
        | succ op => exact ⟨⟨ip, op⟩, rfl, rfl⟩
    | negSucc ow => omega
  | negSucc iw => omega

theorem configuration_partition (c : Config) :
    c.outputPred = 0 ∨
    (0 < c.outputPred ∧ c.outputPred < c.inputPred) ∨
    (0 < c.outputPred ∧ c.outputPred = c.inputPred) ∨
    c.outputPred = c.inputPred + 1 ∨
    c.inputPred + 1 < c.outputPred := by
  omega

end CasperLean.XpsAdcConv
