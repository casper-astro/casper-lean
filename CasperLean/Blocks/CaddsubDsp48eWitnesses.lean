/- Distinguishing numeric and boundary witnesses for caddsub_dsp48e.
All closed examples use kernel reduction (`decide`), never an external evaluator.
The generic configuration, arithmetic and history theorems establish coverage;
these examples expose plausible wrong sign, rounding, lane, or precision models. -/
import CasperLean.Blocks.CaddsubDsp48eContract
import CasperLean.Blocks.CaddsubDsp48eFrontend

namespace Casper.CaddsubDsp48e

open Casper.HW

private instance instDecidableSupported (p : Params) : Decidable (Supported p) :=
  by unfold Supported SourceValid InputsValid ManualValid; infer_instance

def witnessSignedWord (width : Nat) (bp : Int) (bits : Nat) : TV :=
  ⟨{ w := width, arith := .signed, bp := bp }, bits⟩

def witnessUnsignedWord (width : Nat) (bp : Int) (bits : Nat) : TV :=
  ⟨{ w := width, arith := .unsigned, bp := bp }, bits⟩

def fullPrecisionBoundary : Params :=
  { nBitsA := 23, binPtA := 22, nBitsB := 23, binPtB := 22 }

/-- A legal maximum-width full-precision result selects a temporary binary
point equal to the requested output binary point. -/
theorem full_precision_boundary_supported :
    Supported fullPrecisionBoundary ∧
    outputWidth fullPrecisionBoundary = 24 ∧
    outputBp fullPrecisionBoundary = 22 ∧
    temporaryBp fullPrecisionBoundary = 22 := by decide

/-- The former failing width-24 example retains raw 1 at point 22. -/
theorem full_precision_lsb_preserved :
    let c := resolvedValues fullPrecisionBoundary
    (witnessSignedWord 23 22 1).val + (witnessSignedWord 23 22 0).val = 1 ∧
    arithmeticSpec c.subtract c.output c.tmpBp
      (witnessSignedWord 23 22 1) (witnessSignedWord 23 22 0)
      (witnessSignedWord 23 22 0) (witnessSignedWord 23 22 0) =
        .ok (witnessSignedWord 24 22 1, witnessSignedWord 24 22 0) ∧
    datapath c.subtract c.output c.tmpBp
      (witnessSignedWord 23 22 1) (witnessSignedWord 23 22 0)
      (witnessSignedWord 23 22 0) (witnessSignedWord 23 22 0) =
        .ok (witnessSignedWord 24 22 1, witnessSignedWord 24 22 0) := by decide

/-- The evaluated 23/22 + 23/22 boundary case from the upstream redraw test. -/
def boundaryArguments (full width point : MaskValue) : Arguments :=
  [("n_bits_a", .number "double" 23), ("bin_pt_a", .number "double" 22),
   ("n_bits_b", .number "double" 23), ("bin_pt_b", .number "double" 22),
   ("full_precision", full), ("n_bits_c", width), ("bin_pt_c", point)]

def boundaryRedraw (full : MaskValue) : DrawResult :=
  redraw (boundaryArguments full (.number "double" 24) (.number "double" 22))
    ⟨none, none, none, fun _ => none, false⟩
    ⟨fun _ => ⟨"", false, false, none⟩, fun _ => 0, true, false, false, none⟩

/-- Both strcmp representations produce the same completed drawing. Even
with manual 24/22 edits present, the generated graph preserves raw one. -/
theorem scalar_cell_precision :
    let c := resolvedValues fullPrecisionBoundary
    (boundaryRedraw (.text "on")).status = .complete c ∧
    (boundaryRedraw (.cell [1, 1] [.text "on"])).status = .complete c ∧
    (boundaryRedraw (.text "on")).writes.length = 9 ∧
    (boundaryRedraw (.cell [1, 1] [.text "on"])).writes.length = 9 ∧
    c.tmpBp = 22 ∧
    generatedExecute c (fun _ => some ⟨witnessSignedWord 23 22 1, witnessSignedWord 23 22 0,
      witnessSignedWord 23 22 0, witnessSignedWord 23 22 0⟩) 2 =
      .ok (some ⟨some 0, .ok (witnessSignedWord 24 22 1, witnessSignedWord 24 22 0)⟩) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [generated_execute_correct, execute_correct]
  rfl

theorem scalar_cell_modes :
    decodeArguments [("mode", .cell [1, 1] [.text "Addition"])] = .ok ({} : Params) ∧
    decodeArguments [("mode", .cell [1, 1] [.text "Subtraction"])] =
      .ok ({ mode := "Subtraction" } : Params) := ⟨rfl, rfl⟩

/-- Invalid manual points leave even an existing cache intact. Both
endpoints of the permitted interval are active, typed output edits. -/
theorem manual_point_regression (ud : UserData) (env : Environment) :
    let custom := boundaryArguments (.text "off")
    let typed := fun z => custom (.number "uint8" 8) (.number "int16" z)
    redraw (custom (.number "double" 24) (.cell [1, 1] [.number "double" 22])) ud env =
      ⟨.invalid (.integer "bin_pt_c"), ud, []⟩ ∧
    redraw (typed (-1)) ud env = ⟨.invalid (.validation .outputBpInvalid), ud, []⟩ ∧
    redraw (typed 9) ud env = ⟨.invalid (.validation .outputBpInvalid), ud, []⟩ ∧
    decodeArguments (typed 0) =
      .ok { fullPrecisionBoundary with fullPrecision := "off", nBitsC := 8, binPtC := 0 } ∧
    decodeArguments (typed 8) =
      .ok { fullPrecisionBoundary with fullPrecision := "off", nBitsC := 8, binPtC := 8 } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def integerExample : Params :=
  { nBitsA := 4, binPtA := 0, nBitsB := 4, binPtB := 0 }

def manualIntegerExample : Params :=
  { integerExample with fullPrecision := "off", nBitsC := 4, binPtC := 0 }

/-- Both precision branches are productive legal configurations. With the same
inputs, full precision keeps a signed 14 and manual wrapping decodes to -2. -/
theorem full_and_manual_precision_witness :
    Supported integerExample ∧ Supported manualIntegerExample ∧
    (let c := resolvedValues integerExample;
      datapath c.subtract c.output c.tmpBp
        (witnessSignedWord 4 0 7) (witnessSignedWord 4 0 0)
        (witnessSignedWord 4 0 7) (witnessSignedWord 4 0 0) =
          .ok (witnessSignedWord 5 0 14, witnessSignedWord 5 0 0)) ∧
    (let c := resolvedValues manualIntegerExample;
      datapath c.subtract c.output c.tmpBp
        (witnessSignedWord 4 0 7) (witnessSignedWord 4 0 0)
        (witnessSignedWord 4 0 7) (witnessSignedWord 4 0 0) =
          .ok (witnessSignedWord 4 0 14, witnessSignedWord 4 0 0)) ∧
    (witnessSignedWord 5 0 14).val = 14 ∧ (witnessSignedWord 4 0 14).val = -2 := by decide

def tinyCast (overflow : Overflow) : CastCfg :=
  { width := 2, bp := 0, rounding := .truncate, overflow := overflow }

/-- Flag overflow is an explicit failed simulation, not a wrapped result or
an unmentioned validity sideband. Wrap and saturate yield distinct words. -/
theorem overflow_modes_witness :
    cast (tinyCast .wrap) 0 3 = .ok (witnessSignedWord 2 0 3) ∧
    cast (tinyCast .saturate) 0 3 = .ok (witnessSignedWord 2 0 1) ∧
    cast (tinyCast .flagError) 0 3 =
      .error "caddsub_dsp48e: output conversion overflow" ∧
    (witnessSignedWord 2 0 3).val = -1 ∧ (witnessSignedWord 2 0 1).val = 1 := by decide

def roundingCast (rounding : Rounding) : CastCfg :=
  { width := 4, bp := 0, rounding := rounding, overflow := .wrap }

/-- Positive and negative exact half-way cases distinguish floor, ties away
from zero, and ties to even at the public conversion output. -/
theorem cast_rounding_modes_witness :
    cast (roundingCast .truncate) 1 3 = .ok (witnessSignedWord 4 0 1) ∧
    cast (roundingCast .roundInf) 1 3 = .ok (witnessSignedWord 4 0 2) ∧
    cast (roundingCast .roundInf) 1 5 = .ok (witnessSignedWord 4 0 3) ∧
    cast (roundingCast .roundEven) 1 5 = .ok (witnessSignedWord 4 0 2) ∧
    cast (roundingCast .roundInf) 1 16777211 = .ok (witnessSignedWord 4 0 13) ∧
    cast (roundingCast .roundEven) 1 16777211 = .ok (witnessSignedWord 4 0 14) := by decide

/-- Equal raw payloads do not conceal signed/unsigned interpretation. The
realignment converts a signed -3 by sign extension and unsigned 13 unchanged. -/
theorem signed_unsigned_input_witness :
    (witnessSignedWord 4 0 13).val = -3 ∧ (witnessUnsignedWord 4 0 13).val = 13 ∧
    realign 0 (witnessSignedWord 4 0 13) = 16777213 ∧
    realign 0 (witnessUnsignedWord 4 0 13) = 13 := by decide

def byteCast : CastCfg :=
  { width := 8, bp := 0, rounding := .truncate, overflow := .wrap }

/-- Different real/imaginary values and mixed input signedness expose lane
swaps and subtraction reversal. The two modes give (2,5) and (-8,7). -/
theorem signed_complex_lanes_witness :
    datapath false byteCast 0
      (witnessSignedWord 4 0 13) (witnessSignedWord 4 0 6)
      (witnessUnsignedWord 4 0 5) (witnessSignedWord 4 0 15) =
        .ok (witnessSignedWord 8 0 2, witnessSignedWord 8 0 5) ∧
    datapath true byteCast 0
      (witnessSignedWord 4 0 13) (witnessSignedWord 4 0 6)
      (witnessUnsignedWord 4 0 5) (witnessSignedWord 4 0 15) =
        .ok (witnessSignedWord 8 0 248, witnessSignedWord 8 0 7) ∧
    (witnessSignedWord 8 0 248).val = -8 := by decide

/-- Reject the active negative edit. The underlying cast primitive is still total. -/
theorem negative_output_binary_point_witness :
    resolve ({ integerExample with fullPrecision := "off", nBitsC := 4, binPtC := -1 } : Params) =
      .error (.source .outputBpInvalid) ∧
    cast { width := 4, bp := -1, rounding := .truncate, overflow := .wrap }
      0 3 = .ok (witnessSignedWord 4 (-1) 1) := by exact ⟨rfl, by decide⟩

end Casper.CaddsubDsp48e
