import CasperLean.Blocks.AddrBramVaccConfig
import CasperLean.Blocks.AddrBramVaccDatapath

/-!
Arithmetic bridge from source-order signed/unsigned fixed-point addition to the
raw-code datapath.  The source decodes feedback in its configured arithmetic
mode, adds at full precision, truncates into output units, and wraps.  Both
commutations below are proved for arbitrary integers, rather than postulated as
a child correctness assumption.
-/

namespace Casper.AddrBramVacc

theorem wrap_range (width : Nat) (value : Int) :
    0 ≤ wrap width value ∧ wrap width value < (2 ^ width : Int) := by
  have hp : (0 : Int) < 2 ^ width := Int.pow_pos (by decide)
  constructor
  · exact Int.emod_nonneg _ (Int.ne_of_gt hp)
  · exact Int.emod_lt_of_pos _ hp

/-- Signed decoding differs from the raw code by one whole modulus. -/
theorem wrap_add_decode (arithmetic : Arithmetic) (width : Nat) (x code : Int) :
    wrap width (x + decode arithmetic width code) = wrap width (x + code) := by
  cases arithmetic with
  | unsigned => rfl
  | signed =>
    by_cases hc : code < (2 ^ (width - 1) : Int)
    · simp [decode, hc]
    · simp only [decode, hc, ↓reduceIte]
      have he : x + (code - (2 ^ width : Int)) = x + code - (2 ^ width : Int) := by omega
      rw [he]
      simp [wrap]

theorem wrap_decode (arithmetic : Arithmetic) (width : Nat) (code : Int) :
    wrap width (decode arithmetic width code) = wrap width code := by
  simpa using wrap_add_decode arithmetic width 0 code

/-- The actual source adder's scalar code, including full-precision Mux selection. -/
def sourceAdder (arithmetic : Arithmetic) (width : Nat) (inputPoint outputPoint : Int)
    (inputCode feedbackCode : Int) (pulse : Bool) : Int :=
  wrap width (adderUnits inputPoint outputPoint inputCode
    (if pulse then 0 else decode arithmetic width feedbackCode))

/-- Source-order numerical semantics refine the executable raw-code adder for
both arithmetic modes, every binary point, either Mux selection, and all codes. -/
theorem sourceAdder_code_exact (arithmetic : Arithmetic) (width : Nat)
    (inputPoint outputPoint inputCode feedbackCode : Int) (pulse : Bool) :
    sourceAdder arithmetic width inputPoint outputPoint inputCode feedbackCode pulse =
      wrap width (quantize inputPoint outputPoint inputCode +
        if pulse then 0 else feedbackCode) := by
  unfold sourceAdder
  rw [adderUnits_eq_quantize_add]
  cases pulse with
  | false =>
    simpa using (wrap_add_decode arithmetic width (quantize inputPoint outputPoint inputCode) feedbackCode)
  | true => rfl

theorem sourceAdder_range (arithmetic : Arithmetic) (width : Nat)
    (inputPoint outputPoint inputCode feedbackCode : Int) (pulse : Bool) :
    0 ≤ sourceAdder arithmetic width inputPoint outputPoint inputCode feedbackCode pulse ∧
    sourceAdder arithmetic width inputPoint outputPoint inputCode feedbackCode pulse <
      (2 ^ width : Int) :=
  wrap_range width _

/-- Decoding a bounded raw word yields the exact two's-complement signed interval. -/
theorem decode_signed_range (width : Nat) (hw : 1 ≤ width) (code : Int)
    (hc : 0 ≤ code ∧ code < (2 ^ width : Int)) :
    -(2 ^ (width - 1) : Int) ≤ decode .signed width code ∧
    decode .signed width code < (2 ^ (width - 1) : Int) := by
  have hn : width - 1 + 1 = width := by omega
  have hp : (0 : Int) < 2 ^ (width - 1) := Int.pow_pos (by decide)
  have hd : (2 ^ width : Int) = 2 ^ (width - 1) * 2 := by
    calc
      (2 ^ width : Int) = 2 ^ (width - 1 + 1) := by rw [hn]
      _ = 2 ^ (width - 1) * 2 := Int.pow_succ _ _
  by_cases hs : code < (2 ^ (width - 1) : Int)
  · simp only [decode, hs, ↓reduceIte]
    constructor
    · omega
    · trivial
  · simp only [decode, hs, ↓reduceIte]
    constructor <;> omega

theorem decode_unsigned_range (width : Nat) (code : Int)
    (hc : 0 ≤ code ∧ code < (2 ^ width : Int)) :
    0 ≤ decode .unsigned width code ∧ decode .unsigned width code < (2 ^ width : Int) := hc

end Casper.AddrBramVacc
