/-
  `casper_library_misc/convert` (`convert_init.m`): rounding by a fixed circuit.

  The block is static; the init script only sets parameters. With `c = bin_pt_in - bin_pt_out`
  fractional bits dropped, it computes (in units of half an input LSB)

    out = ⌊(2X + almost_half + t) / 2^(c+1)⌋

  where `X` is the raw signed input, `almost_half = 2^c - 1` (0 for Truncate), and `t` is one bit
  chosen by the `tweak_op` gate from a sliced input bit and the constant 1:

  | quantization                  | slice            | tweak_op | t             |
  |-------------------------------|------------------|----------|---------------|
  | Truncate                      | -                | NOR      | 0             |
  | Round (unbiased: ± Inf)     | MSB (sign)       | XOR      | not sign      |
  | Round (unbiased: Even Values) | bit c (kept LSB) | AND      | kept LSB      |
  | Round (unbiased: Zero)        | MSB (sign)       | AND      | sign          |
  | Round (unbiased: Odd Values)  | bit c (kept LSB) | XOR      | not kept LSB  |
  | Round (biased: Up)            | -                | OR       | 1             |
  | Round (biased: Down)          | -                | NOR      | 0             |

  (Read from the MATLAB drawings in `validation/tier1/dump.json`.) The final `adder` then
  truncates to the output binary point and wraps or saturates to `n_bits_out`.

  `convert_round` proves that the circuit computes each mode's rounding of `X / 2^c`, for every
  input and every `c` (the init script forces Truncate when `c = 0`; the theorem does not need it). This covers the
  arithmetic before the output width is applied.
-/
import CasperLean.Core.Netlist

namespace Casper.Convert

open Casper.Fixed Casper.HW

/-- The tweak bit the circuit computes. `X / 2^c % 2` is bit `c` of `X` in two's complement. -/
def tweak (q : Quant) (X : ℤ) (c : ℕ) : ℤ :=
  match q with
  | .truncate | .roundDown => 0
  | .roundUp => 1
  | .roundEven => X / 2 ^ c % 2
  | .roundOdd => 1 - X / 2 ^ c % 2
  | .roundInf => if 0 ≤ X then 1 else 0
  | .roundZero => if X < 0 then 1 else 0

/-- The `almost_half` constant. -/
def almostHalf (q : Quant) (c : ℕ) : ℤ := if q = .truncate then 0 else 2 ^ c - 1

/-- What the drawn circuit computes, before the output width is applied. -/
def circuit (q : Quant) (X : ℤ) (c : ℕ) : ℤ := (2 * X + almostHalf q c + tweak q X c) / 2 ^ (c + 1)

/-- `s / (2P) = 0` for `0 ≤ s < 2P`, and `1` for `2P ≤ s < 4P`. -/
private lemma div_two_mul_cases (s P : ℤ) (hP : 0 < P) (h0 : 0 ≤ s) (h1 : s < 4 * P) :
    s / (2 * P) = if s < 2 * P then 0 else 1 := by
  split_ifs with h
  · exact Int.ediv_eq_zero_of_lt h0 h
  · have : s = 1 * (2 * P) + (s - 2 * P) := by ring
    rw [this, Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (by positivity),
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp

/-- The carry out of the low part, in each case of the remainder. -/
private lemma carry (k r P t : ℤ) (hP : 1 ≤ P) (hr0 : 0 ≤ r) (hr1 : r < P) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    k + (2 * r + (P - 1) + t) / (2 * P) =
      if 2 * r < P then k else if P < 2 * r then k + 1 else k + t := by
  rw [div_two_mul_cases _ _ (by omega) (by omega) (by omega)]
  split_ifs <;> omega

/-- **The `convert` circuit rounds correctly**, in every mode, for every input `X` and every
number `c` of dropped fractional bits. -/
theorem convert_round (q : Quant) (X : ℤ) (c : ℕ) : circuit q X c = Fixed.round q X c := by
  have hP : (0 : ℤ) < 2 ^ c := by positivity
  have hX := Int.emod_add_mul_ediv X (2 ^ c)
  have hr0 := Int.emod_nonneg X hP.ne'
  have hr1 := Int.emod_lt_of_pos X hP
  have hcirc : circuit q X c =
      X / 2 ^ c + (2 * (X % 2 ^ c) + almostHalf q c + tweak q X c) / (2 * 2 ^ c) := by
    unfold circuit
    rw [show 2 * X + almostHalf q c + tweak q X c =
        (2 * (X % 2 ^ c) + almostHalf q c + tweak q X c) + X / 2 ^ c * (2 * 2 ^ c) by
          linear_combination (-2) * hX,
      pow_succ, mul_comm (2 ^ c) 2, Int.add_mul_ediv_right _ _ (by positivity), add_comm]
  rw [hcirc]
  have hm0 : 0 ≤ X / 2 ^ c % 2 := Int.emod_nonneg _ (by norm_num)
  have hm1 : X / 2 ^ c % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  cases q
  case truncate =>
    simp only [almostHalf, tweak, Fixed.round, ↓reduceIte, add_zero]
    have h0 : 2 * (X % 2 ^ c) / (2 * 2 ^ c) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [h0, add_zero]
  all_goals
    rw [show almostHalf _ c = 2 ^ c - 1 by simp [almostHalf]]
    simp only [tweak, Fixed.round, reduceCtorEq, ↓reduceIte]
    (try split_ifs at * ) <;>
    (rw [carry _ _ _ _ (by omega) hr0 hr1 (by omega) (by omega)]; split_ifs <;> omega)

/-! ### The drawings

`convert` is static: the library block holds the circuit and `convert_init.m` sets parameters.
`convert_of` (`convert_of_init.m`) draws a Xilinx `Convert` plus overflow detection. -/

structure ConvertP where
  binPtIn : ℤ
  nBitsOut : ℕ
  binPtOut : ℤ
  q : Quant
  o : Ovf
  latency : ℕ

inductive CV | inp | reint | concat | one | adder | almostHalf | bit | force1 | force2 | tweakOp | out
  deriving DecidableEq, Repr

/-- `convert_init.m`: the parameters of the static circuit, per quantization mode. -/
def convertNl (p : ConvertP) : Except String (Netlist CV) := do
  let q := if p.binPtOut = p.binPtIn then Quant.truncate else p.q
  let chop := p.binPtIn - p.binPtOut
  -- `errordlg` does not stop the script; the slice then rejects a negative offset
  if chop < 0 then throw "Offset of slice endpoint from the least significant bit cannot be negative"
  let c := chop.toNat
  -- (slice from MSB?, slice bit0, tweak_op, almost_half); unset entries keep the defaults
  -- set before the `switch`: LSB of Input, bit0 = chop, AND, 2^chop - 1
  let (msb, b0, fn, ah) : Bool × ℤ × LogicFn × ℤ := match q with
    | .truncate => (false, chop, .nor, 0)
    | .roundInf => (true, 0, .xor, 2 ^ c - 1)
    | .roundEven => (false, chop, .and, 2 ^ c - 1)
    | .roundZero => (true, 0, .and, 2 ^ c - 1)
    | .roundOdd => (false, chop, .xor, 2 ^ c - 1)
    | .roundUp => (false, chop, .or, 2 ^ c - 1)
    | .roundDown => (false, chop, .nor, 2 ^ c - 1)
  let bpi1 := p.binPtIn + 1
  let blocks : List (CV × Prim) := [(.inp, .inport 1), (.reint, .reinterpret .unsigned 0),
    (.concat, .concat 2), (.one, .constant { w := 1 } 1 "1"),
    (.adder, .addUser .signed p.nBitsOut p.binPtOut .truncate p.o p.latency),
    (.almostHalf, .constant { w := bpi1.toNat } ah (toString ah)),
    (.bit, .sliceL 1 b0 false msb), (.force1, .reinterpret .signed bpi1),
    (.force2, .reinterpretBp bpi1), (.tweakOp, .logical fn 2 0), (.out, .outport 1)]
  let wires : List (Wire CV) := [⟨.reint, 1, .concat, 1⟩, ⟨.tweakOp, 1, .concat, 2⟩,
    ⟨.inp, 1, .reint, 1⟩, ⟨.force1, 1, .adder, 1⟩, ⟨.force2, 1, .adder, 2⟩, ⟨.inp, 1, .bit, 1⟩,
    ⟨.concat, 1, .force1, 1⟩, ⟨.almostHalf, 1, .force2, 1⟩, ⟨.bit, 1, .tweakOp, 1⟩,
    ⟨.one, 1, .tweakOp, 2⟩, ⟨.adder, 1, .out, 1⟩]
  let name : CV → String
    | .inp => "in" | .reint => "Reinterpret" | .concat => "Concat" | .one => "Constant"
    | .adder => "adder" | .almostHalf => "almost_half" | .bit => "bit" | .force1 => "force1"
    | .force2 => "force2" | .tweakOp => "tweak_op" | .out => "out"
  return ⟨blocks, wires, name⟩

structure ConvertOfP where
  bitWidthI : ℤ
  binaryPointI : ℤ
  bitWidthO : ℤ
  binaryPointO : ℤ
  q : Quant
  o : Ovf
  latency : ℕ

inductive CO | din | dout | of | convert | never | all0 | all1 | slice (i : ℕ) | invert (i : ℕ) | and
  deriving DecidableEq, Repr

/-- `convert_of_init.m` (with `USE_XILINX = 1`). -/
def convertOfNl (p : ConvertOfP) : Except String (Netlist CO) := do
  if p.bitWidthI = 0 ∨ p.bitWidthO = 0 then throw "zero width: block emptied (not modelled)"
  let andL := if p.latency > 1 then 1 else 0
  let wbLost := max ((p.bitWidthI - p.binaryPointI) - (p.bitWidthO - p.binaryPointO)) 0
  let mut blocks : List (CO × Prim) := [(.din, .inport 1), (.dout, .outport 1), (.of, .outport 2),
    (.convert, .xconvert .signed p.bitWidthO.toNat p.binaryPointO p.q p.o p.latency)]
  let mut wires : List (Wire CO) := [⟨.din, 1, .convert, 1⟩, ⟨.convert, 1, .dout, 1⟩]
  if wbLost = 0 then
    blocks := blocks ++ [(.never, .constant { w := 1, bool := true } 0 "0")]
    wires := wires ++ [⟨.never, 1, .of, 1⟩]
  else
    let n := wbLost.toNat + 1
    blocks := blocks ++ [(.all0, .logical .nand n (p.latency - andL)),
      (.all1, .logical .nand n (p.latency - andL))]
    for j in List.range n do
      let i := j + 1
      blocks := blocks ++ [(.slice i, .sliceU 1 (-(j : ℤ)) true), (.invert i, .inverter 0)]
      wires := wires ++ [⟨.din, 1, .slice i, 1⟩, ⟨.slice i, 1, .all1, i⟩,
        ⟨.slice i, 1, .invert i, 1⟩, ⟨.invert i, 1, .all0, i⟩]
    blocks := blocks ++ [(.and, .logical .and 2 andL)]
    wires := wires ++ [⟨.all0, 1, .and, 1⟩, ⟨.all1, 1, .and, 2⟩, ⟨.and, 1, .of, 1⟩]
  let name : CO → String
    | .din => "din" | .dout => "dout" | .of => "of" | .convert => "convert" | .never => "never"
    | .all0 => "all_0s" | .all1 => "all_1s" | .slice i => s!"slice{i}" | .invert i => s!"invert{i}"
    | .and => "and"
  return (Netlist.mk blocks wires name).clean

end Casper.Convert
