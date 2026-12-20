import CasperLean.Blocks.MirrorSpectrumFullConfig
import CasperLean.Blocks.ComplexConjFullContract

/-!
Arithmetic adapter for the four independently supplied reordered buses. The
complex_conj executable and independent mathematical specifications are inherited
from the accepted family, and their refinement is discharged here. Parent mux
slices use the independently visible MSB-down crop primitive, but every legal
fixed-source circuit has matching parent/child widths, so this crop is proved to
be an identity. All conjugated imaginary fields are retained.

The sign/payload floating primitive and MSB-down Slice convention are scoped Lean
semantics; this file does not assert a vendor or silicon equivalence.
-/
namespace CasperLean.MirrorSpectrumFull

open Casper.BusNegateFull (Mode Lane Overflow ArithmeticError signedInput)
open ComplexConjFull (ComplexWord)

/-- Select a declared number of consecutive high bits from an inherited word. -/
def cropMSB (inputWidth outputWidth bits : Nat) : Nat :=
  bits / 2 ^ (inputWidth - outputWidth) % 2 ^ outputWidth

def conjExec (inputWidth : Nat) (c : Circuit) (bits : Nat) : Except Nat Nat :=
  (ComplexConjFull.eval inputWidth c.child bits).map
    (cropMSB c.child.totalWidth c.totalWidth)

/-- Public arithmetic specification calls the accepted independent signed/sign-field
contract, not the generated child evaluator or its routing implementation. -/
def conjSpec (inputWidth : Nat) (c : Circuit) (bits : Nat) : Except Nat Nat :=
  (ComplexConjFull.busSpec inputWidth c.child bits).map
    (cropMSB c.child.totalWidth c.totalWidth)

theorem conj_correct (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat) :
    conjExec inputWidth c bits = conjSpec inputWidth c bits := by
  unfold conjExec conjSpec
  rw [ComplexConjFull.drawing_correct inputWidth c.child (child_valid c hc)]

theorem crop_width (inputWidth outputWidth bits : Nat) :
    cropMSB inputWidth outputWidth bits < 2 ^ outputWidth := by
  exact Nat.mod_lt _ (by positivity)

theorem crop_self (width bits : Nat) : cropMSB width width bits = bits % 2 ^ width := by
  simp [cropMSB]

theorem crop_self_of_lt (width bits : Nat) (h : bits < 2 ^ width) :
    cropMSB width width bits = bits := by
  simp [crop_self, Nat.mod_eq_of_lt h]

theorem crop_zero (inputWidth outputWidth : Nat) : cropMSB inputWidth outputWidth 0 = 0 := by
  simp [cropMSB]

/-- Forced Saturate has no error branch, clamping the signed minimum to positive full scale. -/
theorem scalar_saturate_total (mode : Mode) (l : Lane) (ho : l.overflow = .saturate)
    (z : ComplexWord) : ∃ out, ComplexConjFull.pairExec mode l z = .ok out := by
  cases mode <;> simp [ComplexConjFull.pairExec, Casper.BusNegateFull.laneExec, ho, Except.map]

private theorem collect_total (xs : List (Except ArithmeticError ComplexWord)) (i : Nat)
    (h : ∀ x ∈ xs, ∃ z, x = .ok z) :
    ∃ zs, ComplexConjFull.collect i xs = .ok zs := by
  induction xs generalizing i with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨z, hz⟩ := h x (by simp)
    obtain ⟨zs, hzs⟩ := ih (i + 1) (fun y hy => h y (by simp [hy]))
    exact ⟨z :: zs, by simp [ComplexConjFull.collect, hz, hzs]⟩

/-- Every imaginary operation is total for every input word, so there is no
undischarged child success assumption in any public output-production result. -/
theorem child_spec_total (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat) :
    ∃ out, ComplexConjFull.busSpec inputWidth c.child bits = .ok out := by
  have h : ∀ x ∈ (List.range c.child.count).map
      (fun i => ComplexConjFull.pairSpec c.child.mode c.child.lane
        (ComplexConjFull.inputPair inputWidth c.child bits i)), ∃ z, x = .ok z := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [← ComplexConjFull.pair_correct c.child.mode c.child.lane _ (child_valid c hc).2.1]
    exact scalar_saturate_total c.child.mode c.child.lane (child_saturate c hc) _
  obtain ⟨zs, hzs⟩ := collect_total _ 0 h
  exact ⟨ComplexConjFull.pack c.child.width zs,
    by simp [ComplexConjFull.busSpec, hzs, Except.map]⟩

theorem child_exec_total (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat) :
    ∃ out, ComplexConjFull.eval inputWidth c.child bits = .ok out := by
  rw [ComplexConjFull.drawing_correct inputWidth c.child (child_valid c hc)]
  exact child_spec_total inputWidth c hc bits

theorem conj_exec_total (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat) :
    ∃ out, conjExec inputWidth c bits = .ok out := by
  obtain ⟨out, hout⟩ := child_exec_total inputWidth c hc bits
  exact ⟨cropMSB c.child.totalWidth c.totalWidth out,
    by simp [conjExec, hout, Except.map]⟩

theorem conj_spec_total (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat) :
    ∃ out, conjSpec inputWidth c bits = .ok out := by
  rw [← conj_correct inputWidth c hc bits]
  exact conj_exec_total inputWidth c hc bits

/-- Every successful reordered public word fits the parent mux's exact bus width. -/
theorem conj_output_width (inputWidth : Nat) (c : Circuit) (bits out : Nat)
    (h : conjExec inputWidth c bits = .ok out) : out < 2 ^ c.totalWidth := by
  cases he : ComplexConjFull.eval inputWidth c.child bits with
  | error e => simp [conjExec, he, Except.map] at h
  | ok value =>
    simp only [conjExec, he, Except.map, Except.ok.injEq] at h
    rw [← h]
    exact crop_width _ _ _

/-- The adapter is an identity when the parent and child component widths agree. -/
theorem coherent_child_width (c : Circuit) (hc : c.Valid)
    (hw : c.parentWidth = c.child.width) : c.totalWidth = c.child.totalWidth := by
  simp only [Circuit.totalWidth, ComplexConjFull.Circuit.totalWidth, child_count c hc, hw]

theorem conj_coherent (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (hw : c.parentWidth = c.child.width) (bits : Nat) :
    conjExec inputWidth c bits = ComplexConjFull.eval inputWidth c.child bits := by
  have htotal := coherent_child_width c hc hw
  cases he : ComplexConjFull.eval inputWidth c.child bits with
  | error e => simp [conjExec, he, Except.map]
  | ok out =>
    have hb := ComplexConjFull.output_width inputWidth c.child (child_valid c hc) bits out he
    simp [conjExec, he, Except.map, htotal, crop_self_of_lt _ _ hb]

/-- Universal CASPER-100 replacement: normalization preserves the entire
conjugate child bus for every legal circuit and every inherited input word. -/
theorem conjugate_bus_not_cropped (inputWidth : Nat) (c : Circuit)
    (hc : c.Valid) (bits : Nat) :
    c.totalWidth = c.child.totalWidth ∧
      conjExec inputWidth c bits = ComplexConjFull.eval inputWidth c.child bits :=
  ⟨coherent_child_width c hc (parent_width_eq_child c hc),
    conj_coherent inputWidth c hc (parent_width_eq_child c hc) bits⟩

/-- Every active shape and every declared input width has a useful zero-input result.
The result need not be all zero: floating +0 becomes the negative-zero encoding. -/
theorem zero_productive (inputWidth : Nat) (c : Circuit) (hc : c.Valid) :
    ∃ out, conjExec inputWidth c 0 = .ok out ∧ out < 2 ^ c.totalWidth := by
  obtain ⟨out, ho⟩ := conj_exec_total inputWidth c hc 0
  exact ⟨out, ho, conj_output_width inputWidth c 0 out ho⟩

/-! Scalar facts below refer to each contributing complex child lane. The
universal `conjugate_bus_not_cropped` theorem preserves these field boundaries
through the parent adapter for every valid fixed-source circuit. -/

/-- Real bits pass through without a sign or numerical reinterpretation. -/
theorem scalar_real_unchanged (c : Circuit) (z out : ComplexWord)
    (hz : z.re < 2 ^ c.child.width)
    (h : ComplexConjFull.pairExec c.child.mode c.child.lane z = .ok out) :
    out.re = z.re :=
  ComplexConjFull.pair_real_unchanged c.child.mode c.child.lane z out hz h

/-- The exact fixed-point result has unchanged binary point. Away from the signed
minimum it is mathematical negation, with no rounding or quantization error. -/
theorem scalar_fixed_exact (c : Circuit) (hc : c.Valid)
    (hm : c.child.mode = .fixed) (z : ComplexWord)
    (hmin : signedInput c.child.width z.im ≠ -(2 : Int) ^ (c.child.width - 1)) :
    (ComplexConjFull.pairExec c.child.mode c.child.lane z).map
      (fun y => signedInput c.child.width y.im) = .ok (-signedInput c.child.width z.im) := by
  rw [hm]
  exact ComplexConjFull.pair_fixed_exact c.child.lane z (child_valid c hc).2.1 hmin

/-- The most-negative imaginary integer (`-1.0` in `Fix_W_(W-1)`) saturates to
`+(2^(W-1) - 1)` (`+1 - 2^(1-W)` in `Fix_W_(W-1)`) instead of wrapping back to `-2^(W-1)`. -/
theorem scalar_fixed_minimum (c : Circuit) (hc : c.Valid)
    (hm : c.child.mode = .fixed) (z : ComplexWord)
    (hmin : signedInput c.child.width z.im = -(2 : Int) ^ (c.child.width - 1)) :
    (ComplexConjFull.pairExec c.child.mode c.child.lane z).map
      (fun y => signedInput c.child.width y.im) = .ok ((2 : Int) ^ (c.child.width - 1) - 1) := by
  rw [hm]
  have hdecode := ComplexConjFull.pair_fixed_decoded c.child.lane z (child_valid c hc).2.1
  simpa [ComplexConjFull.Circuit.lane, child_saturate c hc,
    Casper.BusNegateFull.signedSpec, hmin] using hdecode

/-- Exact residual in integer units: zero everywhere except `-1` LSB at signed minimum
(`conj(0 - 1.0j) = +(1 - 2^(1-W))j`, residual `-2^(1-W)` in `Fix_W_(W-1)`). -/
theorem scalar_fixed_residual (c : Circuit) (hc : c.Valid)
    (hm : c.child.mode = .fixed) (z : ComplexWord) :
    (ComplexConjFull.pairExec c.child.mode c.child.lane z).map
      (fun y => signedInput c.child.width y.im + signedInput c.child.width z.im) =
      .ok (if signedInput c.child.width z.im = -(2 : Int) ^ (c.child.width - 1)
        then -1 else 0) := by
  rw [hm]
  have hres := ComplexConjFull.pair_fixed_residual c.child.lane z (child_valid c hc).2.1
  by_cases h : signedInput c.child.width z.im = -(2 : Int) ^ (c.child.width - 1)
  all_goals simpa [ComplexConjFull.Circuit.lane, child_saturate c hc,
    Casper.BusNegateFull.residualSpec, h] using hres

/-- Encoded floating imaginary negation preserves every exponent/fraction bit,
including arbitrary subnormal, infinity and NaN encodings. -/
theorem scalar_floating_payload (c : Circuit) (hc : c.Valid)
    (hm : c.child.mode = .floating) (z out : ComplexWord)
    (h : ComplexConjFull.pairExec c.child.mode c.child.lane z = .ok out) :
    out.im % 2 ^ (c.child.width - 1) = z.im % 2 ^ (c.child.width - 1) := by
  rw [hm] at h
  exact ComplexConjFull.pair_floating_payload c.child.lane z out (child_valid c hc).2.1 h

theorem scalar_floating_sign (c : Circuit) (hc : c.Valid)
    (hm : c.child.mode = .floating) (z out : ComplexWord)
    (h : ComplexConjFull.pairExec c.child.mode c.child.lane z = .ok out) :
    (out.im < 2 ^ (c.child.width - 1)) ↔
      2 ^ (c.child.width - 1) ≤ z.im % 2 ^ c.child.width := by
  rw [hm] at h
  exact ComplexConjFull.pair_floating_sign c.child.lane z out (child_valid c hc).2.1 h

theorem scalar_floating_zero (c : Circuit) (hc : c.Valid)
    (hm : c.child.mode = .floating) (re : Nat) :
    ComplexConjFull.pairExec c.child.mode c.child.lane ⟨re, 0⟩ =
      .ok ⟨re % 2 ^ c.child.width, 2 ^ (c.child.width - 1)⟩ := by
  rw [hm]
  exact ComplexConjFull.pair_floating_zero c.child.lane re (child_valid c hc).2.1

def arithmeticWitness : Circuit :=
  ⟨2, 8, 4, ⟨2, 4, 3, .fixed, .saturate, 1, 8, 24⟩, 4, 1, 3, true⟩

theorem arithmetic_witness_valid : arithmeticWitness.Valid := by decide

theorem lane_order_and_sign_witness : conjExec 16 arithmeticWitness 0x1234 = .ok 0x1e3c := by decide

theorem minimum_saturate_witness : conjExec 16 arithmeticWitness 0x1834 = .ok 0x173c := by decide

/-- Single precision is normalized before both parent and child are constructed. -/
def normalizedSingleWitness : Circuit :=
  ⟨1, 8, 32, ⟨1, 32, 0, .floating, .saturate, 1, 8, 24⟩, 4, 0, 4, false⟩

theorem normalized_single_valid : normalizedSingleWitness.Valid := by decide

/-- The full real and conjugated imaginary encodings survive the parent mux.
The imaginary positive zero is negated to the negative-zero encoding. -/
theorem single_normalized_preserves_imaginary :
    conjExec 64 normalizedSingleWitness (1065353216 * 2 ^ 32) =
      .ok (1065353216 * 2 ^ 32 + 2147483648) := by decide

end CasperLean.MirrorSpectrumFull
