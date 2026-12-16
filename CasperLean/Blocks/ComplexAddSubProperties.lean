import CasperLean.Blocks.ComplexAddSub

namespace Casper.ComplexAddSub

/-- Every resolved integer tuple is accounted for, including all negative and
zero-width cases. These errors belong to this adapter, not a MATLAB callback. -/
theorem configuration_coverage (p : RawConfig) :
    (p.bitWidth ≤ 0 ∧ resolve p = .error .nonpositiveBitWidth) ∨
    (0 < p.bitWidth ∧ p.addLatency < 0 ∧ resolve p = .error .negativeLatency) ∨
    (0 < p.bitWidth ∧ 0 ≤ p.addLatency ∧ p.inputWidthA < p.bitWidth ∧
      resolve p = .error .inputTooNarrowA) ∨
    (0 < p.bitWidth ∧ 0 ≤ p.addLatency ∧ p.bitWidth ≤ p.inputWidthA ∧
      p.inputWidthB < p.bitWidth ∧ resolve p = .error .inputTooNarrowB) ∨
    (0 < p.bitWidth ∧ 0 ≤ p.addLatency ∧ p.bitWidth ≤ p.inputWidthA ∧
      p.bitWidth ≤ p.inputWidthB ∧ ∃ c, resolve p = .ok c ∧
        (c.width : Int) = p.bitWidth ∧ (c.latency : Int) = p.addLatency ∧
        (c.inputWidthA : Int) = p.inputWidthA ∧ (c.inputWidthB : Int) = p.inputWidthB) := by
  by_cases hw : 0 < p.bitWidth
  · by_cases hl : 0 ≤ p.addLatency
    · by_cases ha : p.bitWidth ≤ p.inputWidthA
      · by_cases hb : p.bitWidth ≤ p.inputWidthB
        · right; right; right; right
          refine ⟨hw, hl, ha, hb, ?_⟩
          refine ⟨⟨p.bitWidth.toNat, p.addLatency.toNat,
            p.inputWidthA.toNat, p.inputWidthB.toNat, by omega, by omega, by omega⟩,
            ?_, ?_, ?_, ?_, ?_⟩
          · simp [resolve, hw, hl, ha, hb]
          all_goals dsimp only; omega
        · right; right; right; left
          exact ⟨hw, hl, ha, by omega, by simp [resolve, hw, hl, ha, hb]⟩
      · right; right; left
        exact ⟨hw, hl, by omega, by simp [resolve, hw, hl, ha]⟩
    · right; left
      exact ⟨hw, by omega, by simp [resolve, hw, hl]⟩
  · left
    exact ⟨by omega, by simp [resolve, hw]⟩

theorem resolve_legal (p : RawConfig) :
    (∃ c, resolve p = .ok c) ↔
      0 < p.bitWidth ∧ 0 ≤ p.addLatency ∧ p.bitWidth ≤ p.inputWidthA ∧
        p.bitWidth ≤ p.inputWidthB := by
  unfold resolve
  split_ifs <;> simp_all

def canonical (w L : Nat) (hw : 0 < w) : Config :=
  ⟨w, L, 2 * w, 2 * w, hw, by omega, by omega⟩

theorem defaults_resolve : resolve defaults = .ok (canonical 18 2 (by decide)) := by
  rfl

theorem all_configurations_representable (c : Config) :
    resolve ⟨c.width, c.latency, c.inputWidthA, c.inputWidthB⟩ = .ok c := by
  cases c with
  | mk w L ma mb hw ha hb =>
    simp [resolve, hw, ha, hb]

/-- The actual graph contains four full precision arithmetic nodes, four
Scale(-1)/round-even/wrap converters, and the exact source port permutation. -/
theorem generated_structure (c : Config) :
    (generate c).width = c.width ∧
    (generate c).arithmeticLatency = c.latency ∧
    (generate c).conversionLatency = c.latency ∧
    (generate c).arithmetic .add = ⟨.ar, .br, .addition⟩ ∧
    (generate c).arithmetic .sub = ⟨.br, .ar, .subtraction⟩ ∧
    (generate c).arithmetic .sub2 = ⟨.ai, .bi, .subtraction⟩ ∧
    (generate c).arithmetic .add3 = ⟨.ai, .bi, .addition⟩ ∧
    (generate c).plusReal = .add ∧ (generate c).plusImag = .sub2 ∧
    (generate c).minusReal = .add3 ∧ (generate c).minusImag = .sub := by
  simp [generate]

/-- Independent inventory by local SID. The split offsets use each input's
actual width, including overlapping slices and buses with unused middle bits. -/
theorem graph_nodes (c : Config) :
    let w := c.width
    let fixed : Format := ⟨w, true, (w : Int) - 1⟩
    let add := Device.full .addition ⟨w+1, true, (w : Int) - 1⟩ c.latency
    let sub := Device.full .subtraction ⟨w+1, true, (w : Int) - 1⟩ c.latency
    let scale := Device.scale (-1) ⟨w+1, true, w⟩
    let cvt := Device.roundEvenWrap fixed c.latency
    let splitter := fun m => ([(1, .input 1 m), (2, .reinterpret fixed), (3, .reinterpret fixed),
      (4, .slice 0 w), (5, .slice (m-w) w), (6, .output 1 w), (7, .output 2 w)] : Nodes)
    let packer : Nodes := [(1, .input 1 w), (2, .input 2 w), (3, .concat w),
      (4, .reinterpret ⟨w, false, 0⟩), (5, .reinterpret ⟨w, false, 0⟩), (6, .output 1 (2*w))]
    (generatedGraph c).nodes =
      [(6, [(7, .input 1 c.inputWidthA), (8, .input 2 c.inputWidthB),
            (9, add), (10, sub), (11, sub), (12, add),
            (13, cvt), (14, cvt), (15, cvt), (16, cvt),
            (17, scale), (18, scale), (19, scale), (20, scale),
            (546, .split fixed), (547, .split fixed), (548, .join), (549, .join),
            (25, .output 1 (2*w)), (26, .output 2 (2*w))]),
       (546, splitter c.inputWidthA), (547, splitter c.inputWidthB),
       (548, packer), (549, packer)] := by rfl

/-- Exact driver and destination ports, including both split fanouts,
the ordering at every subtraction and concat, and both public outputs. -/
theorem graph_wires (c : Config) :
    let splitter : Wires :=
      [⟨1,1,4,1⟩, ⟨1,1,5,1⟩, ⟨4,1,2,1⟩, ⟨5,1,3,1⟩, ⟨3,1,6,1⟩, ⟨2,1,7,1⟩]
    let packer : Wires :=
      [⟨1,1,5,1⟩, ⟨2,1,4,1⟩, ⟨5,1,3,1⟩, ⟨4,1,3,2⟩, ⟨3,1,6,1⟩]
    (generatedGraph c).wires =
      [(6, [⟨7,1,546,1⟩, ⟨8,1,547,1⟩,
            ⟨546,1,9,1⟩, ⟨547,1,9,2⟩, ⟨9,1,17,1⟩, ⟨17,1,13,1⟩,
            ⟨547,1,10,1⟩, ⟨546,1,10,2⟩, ⟨10,1,18,1⟩, ⟨18,1,14,1⟩,
            ⟨546,2,11,1⟩, ⟨547,2,11,2⟩, ⟨11,1,19,1⟩, ⟨19,1,15,1⟩,
            ⟨546,2,12,1⟩, ⟨547,2,12,2⟩, ⟨12,1,20,1⟩, ⟨20,1,16,1⟩,
            ⟨13,1,548,1⟩, ⟨15,1,548,2⟩, ⟨16,1,549,1⟩, ⟨14,1,549,2⟩,
            ⟨548,1,25,1⟩, ⟨549,1,26,1⟩]),
       (546, splitter), (547, splitter), (548, packer), (549, packer)] := by rfl

set_option maxHeartbeats 800000 in
/-- Both output traversals succeed, including every child interface crossing.
The only slice simplification needed is division by one at the LSB. -/
theorem graph_evaluation (c : Config) (a : Word c.inputWidthA) (b : Word c.inputWidthB) :
    graphValue c a b = some (evalPacking (generate c) (evalConversion (generate c)
      (evalArithmetic (generate c) (decodeInputs c a b)))) := by
  let x : Components := ⟨highSigned c.width c.inputWidthA a.val, lowSigned c.width (a.val / 1),
    highSigned c.width c.inputWidthB b.val, lowSigned c.width (b.val / 1)⟩
  change some (evalPacking (generate c) (evalConversion (generate c)
    (evalArithmetic (generate c) x))) = _
  simp only [x, Nat.div_one]
  rfl

/-- CASPER-383. Each full-precision numerator reaches its own half-scale,
nearest-even conversion and W-bit residue, before the output permutation. -/
theorem arithmetic_lanes (c : Config) (x : Components) :
    let raw := evalArithmetic (generate c) x
    let bits := evalConversion (generate c) raw
    let rounded := fun z => (halfEven z % (2 : Int) ^ c.width).toNat
    (raw .add = x.ar + x.br ∧ bits .add = rounded (x.ar + x.br)) ∧
    (raw .sub = x.br - x.ar ∧ bits .sub = rounded (x.br - x.ar)) ∧
    (raw .sub2 = x.ai - x.bi ∧ bits .sub2 = rounded (x.ai - x.bi)) ∧
    (raw .add3 = x.ai + x.bi ∧ bits .add3 = rounded (x.ai + x.bi)) := by
  exact ⟨⟨rfl, convertBits_eq _ _⟩, ⟨rfl, convertBits_eq _ _⟩,
         ⟨rfl, convertBits_eq _ _⟩, ⟨rfl, convertBits_eq _ _⟩⟩

theorem format_contract (c : Config) :
    componentFormat c = ⟨c.width, true, (c.width : Int) - 1⟩ ∧
    arithmeticFormat c = ⟨c.width + 1, true, (c.width : Int) - 1⟩ ∧
    scaledFormat c = ⟨c.width + 1, true, c.width⟩ ∧
    outputFormat c = ⟨2 * c.width, false, 0⟩ := ⟨rfl, rfl, rfl, rfl⟩

theorem circuit_value (c : Config) (a : Word c.inputWidthA) (b : Word c.inputWidthB) :
    evalPacking (generate c) (evalConversion (generate c)
      (evalArithmetic (generate c) (decodeInputs c a b))) = contractValue c a b := by
  simp [evalPacking, evalConversion, evalArithmetic, evalNode, readComponent,
    generate, decodeInputs, contractValue, pack, convertBits_eq]

theorem ingress_contract (c : Config) (t : Nat) (u : Sample c) :
    ((ingress c t u).map (mapTag (evalConversion (generate c)))).map
      (mapTag (evalPacking (generate c))) = contractAt c t u := by
  cases u with
  | mk a b =>
    cases a <;> cases b <;>
      simp [ingress, contractAt, mapTag, circuit_value]

/-- Both public words have exactly the source's 2W-bit unsigned packing range. -/
theorem output_width (c : Config) (a : Word c.inputWidthA) (b : Word c.inputWidthB) :
    (contractValue c a b).plus < 2 ^ (2 * c.width) ∧
    (contractValue c a b).minus < 2 ^ (2 * c.width) := by
  rw [← circuit_value]
  constructor <;> exact pack_converted_bound _ _ _

/-- Decoding every output component yields the independently rounded and
wrapped signed value. There is no silently omitted imaginary or second port. -/
theorem output_decoded (c : Config) (a : Word c.inputWidthA) (b : Word c.inputWidthB) :
    let x := decodeInputs c a b
    let o := contractValue c a b
    Fixed.ofBits true c.width (unpackHi c.width o.plus) =
      signedWrap c.width (halfEven (x.ar + x.br)) ∧
    Fixed.ofBits true c.width (unpackLo c.width o.plus) =
      signedWrap c.width (halfEven (x.ai - x.bi)) ∧
    Fixed.ofBits true c.width (unpackHi c.width o.minus) =
      signedWrap c.width (halfEven (x.ai + x.bi)) ∧
    Fixed.ofBits true c.width (unpackLo c.width o.minus) =
      signedWrap c.width (halfEven (x.br - x.ar)) := by
  dsimp only
  rw [← circuit_value]
  simp only [evalPacking, evalConversion, evalArithmetic, evalNode, readComponent, generate]
  exact ⟨(packed_real_decode _ _ _ c.width_pos).trans (convertCode_eq _ _),
    (packed_imag_decode _ _ _ c.width_pos).trans (convertCode_eq _ _),
    (packed_real_decode _ _ _ c.width_pos).trans (convertCode_eq _ _),
    (packed_imag_decode _ _ _ c.width_pos).trans (convertCode_eq _ _)⟩

theorem signed_slice_bounds (w bits : Nat) (hw : 0 < w) :
    -(2 : Int) ^ (w - 1) ≤ Fixed.ofBits true w (bits % 2 ^ w) ∧
    Fixed.ofBits true w (bits % 2 ^ w) < (2 : Int) ^ (w - 1) := by
  exact Fixed.ofBits_signed_bounds w _ hw (Nat.mod_lt _ (by positivity))

theorem all_input_components_fit (c : Config)
    (a : Word c.inputWidthA) (b : Word c.inputWidthB) (k : Component) :
    -(2 : Int) ^ (c.width - 1) ≤ readComponent (decodeInputs c a b) k ∧
    readComponent (decodeInputs c a b) k < (2 : Int) ^ (c.width - 1) := by
  cases k <;> exact signed_slice_bounds _ _ c.width_pos

/-- The signed W+1-bit full precision nodes do not overflow before conversion. -/
theorem arithmetic_headroom (c : Config)
    (a : Word c.inputWidthA) (b : Word c.inputWidthB) (lane : Lane) :
    -(2 : Int) ^ c.width ≤ evalArithmetic (generate c) (decodeInputs c a b) lane ∧
    evalArithmetic (generate c) (decodeInputs c a b) lane < (2 : Int) ^ c.width := by
  have har := all_input_components_fit c a b .ar
  have hai := all_input_components_fit c a b .ai
  have hbr := all_input_components_fit c a b .br
  have hbi := all_input_components_fit c a b .bi
  cases lane
  · exact (full_precision_bounds c.width c.width_pos _ _ har hbr).1
  · exact (full_precision_bounds c.width c.width_pos _ _ hbr har).2
  · exact (full_precision_bounds c.width c.width_pos _ _ hai hbi).2
  · exact (full_precision_bounds c.width c.width_pos _ _ hai hbi).1

/-- Equal inherited and component widths make the two source slices overlap. -/
theorem overlapping_slices (w bits : Nat) : highSigned w w bits = lowSigned w bits := by
  simp [highSigned, lowSigned]

def zeroWord (m : Nat) : Word m := ⟨0, by positivity⟩

def zeroSample (c : Config) : Sample c := ⟨some (zeroWord _), some (zeroWord _)⟩

theorem zero_value (c : Config) :
    contractValue c (zeroWord _) (zeroWord _) = ⟨0, 0⟩ := by
  simp [contractValue, zeroWord, highSigned, lowSigned, Fixed.ofBits, halfEven]

/-- W=2, a=(1,1), b=(-2,-2): this exposes wrap and nonconventional port labels.
At this endpoint positive and negative rounded codes share the same wire bits. -/
theorem source_wiring_witness :
    contractValue (canonical 2 0 (by decide)) ⟨5, by decide⟩ ⟨10, by decide⟩ =
      ⟨2, 2⟩ := by
  norm_num [contractValue, canonical, highSigned, lowSigned, Fixed.ofBits, halfEven]

/-- Conventional half-scaled complex sum would have imaginary code 0 here;
the source instead emits 2 because it subtracts the imaginary components. -/
theorem not_conventional_sum :
    (contractValue (canonical 2 0 (by decide)) ⟨5, by decide⟩ ⟨10, by decide⟩).plus ≠ 0 := by
  rw [source_wiring_witness]
  decide

/-- The no-wrap example goes through both public graph outputs. The
numerators 2 and -2 yield codes 1 and -1 after halving. -/
theorem subtraction_sign_witness (L : Nat) :
    let c := canonical 3 L (by decide)
    let a : Word c.inputWidthA := ⟨16, by change 16 < 2 ^ 6; decide⟩
    let b : Word c.inputWidthB := ⟨0, by change 0 < 2 ^ 6; decide⟩
    let o : Output := ⟨8, 7⟩
    graphValue c a b = some o ∧
    Fixed.ofBits true 3 (unpackHi 3 o.plus) = 1 ∧
    Fixed.ofBits true 3 (unpackLo 3 o.minus) = -1 := by
  dsimp only
  rw [graph_evaluation, circuit_value]
  norm_num [contractValue, canonical, highSigned, lowSigned, Fixed.ofBits, halfEven,
    unpackHi, unpackLo]

theorem adapter_boundary_witnesses :
    resolve ⟨0, -1, 0, 0⟩ = .error .nonpositiveBitWidth ∧
    resolve ⟨1, -1, 0, 0⟩ = .error .negativeLatency ∧
    resolve ⟨1, 0, 0, 0⟩ = .error .inputTooNarrowA ∧
    resolve ⟨1, 0, 1, 0⟩ = .error .inputTooNarrowB := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Casper.ComplexAddSub
