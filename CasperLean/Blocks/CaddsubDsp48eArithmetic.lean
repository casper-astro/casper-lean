/- Arithmetic and packing of the pinned caddsub_dsp48e drawing.
The execution path uses the repository's primitive fixed-point semantics. The
public specification below uses explicit quotient/remainder formulas and never
calls realign, cast, dspTwo24 or datapath. -/
import CasperLean.Core.Netlist
import CasperLean.Core.FixedProofs

namespace Casper.CaddsubDsp48e

open Casper.HW
open Casper.Fixed

inductive Rounding | truncate | roundInf | roundEven
  deriving DecidableEq, Repr

inductive Overflow | wrap | saturate | flagError
  deriving DecidableEq, Repr

structure CastCfg where
  width : Nat
  bp : Int
  rounding : Rounding
  overflow : Overflow
  deriving DecidableEq, Repr

def Rounding.quant : Rounding → Quant
  | .truncate => .truncate
  | .roundInf => .roundInf
  | .roundEven => .roundEven

def outputTy (cfg : CastCfg) : Ty :=
  { w := cfg.width, arith := .signed, bp := cfg.bp }

/-- The four input converts are forced signed, 24 bits, truncate and wrap. -/
def realign (tmpBP : Int) (v : TV) : Nat :=
  toBits 24 (fit .wrap true 24 (requant .truncate v.val v.ty.bp tmpBP))

def pack (re im : Nat) : Nat := re * 2^24 + im
def highLane (packed : Nat) : Nat := packed / 2^24 % 2^24
def lowLane (packed : Nat) : Nat := packed % 2^24
def sliceA (packed : Nat) : Nat := packed / 2^18 % 2^30
def sliceB (packed : Nat) : Nat := packed % 2^18
def joinAB (a b : Nat) : Nat := a * 2^18 + b

def laneOp (subtract : Bool) (c x : Nat) : Nat :=
  toBits 24 (if subtract then ofBits true 24 c - ofBits true 24 x
    else ofBits true 24 c + ofBits true 24 x)

/-- A represented TWO24 primitive: the packed C and A:B operands are decoded
as two separate 24-bit lanes. No carry crosses the lane boundary. -/
def dspTwo24 (subtract : Bool) (c a b : Nat) : Nat :=
  let x := joinAB a b
  pack (laneOp subtract (highLane c) (highLane x))
    (laneOp subtract (lowLane c) (lowLane x))

/-- Error is a simulation outcome, not an extra hardware output port. -/
def checkedFit (cfg : CastCfg) (z : Int) : Except String Int :=
  match cfg.overflow with
  | .wrap => .ok (fit .wrap true cfg.width z)
  | .saturate => .ok (fit .saturate true cfg.width z)
  | .flagError =>
    if lo true cfg.width ≤ z ∧ z ≤ hi true cfg.width then .ok z
    else .error "caddsub_dsp48e: output conversion overflow"

def cast (cfg : CastCfg) (tmpBP : Int) (raw24 : Nat) : Except String TV := do
  let z ← checkedFit cfg
    (requant cfg.rounding.quant (ofBits true 24 raw24) tmpBP cfg.bp)
  pure ⟨outputTy cfg, toBits cfg.width z⟩

def castPair (cfg : CastCfg) (tmpBP : Int) (packed : Nat) :
    Except String (TV × TV) := do
  let re ← cast cfg tmpBP (highLane packed)
  let im ← cast cfg tmpBP (lowLane packed)
  pure (re, im)

/-- Combinational datapath between the input and output registers. -/
def datapath (subtract : Bool) (cfg : CastCfg) (tmpBP : Int)
    (ar ai br bi : TV) : Except String (TV × TV) :=
  let c := pack (realign tmpBP ar) (realign tmpBP ai)
  let x := pack (realign tmpBP br) (realign tmpBP bi)
  castPair cfg tmpBP (dspTwo24 subtract c (sliceA x) (sliceB x))

/- Independent public numerical specification. -/

def signedSpec (width raw : Nat) : Int :=
  if width = 0 then raw
  else if raw < 2^(width-1) then raw else (raw : Int) - 2^width

def inputSpec (v : TV) : Int :=
  if v.ty.arith = .signed ∧ ¬v.ty.bool then signedSpec v.ty.w v.bits
  else v.bits

/-- Floor quotient and nonnegative Euclidean remainder determine every tie. -/
def roundingSpec (mode : Rounding) (x : Int) (discard : Nat) : Int :=
  let d := (2 : Int)^discard
  let k := x / d
  let r := x % d
  match mode with
  | .truncate => k
  | .roundInf =>
    if 2*r < d then k else if d < 2*r then k+1
    else if 0 ≤ x then k+1 else k
  | .roundEven =>
    if 2*r < d then k else if d < 2*r then k+1 else k+k%2

def scaleSpec (mode : Rounding) (x : Int) (bpIn bpOut : Int) : Int :=
  if bpIn ≤ bpOut then x * 2^(bpOut-bpIn).toNat
  else roundingSpec mode x (bpIn-bpOut).toNat

def realignSpec (tmpBP : Int) (v : TV) : Nat :=
  (scaleSpec .truncate (inputSpec v) v.ty.bp tmpBP % (2 : Int)^24).toNat

def laneSpec (subtract : Bool) (c x : Nat) : Nat :=
  ((if subtract then signedSpec 24 c - signedSpec 24 x
    else signedSpec 24 c + signedSpec 24 x) % (2 : Int)^24).toNat

def overflowSpec (cfg : CastCfg) (z : Int) : Except String Int :=
  let lower := -(2 : Int)^(cfg.width-1)
  let upper := (2 : Int)^(cfg.width-1)-1
  match cfg.overflow with
  | .wrap =>
    let r := z % (2 : Int)^cfg.width
    .ok (if (2 : Int)^(cfg.width-1) ≤ r then r-2^cfg.width else r)
  | .saturate => .ok (max lower (min upper z))
  | .flagError =>
    if lower ≤ z ∧ z ≤ upper then .ok z
    else .error "caddsub_dsp48e: output conversion overflow"

def castSpec (cfg : CastCfg) (tmpBP : Int) (raw24 : Nat) : Except String TV := do
  let z ← overflowSpec cfg
    (scaleSpec cfg.rounding (signedSpec 24 raw24) tmpBP cfg.bp)
  pure ⟨{ w := cfg.width, arith := .signed, bp := cfg.bp },
    (z % (2 : Int)^cfg.width).toNat⟩

def arithmeticSpec (subtract : Bool) (cfg : CastCfg) (tmpBP : Int)
    (ar ai br bi : TV) : Except String (TV × TV) := do
  let re ← castSpec cfg tmpBP (laneSpec subtract (realignSpec tmpBP ar) (realignSpec tmpBP br))
  let im ← castSpec cfg tmpBP (laneSpec subtract (realignSpec tmpBP ai) (realignSpec tmpBP bi))
  pure (re, im)

theorem signed_decode_correct (width raw : Nat) :
    ofBits true width raw = signedSpec width raw := by
  by_cases hw : width = 0
  · simp [hw, ofBits, signedSpec]
  · have hp : 0 < width := Nat.pos_of_ne_zero hw
    by_cases hr : raw < 2^(width-1)
    · simp [ofBits, signedSpec, hw, hr, Nat.not_le.mpr hr]
    · simp [ofBits, signedSpec, hw, hp, hr, Nat.le_of_not_gt hr]

theorem input_decode_correct (v : TV) : v.val = inputSpec v := by
  unfold TV.val inputSpec
  by_cases h : v.ty.arith = .signed ∧ ¬v.ty.bool
  · simp [h, signed_decode_correct]
  · simp only [ofBits]
    rw [ite_eq_right (fun hc => h (of_decide_eq_true hc.1)), ite_eq_right h]

theorem rounding_correct (mode : Rounding) (x : Int) (discard : Nat) :
    round mode.quant x discard = roundingSpec mode x discard := by
  cases mode <;> simp [Rounding.quant, Fixed.round, roundingSpec]

theorem requant_correct (mode : Rounding) (x bpIn bpOut : Int) :
    requant mode.quant x bpIn bpOut = scaleSpec mode x bpIn bpOut := by
  simp only [requant, scaleSpec, rounding_correct]

theorem toBits_fit_wrap (width : Nat) (z : Int) :
    toBits width (fit .wrap true width z) = toBits width z := by
  simp only [fit, true_and]
  split_ifs <;> simp [toBits, Int.sub_emod_right]

theorem realign_correct (tmpBP : Int) (v : TV) :
    realign tmpBP v = realignSpec tmpBP v := by
  rw [realign, toBits_fit_wrap]
  change (requant Rounding.truncate.quant v.val v.ty.bp tmpBP % (2 : Int)^24).toNat = _
  rw [requant_correct, input_decode_correct]
  rfl

theorem realign_lt (tmpBP : Int) (v : TV) : realign tmpBP v < 2^24 :=
  toBits_lt 24 _

/-- The input operation is exactly the existing combinational Convert primitive,
with the signed/24-bit/truncate/wrap parameters drawn by the initializer. -/
theorem realign_primitive (tmpBP : Int) (v : TV) :
    Prim.evalComb (.xconvert .signed 24 tmpBP .truncate .wrap 0) [v] =
      some ⟨{ w := 24, arith := .signed, bp := tmpBP }, realign tmpBP v⟩ := by
  rfl

theorem signed24_value (tmpBP : Int) (raw : Nat) :
    (⟨{ w := 24, arith := .signed, bp := tmpBP }, raw⟩ : TV).val =
      signedSpec 24 raw := by
  simpa [TV.val] using signed_decode_correct 24 raw

theorem pack_lt (re im : Nat) (hr : re < 2^24) (hi : im < 2^24) :
    pack re im < 2^48 := by
  norm_num [pack] at *
  omega

theorem highLane_pack (re im : Nat) (hr : re < 2^24) (hi : im < 2^24) :
    highLane (pack re im) = re := by
  norm_num [pack, highLane] at *
  omega

theorem lowLane_pack (re im : Nat) (hi : im < 2^24) :
    lowLane (pack re im) = im := by
  norm_num [pack, lowLane] at *
  omega

theorem split_join (packed : Nat) (h : packed < 2^48) :
    joinAB (sliceA packed) (sliceB packed) = packed := by
  norm_num [joinAB, sliceA, sliceB] at *
  omega

theorem splitA_width (packed : Nat) : sliceA packed < 2^30 :=
  Nat.mod_lt _ (by positivity)

theorem splitB_width (packed : Nat) : sliceB packed < 2^18 :=
  Nat.mod_lt _ (by positivity)

theorem laneOp_lt (subtract : Bool) (c x : Nat) : laneOp subtract c x < 2^24 :=
  toBits_lt 24 _

theorem laneOp_correct (subtract : Bool) (c x : Nat) :
    laneOp subtract c x = laneSpec subtract c x := by
  simp only [laneOp, laneSpec, signed_decode_correct, toBits]

theorem dspTwo24_packed (subtract : Bool) (cr ci xr xi : Nat)
    (hcr : cr < 2^24) (hci : ci < 2^24) (hxr : xr < 2^24) (hxi : xi < 2^24) :
    dspTwo24 subtract (pack cr ci) (sliceA (pack xr xi)) (sliceB (pack xr xi)) =
      pack (laneOp subtract cr xr) (laneOp subtract ci xi) := by
  simp only [dspTwo24, split_join _ (pack_lt xr xi hxr hxi),
    highLane_pack cr ci hcr hci, lowLane_pack cr ci hci,
    highLane_pack xr xi hxr hxi, lowLane_pack xr xi hxi]

theorem dspTwo24_width (subtract : Bool) (c a b : Nat) :
    dspTwo24 subtract c a b < 2^48 :=
  pack_lt _ _ (laneOp_lt _ _ _) (laneOp_lt _ _ _)

theorem dspTwo24_zero (subtract : Bool) : dspTwo24 subtract 0 0 0 = 0 := by
  cases subtract <;> norm_num [dspTwo24, joinAB, highLane, lowLane, laneOp, pack, ofBits, toBits]

theorem overflow_correct (cfg : CastCfg) (z : Int) :
    checkedFit cfg z = overflowSpec cfg z := by
  cases cfg.overflow <;> simp [checkedFit, overflowSpec, fit, lo, hi]

theorem cast_correct (cfg : CastCfg) (tmpBP : Int) (raw24 : Nat) :
    cast cfg tmpBP raw24 = castSpec cfg tmpBP raw24 := by
  simp only [cast, castSpec, signed_decode_correct, requant_correct,
    overflow_correct, outputTy, toBits]

theorem castPair_pack (cfg : CastCfg) (tmpBP : Int) (re im : Nat)
    (hr : re < 2^24) (hi : im < 2^24) :
    castPair cfg tmpBP (pack re im) = (do
      let r ← cast cfg tmpBP re
      let i ← cast cfg tmpBP im
      pure (r, i)) := by
  simp only [castPair, highLane_pack re im hr hi, lowLane_pack re im hi]

/-- Every input type/value, rounding/overflow mode and resolved binary point is
quantified. The right side has no packing, slicing or executable datapath calls. -/
theorem datapath_correct (subtract : Bool) (cfg : CastCfg) (tmpBP : Int)
    (ar ai br bi : TV) :
    datapath subtract cfg tmpBP ar ai br bi =
      arithmeticSpec subtract cfg tmpBP ar ai br bi := by
  dsimp only [datapath]
  rw [dspTwo24_packed subtract _ _ _ _ (realign_lt tmpBP ar) (realign_lt tmpBP ai)
    (realign_lt tmpBP br) (realign_lt tmpBP bi)]
  rw [castPair_pack _ _ _ _ (laneOp_lt _ _ _) (laneOp_lt _ _ _)]
  simp only [cast_correct, laneOp_correct, realign_correct, arithmeticSpec]

theorem checkedFit_bounds (cfg : CastCfg) (z y : Int) (hw : 0 < cfg.width)
    (h : checkedFit cfg z = .ok y) :
    -(2 : Int)^(cfg.width-1) ≤ y ∧ y < (2 : Int)^(cfg.width-1) := by
  cases ho : cfg.overflow with
  | wrap =>
    simp [checkedFit, ho] at h
    subst y
    exact fit_signed_bounds .wrap _ _ hw
  | saturate =>
    simp [checkedFit, ho] at h
    subst y
    exact fit_signed_bounds .saturate _ _ hw
  | flagError =>
    simp only [checkedFit, ho] at h
    split_ifs at h with hz
    · cases h
      simp only [lo, hi, ↓reduceIte] at hz
      omega

/-- Successful conversion always has exactly the configured signed metadata
and a bounded raw word; decoding recovers the actual fitted integer. -/
theorem cast_success (cfg : CastCfg) (tmpBP : Int) (raw24 : Nat) (v : TV)
    (hw : 0 < cfg.width) (h : cast cfg tmpBP raw24 = .ok v) :
    v.ty = outputTy cfg ∧ v.bits < 2^cfg.width ∧
      ∃ z : Int, checkedFit cfg
        (requant cfg.rounding.quant (ofBits true 24 raw24) tmpBP cfg.bp) = .ok z ∧
        v.val = z ∧ -(2 : Int)^(cfg.width-1) ≤ z ∧ z < (2 : Int)^(cfg.width-1) := by
  unfold cast at h
  cases hf : checkedFit cfg (requant cfg.rounding.quant (ofBits true 24 raw24) tmpBP cfg.bp) with
  | error e => simp [hf] at h
  | ok z =>
    simp [hf] at h
    subst v
    obtain ⟨hl, hu⟩ := checkedFit_bounds cfg _ z hw hf
    refine ⟨rfl, toBits_lt _ _, z, rfl, ?_, hl, hu⟩
    simpa [TV.val, outputTy] using ofBits_toBits_signed cfg.width z hw hl hu

theorem requant_zero (mode : Rounding) (bpIn bpOut : Int) :
    requant mode.quant 0 bpIn bpOut = 0 := by
  have hp : (0 : Int) < 2^(bpIn-bpOut).toNat := by positivity
  cases mode <;> simp [requant, Rounding.quant, Fixed.round, hp]

theorem checkedFit_zero (cfg : CastCfg) : checkedFit cfg 0 = .ok 0 := by
  have hp : (0 : Int) < 2^(cfg.width-1) := by positivity
  have hlo : -(2 : Int)^(cfg.width-1) ≤ 0 := by omega
  have h1 : (1 : Int) ≤ 2^(cfg.width-1) := by omega
  cases ho : cfg.overflow <;>
    simp [checkedFit, ho, fit, lo, hi, not_le.mpr hp, hlo, h1]

theorem cast_zero (cfg : CastCfg) (tmpBP : Int) :
    cast cfg tmpBP 0 = .ok ⟨outputTy cfg, 0⟩ := by
  simp only [cast, show ofBits true 24 0 = 0 by norm_num [ofBits], requant_zero,
    checkedFit_zero]
  simp [toBits]

theorem castPair_zero (cfg : CastCfg) (tmpBP : Int) :
    castPair cfg tmpBP 0 = .ok (⟨outputTy cfg, 0⟩, ⟨outputTy cfg, 0⟩) := by
  simp [castPair, highLane, lowLane, cast_zero]
  rfl

theorem realign_zero (tmpBP : Int) (ty : Ty) :
    realign tmpBP ⟨ty, 0⟩ = 0 := by
  have hval : (⟨ty, 0⟩ : TV).val = 0 := by simp [TV.val, ofBits]
  unfold realign
  rw [hval, show requant .truncate 0 ty.bp tmpBP = 0 from requant_zero .truncate _ _]
  norm_num [fit, toBits]

theorem datapath_zero (subtract : Bool) (cfg : CastCfg) (tmpBP : Int)
    (ar ai br bi : Ty) :
    datapath subtract cfg tmpBP ⟨ar, 0⟩ ⟨ai, 0⟩ ⟨br, 0⟩ ⟨bi, 0⟩ =
      .ok (⟨outputTy cfg, 0⟩, ⟨outputTy cfg, 0⟩) := by
  simp [datapath, realign_zero, pack, sliceA, sliceB, dspTwo24_zero, castPair_zero]

/-- Half-way examples distinguish all three public rounding choices. -/
theorem rounding_witnesses :
    roundingSpec .truncate 3 1 = 1 ∧ roundingSpec .roundInf 3 1 = 2 ∧
    roundingSpec .roundEven 5 1 = 2 ∧ roundingSpec .roundInf 5 1 = 3 ∧
    roundingSpec .roundInf (-5) 1 = -3 ∧ roundingSpec .roundEven (-5) 1 = -2 := by
  norm_num [roundingSpec]

/-- A low-lane carry cannot increment the real component. -/
theorem no_cross_lane_carry_witness :
    dspTwo24 false (pack 1 16777215) (sliceA (pack 0 1)) (sliceB (pack 0 1)) = pack 1 0 := by
  norm_num [dspTwo24, pack, sliceA, sliceB, joinAB, highLane, lowLane, laneOp, ofBits, toBits]

/-- Subtraction is first operand minus second, independently in both lanes. -/
theorem subtraction_order_witness :
    dspTwo24 true (pack 9 3) (sliceA (pack 4 8)) (sliceB (pack 4 8)) = pack 5 16777211 := by
  norm_num [dspTwo24, pack, sliceA, sliceB, joinAB, highLane, lowLane, laneOp, ofBits, toBits]

end Casper.CaddsubDsp48e
