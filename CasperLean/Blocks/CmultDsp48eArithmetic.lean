import CasperLean.Blocks.CmultDsp48eConfig

/-!
# Executable fixed-point and four-DSP arithmetic

Every public scalar is an integer code with an arbitrary integer binary point;
its numeric interpretation is `code * 2^(-binPt)`. Input realign converters floor
rescale and signed-wrap each scalar independently. The independent polynomial
then specifies ordinary or right-conjugated multiplication. Executable DSP stages
instead compute four products and combine the two PCOUT/PCIN paths, using signed
48-bit primitive arithmetic. Their equality is proved, including internal
headroom. The two output converters use the initialized popup selections.
-/

namespace Casper.CmultDsp48e

structure Scalar where
  code : Int
  binPt : Int
  deriving DecidableEq, Repr

structure Inputs where
  ar : Scalar
  ai : Scalar
  br : Scalar
  bi : Scalar
  deriving DecidableEq, Repr

structure Operands where
  ar : Int
  ai : Int
  br : Int
  bi : Int
  deriving DecidableEq, Repr

structure Pair where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def pow2 (n : Nat) : Int := (2 ^ n : Nat)

/-- Centered Euclidean remainder; width zero has the unique code zero. -/
def wrap (width : Nat) (z : Int) : Int := Int.bmod z (2 ^ width)

/-- Source Truncate means dropping low bits, hence floor division for negative
codes too. Increasing the binary point is exact multiplication by a power of two. -/
def rescale (fromBP toBP : Int) (z : Int) : Int :=
  if toBP ≤ fromBP then z / pow2 (fromBP - toBP).toNat
  else z * pow2 (toBP - fromBP).toNat

def normalize (c : Cfg) (x : Inputs) : Operands :=
  ⟨wrap c.aWidth (rescale x.ar.binPt c.aBP x.ar.code),
   wrap c.aWidth (rescale x.ai.binPt c.aBP x.ai.code),
   wrap c.bWidth (rescale x.br.binPt c.bBP x.br.code),
   wrap c.bWidth (rescale x.bi.binPt c.bBP x.bi.code)⟩

/-- Public specification: direct complex arithmetic, independent of DSP stages. -/
def polynomial (conjugated : Bool) (x : Operands) : Pair :=
  if conjugated then
    ⟨x.ar * x.br + x.ai * x.bi, x.ai * x.br - x.ar * x.bi⟩
  else
    ⟨x.ar * x.br - x.ai * x.bi, x.ar * x.bi + x.ai * x.br⟩

/-- DSP2 and DSP0 multiplier registers respectively. -/
def firstMul (x : Operands) : Pair :=
  ⟨wrap 48 (x.ar * x.br), wrap 48 (x.ar * x.bi)⟩

/-- DSP2 always adds to zero; DSP0 ALUMODE3 negates for conjugation. -/
def firstAlu (c : Cfg) (p : Pair) : Pair :=
  ⟨p.re, if c.conjugated then wrap 48 (-p.im) else p.im⟩

/-- DSP3 and DSP1 multiplier registers respectively. -/
def secondMul (x : Operands) : Pair :=
  ⟨wrap 48 (x.ai * x.bi), wrap 48 (x.ai * x.br)⟩

/-- DSP3 chooses PCIN plus/minus its product; DSP1 always adds. -/
def joinAlu (c : Cfg) (pcin product : Pair) : Pair :=
  ⟨wrap 48 (pcin.re + if c.conjugated then product.re else -product.re),
   wrap 48 (pcin.im + product.im)⟩

def hardware (c : Cfg) (x : Operands) : Pair :=
  joinAlu c (firstAlu c (firstMul x)) (secondMul x)

/-- Round a signed quotient to nearest using the lower neighbour and a
nonnegative remainder. The infinity tie goes away from zero. -/
def nearest (even : Bool) (z d : Int) : Int :=
  let lo := z / d
  let twice := 2 * (z % d)
  if twice < d then lo
  else if d < twice then lo + 1
  else if (if even then lo % 2 == 0 else z < 0) then lo else lo + 1

def quantize (mode : String) (src dst : Nat) (z : Int) : Int :=
  if dst < src then
    let d := pow2 (src - dst)
    if mode = "Round  (unbiased: +/- Inf)" then nearest false z d
    else if mode = "Round  (unbiased: Even Values)" then nearest true z d
    else rescale src dst z
  else rescale src dst z

def limitCode (mode : String) (w : Nat) (z : Int) : Int :=
  if mode = "Saturate" then max (-pow2 (w - 1)) (min (pow2 (w - 1) - 1) z)
  else wrap w z

/-- A flagged event carries a diagnostic residue. No valid numerical result
is claimed for the offending component. -/
def flagCode (mode : String) (w : Nat) (z : Int) : Bool :=
  mode == "Flag as error" && (z < -pow2 (w - 1) || pow2 (w - 1) ≤ z)

def quantized (c : Cfg) (z : Int) : Int :=
  quantize (castQuantization c) (c.aBP + c.bBP) (outBP c) z

def cast (c : Cfg) (p : Pair) : Pair :=
  ⟨limitCode (castOverflow c) (outWidth c) (quantized c p.re),
   limitCode (castOverflow c) (outWidth c) (quantized c p.im)⟩

def castErrors (c : Cfg) (p : Pair) : Bool × Bool :=
  (flagCode (castOverflow c) (outWidth c) (quantized c p.re),
   flagCode (castOverflow c) (outWidth c) (quantized c p.im))

def SignedRange (width : Nat) (z : Int) : Prop :=
  -pow2 (width - 1) ≤ z ∧ z < pow2 (width - 1)

def Bounded (c : Cfg) (x : Operands) : Prop :=
  SignedRange c.aWidth x.ar ∧ SignedRange c.aWidth x.ai ∧
  SignedRange c.bWidth x.br ∧ SignedRange c.bWidth x.bi

def productLimit (c : Cfg) : Nat := 2 ^ ((c.aWidth - 1) + (c.bWidth - 1))

@[simp] theorem wrap_zero_width (z : Int) : wrap 0 z = 0 := by simp [wrap]

@[simp] theorem wrap_idempotent (width : Nat) (z : Int) :
    wrap width (wrap width z) = wrap width z := by simp [wrap]

@[simp] theorem rescale_same (bp z : Int) : rescale bp bp z = z := by
  simp [rescale, pow2]

theorem wrap_range (width : Nat) (z : Int) (hw : 0 < width) :
    SignedRange width (wrap width z) := by
  cases width with
  | zero => omega
  | succ w =>
    have hlo := Int.le_bmod (x := z) (m := 2 ^ (w + 1)) (Nat.two_pow_pos _)
    have hhi := Int.bmod_lt (x := z) (m := 2 ^ (w + 1)) (Nat.two_pow_pos _)
    simp only [wrap, SignedRange, pow2, Nat.add_sub_cancel, Nat.pow_succ] at *
    omega

theorem wrap_identity (width : Nat) (z : Int) (hw : 0 < width)
    (hz : SignedRange width z) : wrap width z = z := by
  cases width with
  | zero => omega
  | succ w =>
    apply Int.bmod_eq_of_le
    · simp only [SignedRange, pow2, Nat.add_sub_cancel] at hz
      rw [Nat.pow_succ]
      omega
    · simp only [SignedRange, pow2, Nat.add_sub_cancel] at hz
      rw [Nat.pow_succ]
      omega

theorem normalized_bounds (c : Cfg) (h : Valid c) (x : Inputs) :
    Bounded c (normalize c x) := by
  rcases h with ⟨ha, _, hb, _, _⟩
  exact ⟨wrap_range _ _ (by omega), wrap_range _ _ (by omega),
    wrap_range _ _ (by omega), wrap_range _ _ (by omega)⟩

private theorem natAbs_le_of_range (width : Nat) (z : Int) (h : SignedRange width z) :
    z.natAbs ≤ 2 ^ (width - 1) := by
  have hz := Int.natAbs_eq z
  simp only [SignedRange, pow2] at h
  rcases hz with hz | hz <;> omega

private theorem range_of_natAbs_lt (width : Nat) (z : Int)
    (h : z.natAbs < 2 ^ (width - 1)) : SignedRange width z := by
  have hz := Int.natAbs_eq z
  simp only [SignedRange, pow2]
  rcases hz with hz | hz <;> constructor <;> omega

private theorem range_mono (w v : Nat) (z : Int) (hw : w ≤ v)
    (hz : SignedRange w z) : SignedRange v z := by
  have hp := Nat.pow_le_pow_of_le (a := 2) (by decide) (by omega : w - 1 ≤ v - 1)
  simp only [SignedRange, pow2] at *
  constructor <;> omega

/-- Pre-DSP signed conversions and the multiplier's 25/18-bit interpretation
preserve every normalized code, including the most-negative input values. -/
theorem normalized_sign_extension (c : Cfg) (h : Valid c) (x : Inputs) :
    wrap 30 (normalize c x).ar = (normalize c x).ar ∧
    wrap 30 (normalize c x).ai = (normalize c x).ai ∧
    wrap 25 (normalize c x).ar = (normalize c x).ar ∧
    wrap 25 (normalize c x).ai = (normalize c x).ai ∧
    wrap 18 (normalize c x).br = (normalize c x).br ∧
    wrap 18 (normalize c x).bi = (normalize c x).bi := by
  rcases normalized_bounds c h x with ⟨har, hai, hbr, hbi⟩
  rcases h with ⟨ha, hma, hb, hmb, _⟩
  exact ⟨wrap_identity _ _ (by decide) (range_mono _ _ _ (by omega) har),
    wrap_identity _ _ (by decide) (range_mono _ _ _ (by omega) hai),
    wrap_identity _ _ (by decide) (range_mono _ _ _ hma har),
    wrap_identity _ _ (by decide) (range_mono _ _ _ hma hai),
    wrap_identity _ _ (by decide) (range_mono _ _ _ hmb hbr),
    wrap_identity _ _ (by decide) (range_mono _ _ _ hmb hbi)⟩

private theorem product_abs_bounds (c : Cfg) (x : Operands) (h : Bounded c x) :
    (x.ar * x.br).natAbs ≤ productLimit c ∧
    (x.ar * x.bi).natAbs ≤ productLimit c ∧
    (x.ai * x.bi).natAbs ≤ productLimit c ∧
    (x.ai * x.br).natAbs ≤ productLimit c := by
  rcases h with ⟨har, hai, hbr, hbi⟩
  have ar := natAbs_le_of_range _ _ har
  have ai := natAbs_le_of_range _ _ hai
  have br := natAbs_le_of_range _ _ hbr
  have bi := natAbs_le_of_range _ _ hbi
  simp only [productLimit, Nat.pow_add, Int.natAbs_mul]
  exact ⟨Nat.mul_le_mul ar br, Nat.mul_le_mul ar bi,
    Nat.mul_le_mul ai bi, Nat.mul_le_mul ai br⟩

private theorem polynomial_abs_bounds (c : Cfg) (x : Operands) (h : Bounded c x) :
    (polynomial c.conjugated x).re.natAbs ≤ productLimit c + productLimit c ∧
    (polynomial c.conjugated x).im.natAbs ≤ productLimit c + productLimit c := by
  rcases product_abs_bounds c x h with ⟨p0, p1, p2, p3⟩
  have radd := Int.natAbs_add_le (x.ar * x.br) (x.ai * x.bi)
  have rsub := Int.natAbs_sub_le (x.ar * x.br) (x.ai * x.bi)
  have iadd := Int.natAbs_add_le (x.ar * x.bi) (x.ai * x.br)
  have isub := Int.natAbs_sub_le (x.ai * x.br) (x.ar * x.bi)
  cases c.conjugated <;> simp [polynomial] <;> constructor <;> omega

private theorem twice_product_limit (c : Cfg) :
    productLimit c + productLimit c = 2 ^ ((c.aWidth - 1) + (c.bWidth - 1) + 1) := by
  simp [productLimit, Nat.pow_succ, Nat.mul_two]

private theorem full_limit (c : Cfg) (h : Valid c) :
    productLimit c + productLimit c < 2 ^ (c.aWidth + c.bWidth) := by
  rcases h with ⟨ha, _, hb, _⟩
  rw [twice_product_limit]
  exact Nat.pow_lt_pow_of_lt (by decide) (by omega)

private theorem dsp_limit (c : Cfg) (h : Valid c) :
    productLimit c + productLimit c < 2 ^ 47 := by
  rcases h with ⟨ha, hma, hb, hmb, _⟩
  rw [twice_product_limit]
  exact Nat.pow_lt_pow_of_lt (by decide) (by omega)

/-- Each of the four products fits the signed 43-bit multiplier result, so
passing it through the modeled signed48-bit M/P path loses no bits. -/
theorem product_headroom (c : Cfg) (h : Valid c) (x : Inputs) :
    SignedRange 43 ((normalize c x).ar * (normalize c x).br) ∧
    SignedRange 43 ((normalize c x).ar * (normalize c x).bi) ∧
    SignedRange 43 ((normalize c x).ai * (normalize c x).bi) ∧
    SignedRange 43 ((normalize c x).ai * (normalize c x).br) := by
  have hp : productLimit c < 2 ^ 42 := by
    rcases h with ⟨ha, hma, hb, hmb, _⟩
    unfold productLimit
    exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
  rcases product_abs_bounds c (normalize c x) (normalized_bounds c h x) with
    ⟨p0, p1, p2, p3⟩
  exact ⟨range_of_natAbs_lt _ _ (Nat.lt_of_le_of_lt p0 hp),
    range_of_natAbs_lt _ _ (Nat.lt_of_le_of_lt p1 hp),
    range_of_natAbs_lt _ _ (Nat.lt_of_le_of_lt p2 hp),
    range_of_natAbs_lt _ _ (Nat.lt_of_le_of_lt p3 hp)⟩

theorem full_precision_headroom (c : Cfg) (h : Valid c) (x : Inputs) :
    SignedRange (c.aWidth + c.bWidth + 1) (polynomial c.conjugated (normalize c x)).re ∧
    SignedRange (c.aWidth + c.bWidth + 1) (polynomial c.conjugated (normalize c x)).im := by
  rcases polynomial_abs_bounds c (normalize c x) (normalized_bounds c h x) with ⟨hr, hi⟩
  have hp := full_limit c h
  constructor
  · apply range_of_natAbs_lt
    simpa only [Nat.add_sub_cancel] using Nat.lt_of_le_of_lt hr hp
  · apply range_of_natAbs_lt
    simpa only [Nat.add_sub_cancel] using Nat.lt_of_le_of_lt hi hp

theorem dsp_headroom (c : Cfg) (h : Valid c) (x : Inputs) :
    SignedRange 48 (polynomial c.conjugated (normalize c x)).re ∧
    SignedRange 48 (polynomial c.conjugated (normalize c x)).im := by
  rcases polynomial_abs_bounds c (normalize c x) (normalized_bounds c h x) with ⟨hr, hi⟩
  have hp := dsp_limit c h
  exact ⟨range_of_natAbs_lt _ _ (Nat.lt_of_le_of_lt hr hp),
    range_of_natAbs_lt _ _ (Nat.lt_of_le_of_lt hi hp)⟩

/-- Child composition is unconditional modulo48 bits, including internal wraps;
it is not an assumption about the desired external output. -/
theorem hardware_wrapped_polynomial (c : Cfg) (x : Operands) :
    hardware c x =
      ⟨wrap 48 (polynomial c.conjugated x).re, wrap 48 (polynomial c.conjugated x).im⟩ := by
  cases hc : c.conjugated
  · simp [hardware, firstMul, firstAlu, secondMul, joinAlu, polynomial, hc,
      wrap, Int.add_neg_eq_sub]
  · simp [hardware, firstMul, firstAlu, secondMul, joinAlu, polynomial, hc,
      wrap, Int.bmod_neg_bmod, Int.sub_eq_add_neg, Int.add_comm]

/-- Four-DSP executable arithmetic equals the independent complex polynomial
for every legal family configuration and arbitrary scalar input metadata/codes. -/
theorem dsp_composition (c : Cfg) (h : Valid c) (x : Inputs) :
    hardware c (normalize c x) = polynomial c.conjugated (normalize c x) := by
  rw [hardware_wrapped_polynomial]
  rcases dsp_headroom c h x with ⟨hr, hi⟩
  rw [wrap_identity _ _ (by decide) hr, wrap_identity _ _ (by decide) hi]

theorem full_precision_exact (c : Cfg) (h : Valid c) (x : Inputs)
    (hf : c.fullPrecision = true) :
    let p := polynomial c.conjugated (normalize c x)
    cast c p = p ∧ castErrors c p = (false, false) ∧
    outWidth c = c.aWidth + c.bWidth + 1 ∧ outBP c = c.aBP + c.bBP := by
  rcases full_precision_headroom c h x with ⟨hr, hi⟩
  have hw : 0 < c.aWidth + c.bWidth + 1 := by omega
  have er := wrap_identity _ _ hw hr
  have ei := wrap_identity _ _ hw hi
  simp [cast, castErrors, quantized, quantize, limitCode, flagCode, castOverflow,
    outWidth, outBP, hf, er, ei]

theorem limit_range (mode : String) (w : Nat) (z : Int) (hw : 0 < w) :
    SignedRange w (limitCode mode w z) := by
  unfold limitCode
  split
  · have hp : 0 < pow2 (w - 1) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
    unfold SignedRange
    omega
  · exact wrap_range _ _ hw

theorem output_range (c : Cfg) (h : Valid c) (p : Pair) :
    SignedRange (outWidth c) (cast c p).re ∧
    SignedRange (outWidth c) (cast c p).im :=
  ⟨limit_range _ _ _ (out_width_positive c h), limit_range _ _ _ (out_width_positive c h)⟩

theorem flag_iff (w : Nat) (z : Int) :
    flagCode "Flag as error" w z = true ↔ ¬SignedRange w z := by
  simp [flagCode, SignedRange]
  omega

theorem saturate_formula (w : Nat) (z : Int) :
    limitCode "Saturate" w z =
      max (-pow2 (w - 1)) (min (pow2 (w - 1) - 1) z) := rfl

theorem round_away_formula (src dst : Nat) (z : Int) (h : dst < src) :
    quantize "Round  (unbiased: +/- Inf)" src dst z =
      let d := pow2 (src - dst)
      if 2 * (z % d) > d ∨ (2 * (z % d) = d ∧ 0 ≤ z) then z / d + 1 else z / d := by
  simp [quantize, nearest, h]
  split <;> split <;> first | rfl | omega | (split <;> omega)

theorem round_even_formula (src dst : Nat) (z : Int) (h : dst < src) :
    quantize "Round  (unbiased: Even Values)" src dst z =
      let d := pow2 (src - dst)
      if 2 * (z % d) > d ∨ (2 * (z % d) = d ∧ (z / d) % 2 ≠ 0) then z / d + 1 else z / d := by
  simp [quantize, nearest, h]
  split <;> split <;> first | rfl | omega | (split <;> omega)

theorem no_fractional_loss (mode : String) (src dst : Nat) (z : Int) (h : src ≤ dst) :
    quantize mode src dst z = z * pow2 (dst - src) := by
  simp only [quantize, ite_eq_right (Nat.not_lt.mpr h), rescale]
  split
  · have he : dst = src := by omega
    simp [he, pow2]
  · rw [show ((dst : Int) - src).toNat = dst - src by omega]

theorem custom_conversion (c : Cfg) (hf : c.fullPrecision = false) (p : Pair) :
    let q := quantize c.quantization (c.aBP + c.bBP) c.cBP
    cast c p = ⟨limitCode c.overflow c.cWidth (q p.re), limitCode c.overflow c.cWidth (q p.im)⟩ ∧
    castErrors c p = (flagCode c.overflow c.cWidth (q p.re), flagCode c.overflow c.cWidth (q p.im)) := by
  simp [cast, castErrors, quantized, castQuantization, castOverflow, outWidth, outBP, hf]

/-- Exact truncation/wrap formula for the explicit Truncate/Wrap pair. -/
theorem truncation_formula (c : Cfg) (p : Pair)
    (hq : castQuantization c = "Truncate") (ho : castOverflow c = "Wrap") :
    (cast c p).re = wrap (outWidth c) (rescale (c.aBP + c.bBP) (outBP c) p.re) ∧
    (cast c p).im = wrap (outWidth c) (rescale (c.aBP + c.bBP) (outBP c) p.im) := by
  simp [cast, quantized, quantize, limitCode, hq, ho]

/-- Quantified pre-wrap quantization error in integer units: the discarded
remainder lies in [0,2^(fromBP-toBP)), for positive or negative input codes. -/
theorem truncation_remainder (fromBP toBP z : Int) (h : toBP ≤ fromBP) :
    0 ≤ z - rescale fromBP toBP z * pow2 (fromBP - toBP).toNat ∧
    z - rescale fromBP toBP z * pow2 (fromBP - toBP).toNat <
      pow2 (fromBP - toBP).toNat := by
  have hp : 0 < pow2 (fromBP - toBP).toNat := by
    exact Int.natCast_pos.mpr (Nat.two_pow_pos (fromBP - toBP).toNat)
  have hr := Int.emod_nonneg z (by omega : pow2 (fromBP - toBP).toNat ≠ 0)
  have hl := Int.emod_lt_of_pos z hp
  have he := Int.emod_add_ediv_mul z (pow2 (fromBP - toBP).toNat)
  simp only [rescale, ite_eq_left h]
  constructor <;> omega

/-- Explicit saved Convert2/4 and Convert5/7 operations on the first two DSP
multiplier paths. The A converters emit signed30-bit integers; the DSP multiplier
selects their low25-bit signed A operand. The B converters emit signed18 bits. -/
def firstConvertedMul (x : Operands) : Pair :=
  ⟨wrap 48 (wrap 25 (wrap 30 x.ar) * wrap 18 x.br),
   wrap 48 (wrap 25 (wrap 30 x.ar) * wrap 18 x.bi)⟩

/-- Explicit saved Convert/3 and Convert1/6 operations on the second two DSP
multiplier paths. Each occurrence represents its separate source converter. -/
def secondConvertedMul (x : Operands) : Pair :=
  ⟨wrap 48 (wrap 25 (wrap 30 x.ai) * wrap 18 x.bi),
   wrap 48 (wrap 25 (wrap 30 x.ai) * wrap 18 x.br)⟩

/-- Executable arithmetic including all eight fixed input converters and the
DSP multiplier's signed25-bit A interpretation. -/
def converterHardware (c : Cfg) (x : Operands) : Pair :=
  joinAlu c (firstAlu c (firstConvertedMul x)) (secondConvertedMul x)

theorem normalized_converter_paths (c : Cfg) (h : Valid c) (x : Inputs) :
    wrap 25 (wrap 30 (normalize c x).ar) = (normalize c x).ar ∧
    wrap 25 (wrap 30 (normalize c x).ai) = (normalize c x).ai ∧
    wrap 18 (normalize c x).br = (normalize c x).br ∧
    wrap 18 (normalize c x).bi = (normalize c x).bi := by
  rcases normalized_sign_extension c h x with ⟨ar30, ai30, ar25, ai25, br18, bi18⟩
  exact ⟨by rw [ar30, ar25], by rw [ai30, ai25], br18, bi18⟩

theorem first_converted_mul_eq (c : Cfg) (h : Valid c) (x : Inputs) :
    firstConvertedMul (normalize c x) = firstMul (normalize c x) := by
  rcases normalized_converter_paths c h x with ⟨har, _, hbr, hbi⟩
  simp only [firstConvertedMul, firstMul, har, hbr, hbi]

theorem second_converted_mul_eq (c : Cfg) (h : Valid c) (x : Inputs) :
    secondConvertedMul (normalize c x) = secondMul (normalize c x) := by
  rcases normalized_converter_paths c h x with ⟨_, hai, hbr, hbi⟩
  simp only [secondConvertedMul, secondMul, hai, hbr, hbi]

theorem converter_hardware_eq (c : Cfg) (h : Valid c) (x : Inputs) :
    converterHardware c (normalize c x) = hardware c (normalize c x) := by
  simp only [converterHardware, hardware,
    first_converted_mul_eq c h x, second_converted_mul_eq c h x]

/-- End-to-end primitive composition including every saved fixed input
converter, all four DSP multipliers, both ALUs and both cascade connections. -/
theorem converter_dsp_composition (c : Cfg) (h : Valid c) (x : Inputs) :
    converterHardware c (normalize c x) = polynomial c.conjugated (normalize c x) := by
  rw [converter_hardware_eq c h x, dsp_composition c h x]

end Casper.CmultDsp48e
