import CasperLean.Core.Ports
/- Floating-point value, format, rounding, and exception semantics for the
   floating-point mode of m2025a `casper_library_misc/adder_tree`, together with
   typed wire semantics and full-family floating tree execution theorems.

   Every multi-input lane is reinterpreted. Custom mode checks packed
   width, including a side assertion on the raw singleton bypass.
   * The arithmetic follows the Xilinx PG060 conventions also used by the
     accepted `bus_addsub` and `cmult` families: denormal inputs read as signed
     zero, pre-round denormal results flush to signed zero, round to nearest
     ties to even, overflow to signed infinity, invalid operations to qNaN. -/
import CasperLean.Mathlib
import CasperLean.Blocks.AdderTreeSource
import CasperLean.Blocks.AdderTreeHistory

namespace Casper.Blocks.AdderTreeFamily

/-! ## Floating format and decoding -/

structure FloatFormat where
  exponent : Nat
  precision : Nat
  deriving DecidableEq, Repr

/-- `precision` includes the hidden leading bit; total storage is `e + p`. -/
def FloatFormat.width (f : FloatFormat) : Nat := f.exponent + f.precision
def FloatFormat.fracBits (f : FloatFormat) : Nat := f.precision - 1
def FloatFormat.fracUnit (f : FloatFormat) : Nat := 2 ^ f.fracBits
def FloatFormat.sentinel (f : FloatFormat) : Nat := 2 ^ f.exponent - 1
def FloatFormat.signBit (f : FloatFormat) : Nat := 2 ^ (f.width - 1)
def FloatFormat.Valid (f : FloatFormat) : Prop := 2 ≤ f.exponent ∧ 2 ≤ f.precision

instance (f : FloatFormat) : Decidable f.Valid :=
  inferInstanceAs (Decidable (2 ≤ f.exponent ∧ 2 ≤ f.precision))

/-- IEEE-754 single precision (`XFloat_8_24`). -/
def singleFormat : FloatFormat := ⟨8, 24⟩

def floatFraction (f : FloatFormat) (word : Nat) : Nat := word % f.fracUnit
def floatExponent (f : FloatFormat) (word : Nat) : Nat := (word / f.fracUnit) % 2 ^ f.exponent
def floatSign (f : FloatFormat) (word : Nat) : Bool := decide (word / f.signBit % 2 = 1)

/-- Normal magnitude in exact units of the smallest IEEE subnormal of the format. -/
def floatMagnitude (f : FloatFormat) (word : Nat) : Nat :=
  if floatExponent f word = 0 then 0
  else (f.fracUnit + floatFraction f word) * 2 ^ (floatExponent f word - 1)

inductive FloatValue where
  | nan
  | infinity (negative : Bool)
  | zero (negative : Bool)
  | finite (value : Int)
  deriving DecidableEq, Repr

/-- PG060 operand decoding: an all-zero exponent field (zero or denormal) reads as
signed zero; an all-ones exponent field is infinity or NaN. -/
def floatDecode (f : FloatFormat) (word : Nat) : FloatValue :=
  let sign := floatSign f word
  if floatExponent f word = f.sentinel then
    if floatFraction f word = 0 then .infinity sign else .nan
  else if floatExponent f word = 0 then .zero sign
  else .finite (if sign then -(floatMagnitude f word : Int) else (floatMagnitude f word : Int))

def signedEncoding (f : FloatFormat) (negative : Bool) (magnitudeWord : Nat) : Nat :=
  ((if negative then f.signBit else 0) + magnitudeWord) % 2 ^ f.width

def floatZero (f : FloatFormat) (negative : Bool) : Nat := signedEncoding f negative 0
def floatInfinity (f : FloatFormat) (negative : Bool) : Nat :=
  signedEncoding f negative (f.sentinel * f.fracUnit)
/-- Canonical quiet NaN (`0x7fc00000` for single). -/
def floatNaN (f : FloatFormat) : Nat :=
  signedEncoding f false (f.sentinel * f.fracUnit + 2 ^ (f.precision - 2))

/-- Highest unsigned finite-normal encoding. -/
def lastFiniteWord (f : FloatFormat) : Nat := f.sentinel * f.fracUnit - 1

/-- Zero and every normal finite positive encoding; denormal patterns map to zero. -/
def finiteCandidate (f : FloatFormat) (i : Nat) : Nat :=
  if i < f.fracUnit then 0 else i

def distance (a b : Nat) : Nat := (a - b) + (b - a)

/-- Distance is primary; the low significand bit breaks exact ties toward even. -/
def roundingScore (f : FloatFormat) (magnitude index : Nat) : Nat :=
  2 * distance magnitude (floatMagnitude f (finiteCandidate f index)) +
    finiteCandidate f index % 2

/-- Half an ulp above the largest finite magnitude. -/
def overflowThreshold (f : FloatFormat) : Nat :=
  floatMagnitude f (lastFiniteWord f) + 2 ^ (f.sentinel - 3)

/-! ## Direct-index executable rounding -/

/-- The candidate index whose magnitude is the largest one not exceeding
`magnitude`, computed directly from `Nat.log2` so `roundNormal` inspects at most
two candidate indices (arbitrary-precision `Nat`/`Int` bit-complexity; no
runtime bound is proved). -/
def floorIndex (f : FloatFormat) (magnitude : Nat) : Nat :=
  if magnitude < f.fracUnit then f.fracUnit - 1
  else
    let e := Nat.log2 magnitude - f.fracBits + 1
    if f.sentinel ≤ e then lastFiniteWord f
    else e * f.fracUnit + (magnitude / 2 ^ (e - 1) - f.fracUnit)

/-- Nearest finite candidate, ties to even: compare the floor candidate with its
successor using the integer score. No search over the encoding space. -/
def roundNormal (f : FloatFormat) (magnitude : Nat) : Nat :=
  let j := floorIndex f magnitude
  if j < lastFiniteWord f ∧ roundingScore f magnitude (j + 1) < roundingScore f magnitude j
  then finiteCandidate f (j + 1) else finiteCandidate f j

/-- PG060 result encoding of an exact signed integer number of subnormal units:
pre-round denormal results flush to signed zero, overflow goes to signed
infinity, otherwise round to nearest ties to even. -/
def encodeFloatInteger (f : FloatFormat) (n : Int) : Nat :=
  let sign := decide (n < 0)
  if n.natAbs < f.fracUnit then floatZero f sign
  else if overflowThreshold f ≤ n.natAbs then floatInfinity f sign
  else signedEncoding f sign (roundNormal f n.natAbs)

def addFloatValues (f : FloatFormat) : FloatValue → FloatValue → Nat
  | .nan, _ => floatNaN f
  | _, .nan => floatNaN f
  | .infinity a, .infinity b => if a == b then floatInfinity f a else floatNaN f
  | .infinity a, _ => floatInfinity f a
  | _, .infinity b => floatInfinity f b
  | .zero a, .zero b => floatZero f (a && b)
  | .zero _, .finite n => encodeFloatInteger f n
  | .finite n, .zero _ => encodeFloatInteger f n
  | .finite a, .finite b => encodeFloatInteger f (a + b)

/-- PG060 `AddSub` in add mode on raw words of format `f`. -/
def addFloat (f : FloatFormat) (a b : Nat) : Nat :=
  addFloatValues f (floatDecode f a) (floatDecode f b)

/-! ## Arithmetic facts about valid formats -/

section Arith

variable {f : FloatFormat}

theorem fracUnit_pos (f : FloatFormat) : 0 < f.fracUnit := Nat.two_pow_pos _

theorem fracUnit_ge_two (hv : f.Valid) : 2 ≤ f.fracUnit := by
  unfold FloatFormat.fracUnit FloatFormat.fracBits
  have : 1 ≤ f.precision - 1 := by have := hv.2; omega
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (f.precision - 1) := Nat.pow_le_pow_right (by decide) this

theorem fracUnit_even (hv : f.Valid) : f.fracUnit % 2 = 0 := by
  unfold FloatFormat.fracUnit FloatFormat.fracBits
  obtain ⟨k, hk⟩ : ∃ k, f.precision - 1 = k + 1 := ⟨f.precision - 2, by have := hv.2; omega⟩
  rw [hk, Nat.pow_succ]; omega

theorem expPow_ge_four (hv : f.Valid) : 4 ≤ 2 ^ f.exponent := by
  calc 4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ f.exponent := Nat.pow_le_pow_right (by decide) hv.1

theorem sentinel_ge_three (hv : f.Valid) : 3 ≤ f.sentinel := by
  have := expPow_ge_four hv
  unfold FloatFormat.sentinel; omega

theorem sentinel_lt (f : FloatFormat) (hv : f.Valid) : f.sentinel < 2 ^ f.exponent := by
  have := expPow_ge_four hv
  unfold FloatFormat.sentinel; omega

theorem signBit_factor (hv : f.Valid) : f.signBit = 2 ^ f.exponent * f.fracUnit := by
  have hexp : f.width - 1 = f.exponent + (f.precision - 1) := by
    unfold FloatFormat.width; have := hv.2; omega
  simp only [FloatFormat.signBit, hexp, Nat.pow_add, FloatFormat.fracUnit,
    FloatFormat.fracBits]

theorem width_factor (hv : f.Valid) : 2 ^ f.width = 2 * f.signBit := by
  have hexp : f.width = (f.width - 1) + 1 := by unfold FloatFormat.width; have := hv.2; omega
  conv => lhs; rw [hexp]
  simp only [Nat.pow_succ, FloatFormat.signBit]
  omega

/-- Words of the form `E * P + F` decompose into exponent `E` and fraction `F`. -/
theorem fields_decomp (E F : Nat) (hE : E < 2 ^ f.exponent) (hF : F < f.fracUnit) :
    floatFraction f (E * f.fracUnit + F) = F ∧ floatExponent f (E * f.fracUnit + F) = E := by
  have hP := fracUnit_pos f
  constructor
  · unfold floatFraction
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hF]
  · unfold floatExponent
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hF, Nat.zero_add,
      Nat.mod_eq_of_lt hE]

theorem magnitude_decomp (E F : Nat) (hE1 : 1 ≤ E) (hE : E < 2 ^ f.exponent)
    (hF : F < f.fracUnit) :
    floatMagnitude f (E * f.fracUnit + F) = (f.fracUnit + F) * 2 ^ (E - 1) := by
  obtain ⟨h1, h2⟩ := fields_decomp E F hE hF
  unfold floatMagnitude
  rw [h1, h2, ite_eq_right (by omega)]

theorem magnitude_zero (f : FloatFormat) : floatMagnitude f 0 = 0 := by
  simp [floatMagnitude, floatExponent]

/-- Every index decomposes into an exponent and a fraction. -/
theorem index_decomp (i : Nat) :
    i = (i / f.fracUnit) * f.fracUnit + i % f.fracUnit := by
  have := Nat.div_add_mod i f.fracUnit
  rw [Nat.mul_comm] at this; omega

/-- Strict monotonicity of decoded normal magnitudes in the encoding. -/
theorem magnitude_strict (E1 F1 E2 F2 : Nat) (hE1 : 1 ≤ E1)
    (hF1 : F1 < f.fracUnit) (hF2 : F2 < f.fracUnit)
    (hlt : E1 * f.fracUnit + F1 < E2 * f.fracUnit + F2) :
    (f.fracUnit + F1) * 2 ^ (E1 - 1) < (f.fracUnit + F2) * 2 ^ (E2 - 1) := by
  have hP := fracUnit_pos f
  have hle : E1 ≤ E2 := by
    by_contra h
    have : (E2 + 1) * f.fracUnit ≤ E1 * f.fracUnit := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    omega
  rcases Nat.eq_or_lt_of_le hle with heq | hlt2
  · subst heq
    have : F1 < F2 := by omega
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have hpow : 2 ^ (E1 - 1) * 2 ≤ 2 ^ (E2 - 1) := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hu := Nat.two_pow_pos (E1 - 1)
    calc (f.fracUnit + F1) * 2 ^ (E1 - 1) < (2 * f.fracUnit) * 2 ^ (E1 - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hu
      _ = f.fracUnit * (2 ^ (E1 - 1) * 2) := by ring
      _ ≤ f.fracUnit * 2 ^ (E2 - 1) := Nat.mul_le_mul_left _ hpow
      _ ≤ (f.fracUnit + F2) * 2 ^ (E2 - 1) := Nat.mul_le_mul_right _ (by omega)

/-- Candidate magnitude of index `i`. -/
abbrev cmag (f : FloatFormat) (i : Nat) : Nat := floatMagnitude f (finiteCandidate f i)

theorem index_exp_bound (hv : f.Valid) (i : Nat) (hi : i ≤ lastFiniteWord f) :
    i / f.fracUnit < f.sentinel := by
  have hP := fracUnit_pos f
  unfold lastFiniteWord at hi
  rw [Nat.div_lt_iff_lt_mul hP]
  have := sentinel_ge_three hv
  have : 0 < f.sentinel * f.fracUnit := Nat.mul_pos (by omega) hP
  omega

theorem cmag_normal (hv : f.Valid) (i : Nat) (hP : f.fracUnit ≤ i) (hi : i ≤ lastFiniteWord f) :
    cmag f i = (f.fracUnit + i % f.fracUnit) * 2 ^ (i / f.fracUnit - 1) := by
  have hb := index_exp_bound hv i hi
  have hs := sentinel_lt f hv
  have h1 : 1 ≤ i / f.fracUnit := (Nat.one_le_div_iff (fracUnit_pos f)).mpr hP
  unfold cmag finiteCandidate
  rw [ite_eq_right (by omega)]
  conv => lhs; rw [index_decomp (f := f) i]
  exact magnitude_decomp _ _ h1 (by omega) (Nat.mod_lt _ (fracUnit_pos f))

theorem cmag_small (i : Nat) (hi : i < f.fracUnit) : cmag f i = 0 := by
  simp [cmag, finiteCandidate, hi, magnitude_zero]

theorem cmag_strict (hv : f.Valid) (i i' : Nat) (hii : i < i') (hP : f.fracUnit ≤ i')
    (hi' : i' ≤ lastFiniteWord f) : cmag f i < cmag f i' := by
  have hPpos := fracUnit_pos f
  rw [cmag_normal hv i' hP hi']
  by_cases hiP : i < f.fracUnit
  · rw [cmag_small i hiP]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  · rw [cmag_normal hv i (by omega) (by omega)]
    have h1 : 1 ≤ i / f.fracUnit := (Nat.one_le_div_iff hPpos).mpr (by omega)
    apply magnitude_strict _ _ _ _ h1 (Nat.mod_lt _ hPpos) (Nat.mod_lt _ hPpos)
    rw [← index_decomp, ← index_decomp]; exact hii

theorem cmag_mono (hv : f.Valid) (i i' : Nat) (hii : i ≤ i') (hi' : i' ≤ lastFiniteWord f) :
    cmag f i ≤ cmag f i' := by
  rcases Nat.eq_or_lt_of_le hii with h | h
  · rw [h]
  · by_cases hP : f.fracUnit ≤ i'
    · exact Nat.le_of_lt (cmag_strict hv i i' h hP hi')
    · rw [cmag_small i (by omega), cmag_small i' (by omega)]

theorem cmag_tie (hv : f.Valid) (i i' : Nat) (hii : i < i') (hi' : i' ≤ lastFiniteWord f)
    (heq : cmag f i = cmag f i') : finiteCandidate f i % 2 = finiteCandidate f i' % 2 := by
  by_cases hP : f.fracUnit ≤ i'
  · have := cmag_strict hv i i' hii hP hi'; omega
  · simp [finiteCandidate, show i < f.fracUnit by omega, show i' < f.fracUnit by omega]

/-- Generic optimality of a bracketing choice for a monotone candidate sequence. -/
theorem bracket_optimal (c par : Nat → Nat) (L m j r : Nat) (hpar : ∀ i, par i ≤ 1)
    (hmono : ∀ i i', i ≤ i' → i' ≤ L → c i ≤ c i')
    (htie : ∀ i i', i < i' → i' ≤ L → c i = c i' → par i = par i')
    (hj : j ≤ L) (hjm : c j ≤ m) (hnext : j = L ∨ m < c (j + 1))
    (hrj : 2 * distance m (c r) + par r ≤ 2 * distance m (c j) + par j)
    (hrn : j < L → 2 * distance m (c r) + par r ≤ 2 * distance m (c (j + 1)) + par (j + 1))
    (i : Nat) (hi : i ≤ L) :
    2 * distance m (c r) + par r ≤ 2 * distance m (c i) + par i := by
  unfold distance at *
  have hpj := hpar j
  have hpj1 := hpar (j + 1)
  have hpi := hpar i
  by_cases hij : i ≤ j
  · rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h; exact hrj
    · have hc := hmono i j (by omega) hj
      by_cases heq : c i = c j
      · have := htie i j h hj heq
        omega
      · omega
  · have hjL : j < L := by
      rcases hnext with h | h
      · omega
      · omega
    have hlt : m < c (j + 1) := by
      rcases hnext with h | h
      · omega
      · exact h
    have hc := hmono (j + 1) i (by omega) hi
    have h1 := hrn hjL
    by_cases heq : c (j + 1) = c i
    · rcases Nat.eq_or_lt_of_le (show j + 1 ≤ i by omega) with h' | h'
      · subst h'; exact h1
      · have := htie (j + 1) i h' hi heq
        omega
    · omega

/-- The two-candidate floor index brackets the magnitude. -/
theorem floorIndex_spec (hv : f.Valid) (m : Nat) :
    floorIndex f m ≤ lastFiniteWord f ∧ cmag f (floorIndex f m) ≤ m ∧
      (floorIndex f m = lastFiniteWord f ∨ m < cmag f (floorIndex f m + 1)) := by
  have hP := fracUnit_pos f
  have hP2 := fracUnit_ge_two hv
  have hS := sentinel_ge_three hv
  have hSlt := sentinel_lt f hv
  have hSP : 3 * f.fracUnit ≤ f.sentinel * f.fracUnit := Nat.mul_le_mul_right _ hS
  unfold floorIndex
  by_cases hm : m < f.fracUnit
  · rw [ite_eq_left hm]
    refine ⟨by unfold lastFiniteWord; omega, by rw [cmag_small _ (by omega)]; omega, ?_⟩
    right
    rw [show f.fracUnit - 1 + 1 = 1 * f.fracUnit + 0 by omega]
    unfold cmag finiteCandidate
    rw [ite_eq_right (by omega), magnitude_decomp 1 0 le_rfl (by omega) hP]
    simp; omega
  · rw [ite_eq_right hm]
    have hm0 : m ≠ 0 := by omega
    set q := f.fracBits with hq
    set k := Nat.log2 m with hk
    have hPq : f.fracUnit = 2 ^ q := rfl
    have hlow : 2 ^ k ≤ m := Nat.log2_self_le hm0
    have hhigh : m < 2 ^ (k + 1) := Nat.lt_log2_self
    have hqk : q ≤ k := by
      by_contra h
      have : 2 ^ (k + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp only
    by_cases hbig : f.sentinel ≤ k - q + 1
    · rw [ite_eq_left hbig]
      refine ⟨le_rfl, ?_, Or.inl rfl⟩
      have hL : lastFiniteWord f = (f.sentinel - 1) * f.fracUnit + (f.fracUnit - 1) := by
        unfold lastFiniteWord
        have : (f.sentinel - 1) * f.fracUnit + f.fracUnit = f.sentinel * f.fracUnit := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      unfold cmag finiteCandidate
      rw [ite_eq_right (by unfold lastFiniteWord; omega), hL,
        magnitude_decomp _ _ (by omega) (by omega) (by omega)]
      have hpow : 2 ^ q * 2 * 2 ^ (f.sentinel - 1 - 1) ≤ 2 ^ k := by
        rw [← Nat.pow_succ, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have : (f.fracUnit + (f.fracUnit - 1)) * 2 ^ (f.sentinel - 1 - 1) ≤
          2 ^ q * 2 * 2 ^ (f.sentinel - 1 - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [ite_eq_right hbig]
      set E := k - q + 1 with hE
      have hE1 : E - 1 = k - q := by omega
      set d := 2 ^ (E - 1) with hd
      have hdpos : 0 < d := Nat.two_pow_pos _
      have hPd : f.fracUnit * d = 2 ^ k := by
        rw [hPq, hd, hE1, ← Nat.pow_add]; congr 1; omega
      have hdiv_lo : f.fracUnit ≤ m / d := by
        rw [Nat.le_div_iff_mul_le hdpos, hPd]; exact hlow
      have hdiv_hi : m / d < 2 * f.fracUnit := by
        rw [Nat.div_lt_iff_lt_mul hdpos]
        have : 2 * f.fracUnit * d = 2 ^ (k + 1) := by
          rw [Nat.mul_assoc, hPd, Nat.pow_succ, Nat.mul_comm]
        omega
      set F := m / d - f.fracUnit with hF
      have hFlt : F < f.fracUnit := by omega
      have hEP : E * f.fracUnit ≤ (f.sentinel - 1) * f.fracUnit :=
        Nat.mul_le_mul_right _ (by omega)
      have hSP' : (f.sentinel - 1) * f.fracUnit + f.fracUnit = f.sentinel * f.fracUnit := by
        rw [← Nat.succ_mul]; congr 1; omega
      have hjL : E * f.fracUnit + F ≤ lastFiniteWord f := by unfold lastFiniteWord; omega
      have hEPge : f.fracUnit ≤ E * f.fracUnit := by
        calc f.fracUnit = 1 * f.fracUnit := (Nat.one_mul _).symm
          _ ≤ E * f.fracUnit := Nat.mul_le_mul_right _ (by omega)
      have hcj : cmag f (E * f.fracUnit + F) = (f.fracUnit + F) * d := by
        unfold cmag finiteCandidate
        rw [ite_eq_right (by omega), magnitude_decomp _ _ (by omega) (by omega) hFlt]
      have hPF : f.fracUnit + F = m / d := by omega
      refine ⟨hjL, ?_, ?_⟩
      · rw [hcj, hPF]; exact Nat.div_mul_le_self m d
      · by_cases hjlast : E * f.fracUnit + F = lastFiniteWord f
        · exact Or.inl hjlast
        · right
          have hup : m < (m / d + 1) * d := by
            have := Nat.lt_mul_div_succ m hdpos
            rw [Nat.mul_comm] at this; exact this
          by_cases hF1 : F + 1 < f.fracUnit
          · rw [show E * f.fracUnit + F + 1 = E * f.fracUnit + (F + 1) by omega]
            unfold cmag finiteCandidate
            rw [ite_eq_right (by omega), magnitude_decomp _ _ (by omega) (by omega) hF1]
            rw [show f.fracUnit + (F + 1) = m / d + 1 by omega]; exact hup
          · have hFe : F + 1 = f.fracUnit := by omega
            have hE2 : E + 1 < f.sentinel := by
              have h1 : E * f.fracUnit + F < lastFiniteWord f := by omega
              unfold lastFiniteWord at h1
              by_contra hc
              have : f.sentinel * f.fracUnit ≤ (E + 1) * f.fracUnit :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at this
              omega
            have hsm : (E + 1) * f.fracUnit = E * f.fracUnit + f.fracUnit := Nat.succ_mul E _
            rw [show E * f.fracUnit + F + 1 = (E + 1) * f.fracUnit + 0 by omega]
            unfold cmag finiteCandidate
            rw [ite_eq_right (by omega),
              magnitude_decomp _ _ (by omega) (by omega) hP]
            have h2 : 2 ^ (E + 1 - 1) = 2 * d := by
              rw [hd, show E + 1 - 1 = (E - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            rw [h2, Nat.add_zero]
            have : (m / d + 1) * d = f.fracUnit * (2 * d) := by
              rw [show m / d + 1 = 2 * f.fracUnit by omega]; ring
            omega

end Arith

/-! ## Independent rounding contracts -/

/-- Quantifies over all representable finite candidates `i ≤ lastFiniteWord f`;
mentions neither `floorIndex` nor `roundNormal`. -/
def NearestFiniteContract (f : FloatFormat) (magnitude word : Nat) : Prop :=
  (∃ i, i ≤ lastFiniteWord f ∧ word = finiteCandidate f i) ∧
  ∀ i, i ≤ lastFiniteWord f →
    2 * distance magnitude (floatMagnitude f word) + word % 2 ≤
      2 * distance magnitude (floatMagnitude f (finiteCandidate f i)) +
        finiteCandidate f i % 2

theorem roundNormal_choice (f : FloatFormat) (m : Nat) :
    (roundNormal f m = finiteCandidate f (floorIndex f m) ∨
      (floorIndex f m < lastFiniteWord f ∧
        roundNormal f m = finiteCandidate f (floorIndex f m + 1))) := by
  unfold roundNormal
  simp only
  split
  · rename_i h; exact Or.inr ⟨h.1, rfl⟩
  · exact Or.inl rfl

theorem roundNormal_valid (f : FloatFormat) (hv : f.Valid) (m : Nat) :
    roundNormal f m ≤ lastFiniteWord f ∧ roundNormal f m < f.signBit := by
  have hspec := floorIndex_spec hv m
  have hle : roundNormal f m ≤ lastFiniteWord f := by
    rcases roundNormal_choice f m with h | ⟨h1, h⟩ <;> rw [h] <;> unfold finiteCandidate <;>
      split <;> omega
  refine ⟨hle, ?_⟩
  have hsb := signBit_factor hv
  have hs := sentinel_lt f hv
  have : f.sentinel * f.fracUnit < 2 ^ f.exponent * f.fracUnit :=
    Nat.mul_lt_mul_of_pos_right hs (fracUnit_pos f)
  unfold lastFiniteWord at hle
  omega

theorem roundNormal_contract (f : FloatFormat) (hv : f.Valid) (m : Nat) :
    NearestFiniteContract f m (roundNormal f m) := by
  obtain ⟨hjL, hjm, hnext⟩ := floorIndex_spec hv m
  unfold roundNormal
  simp only
  generalize floorIndex f m = j at *
  have hpar : ∀ i, finiteCandidate f i % 2 ≤ 1 := fun i => by omega
  have key : ∀ r, (r = j ∨ (j < lastFiniteWord f ∧ r = j + 1)) →
      roundingScore f m r ≤ roundingScore f m j →
      (j < lastFiniteWord f → roundingScore f m r ≤ roundingScore f m (j + 1)) →
      NearestFiniteContract f m (finiteCandidate f r) := by
    intro r hr hrj hrn
    refine ⟨⟨r, by rcases hr with h | h <;> omega, rfl⟩, ?_⟩
    intro i hi
    exact bracket_optimal (cmag f) (fun i => finiteCandidate f i % 2) (lastFiniteWord f) m j r
      hpar (cmag_mono hv) (cmag_tie hv) hjL hjm hnext hrj hrn i hi
  split
  · rename_i h
    exact key (j + 1) (Or.inr ⟨h.1, rfl⟩) (Nat.le_of_lt h.2) (fun _ => le_rfl)
  · rename_i h
    exact key j (Or.inl rfl) le_rfl (fun hl => by
      by_contra hc; exact h ⟨hl, by omega⟩)

/-- Numeric nearestness, with no output-side assumption. -/
theorem roundNormal_nearest (f : FloatFormat) (hv : f.Valid) (m i : Nat)
    (hi : i ≤ lastFiniteWord f) :
    distance m (floatMagnitude f (roundNormal f m)) ≤
      distance m (floatMagnitude f (finiteCandidate f i)) := by
  have h := (roundNormal_contract f hv m).2 i hi
  have hp := Nat.mod_lt (finiteCandidate f i) (by decide : 0 < 2)
  omega

/-- If an equally near even candidate exists, the result has even low bit. -/
theorem roundNormal_ties_even (f : FloatFormat) (hv : f.Valid) (m i : Nat)
    (hi : i ≤ lastFiniteWord f)
    (hequal : distance m (floatMagnitude f (finiteCandidate f i)) =
      distance m (floatMagnitude f (roundNormal f m)))
    (heven : finiteCandidate f i % 2 = 0) : roundNormal f m % 2 = 0 := by
  have h := (roundNormal_contract f hv m).2 i hi
  omega

/-- Independent result clauses for exact finite signed sums. -/
def FloatIntegerContract (f : FloatFormat) (n : Int) (result : Nat) : Prop :=
  (n.natAbs < f.fracUnit ∧ result = floatZero f (decide (n < 0))) ∨
  (f.fracUnit ≤ n.natAbs ∧ overflowThreshold f ≤ n.natAbs ∧
    result = floatInfinity f (decide (n < 0))) ∨
  (f.fracUnit ≤ n.natAbs ∧ n.natAbs < overflowThreshold f ∧
    ∃ word, NearestFiniteContract f n.natAbs word ∧
      result = signedEncoding f (decide (n < 0)) word)

theorem encodeFloatInteger_contract (f : FloatFormat) (hv : f.Valid) (n : Int) :
    FloatIntegerContract f n (encodeFloatInteger f n) := by
  unfold FloatIntegerContract
  by_cases hsmall : n.natAbs < f.fracUnit
  · exact Or.inl ⟨hsmall, by simp [encodeFloatInteger, hsmall]⟩
  · by_cases hlarge : overflowThreshold f ≤ n.natAbs
    · exact Or.inr (Or.inl ⟨by omega, hlarge, by simp [encodeFloatInteger, hsmall, hlarge]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, _, roundNormal_contract f hv _,
        by simp [encodeFloatInteger, hsmall, hlarge]⟩)

theorem signedEncoding_exact (f : FloatFormat) (hv : f.Valid)
    (s : Bool) (word : Nat) (hw : word < f.signBit) :
    signedEncoding f s word = (if s then f.signBit else 0) + word := by
  have htotal := width_factor hv
  have hsum : (if s then f.signBit else 0) + word < 2 ^ f.width := by
    cases s <;> simp <;> omega
  exact Nat.mod_eq_of_lt hsum

/-- An exactly representable normal magnitude encodes to its own word. -/
theorem encodeFloatInteger_exact_normal (f : FloatFormat) (hv : f.Valid) (n : Int) (w : Nat)
    (hwlo : f.fracUnit ≤ w) (hwhi : w ≤ lastFiniteWord f)
    (hn : n.natAbs = floatMagnitude f w) :
    encodeFloatInteger f n = signedEncoding f (decide (n < 0)) w := by
  have hcw : cmag f w = floatMagnitude f w := by
    simp [cmag, finiteCandidate, show ¬ w < f.fracUnit by omega]
  have hge : f.fracUnit ≤ n.natAbs := by
    have := cmag_mono hv f.fracUnit w hwlo hwhi
    have h0 : cmag f f.fracUnit = f.fracUnit := by
      rw [cmag_normal hv _ le_rfl (by
        have := Nat.le_trans hwlo hwhi; exact this)]
      simp [Nat.div_self (fracUnit_pos f)]
    omega
  have hlt : n.natAbs < overflowThreshold f := by
    have := cmag_mono hv w (lastFiniteWord f) hwhi le_rfl
    have hcl : cmag f (lastFiniteWord f) = floatMagnitude f (lastFiniteWord f) := by
      simp [cmag, finiteCandidate, show ¬ lastFiniteWord f < f.fracUnit by omega]
    unfold overflowThreshold
    have := Nat.two_pow_pos (f.sentinel - 3)
    omega
  have hzero : ¬n.natAbs < f.fracUnit := by omega
  have hinf : ¬overflowThreshold f ≤ n.natAbs := by omega
  simp only [encodeFloatInteger, ite_eq_right hzero, ite_eq_right hinf]
  congr 1
  obtain ⟨⟨r, hr, hrw⟩, hopt⟩ := roundNormal_contract f hv n.natAbs
  have h := hopt w hwhi
  have hw2 : finiteCandidate f w = w := by simp [finiteCandidate, show ¬ w < f.fracUnit by omega]
  rw [hw2, ← hn] at h
  simp only [distance, Nat.sub_self, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at h
  have hd0 : distance n.natAbs (floatMagnitude f (roundNormal f n.natAbs)) = 0 := by
    unfold distance; have := Nat.mod_lt w (show 0 < 2 by decide); omega
  have hmag : cmag f r = cmag f w := by
    rw [hcw, ← hn]; unfold cmag; rw [← hrw]; unfold distance at hd0; omega
  rw [hrw]
  rcases Nat.lt_trichotomy r w with h1 | h1 | h1
  · exact absurd hmag (Nat.ne_of_lt (cmag_strict hv r w h1 hwlo hwhi))
  · rw [h1, hw2]
  · exact absurd hmag.symm (Nat.ne_of_lt (cmag_strict hv w r h1 (by omega) hr))

/-! ## Floating addition contract -/

/-- The full scalar floating contract including all special cases. No executable
rounding function appears here. -/
def FloatValuesContract (f : FloatFormat) (a b : FloatValue) (result : Nat) : Prop :=
  match a, b with
  | .nan, _ => result = floatNaN f
  | _, .nan => result = floatNaN f
  | .infinity x, .infinity y =>
      if x == y then result = floatInfinity f x else result = floatNaN f
  | .infinity x, _ => result = floatInfinity f x
  | _, .infinity y => result = floatInfinity f y
  | .zero x, .zero y => result = floatZero f (x && y)
  | .zero _, .finite n => FloatIntegerContract f n result
  | .finite n, .zero _ => FloatIntegerContract f n result
  | .finite x, .finite y => FloatIntegerContract f (x + y) result

def FloatAddContract (f : FloatFormat) (a b result : Nat) : Prop :=
  FloatValuesContract f (floatDecode f a) (floatDecode f b) result

theorem addFloatValues_contract (f : FloatFormat) (hv : f.Valid) (a b : FloatValue) :
    FloatValuesContract f a b (addFloatValues f a b) := by
  cases a <;> cases b <;> simp only [FloatValuesContract, addFloatValues]
  all_goals first
    | exact encodeFloatInteger_contract f hv _
    | (split <;> rfl)

theorem addFloat_contract (f : FloatFormat) (hv : f.Valid) (a b : Nat) :
    FloatAddContract f a b (addFloat f a b) :=
  addFloatValues_contract f hv _ _

theorem signedEncoding_bound (f : FloatFormat) (s : Bool) (word : Nat) :
    signedEncoding f s word < 2 ^ f.width :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem encodeFloatInteger_bound (f : FloatFormat) (n : Int) :
    encodeFloatInteger f n < 2 ^ f.width := by
  unfold encodeFloatInteger
  split
  · exact signedEncoding_bound _ _ _
  · split <;> exact signedEncoding_bound _ _ _

theorem addFloat_bound (f : FloatFormat) (a b : Nat) : addFloat f a b < 2 ^ f.width := by
  unfold addFloat
  cases floatDecode f a <;> cases floatDecode f b <;> simp only [addFloatValues]
  all_goals first
    | exact signedEncoding_bound _ _ _
    | exact encodeFloatInteger_bound _ _
    | (split <;> exact signedEncoding_bound _ _ _)

/-- Denormal (and zero) operands are read as signed zero. -/
theorem subnormal_input_flushed (f : FloatFormat) (hv : f.Valid) (w : Nat)
    (h : floatExponent f w = 0) : floatDecode f w = .zero (floatSign f w) := by
  have := sentinel_ge_three hv
  simp [floatDecode, h, show (0 : Nat) ≠ f.sentinel by omega]

theorem addFloat_zero_zero (f : FloatFormat) (hv : f.Valid) : addFloat f 0 0 = 0 := by
  have h := subnormal_input_flushed f hv 0 (by simp [floatExponent])
  have hs : floatSign f 0 = false := by simp [floatSign]
  rw [hs] at h
  simp [addFloat, h, addFloatValues, floatZero, signedEncoding]


/-! ## Typed wire semantics -/

inductive WireType where
  | fixed (width : Nat) (signed : Bool) (bp : Int)
  | float (fmt : FloatFormat)
  deriving DecidableEq, Repr

def WireType.width : WireType → Nat
  | .fixed w _ _ => w
  | .float f => f.width

structure WireVal where
  ty : WireType
  bits : Nat
  deriving DecidableEq, Repr

/-- System Generator `Reinterpret(arith_type = Floating-point, bin_pt = fracWidth)`:
the wire width `W` is preserved and the precision is `fracWidth` (hidden bit
included), so the exponent width is `W - fracWidth`. Formats outside
`2 ≤ e ∧ 2 ≤ p` (including negative `fracWidth`) are rejected, not repaired. -/
def reinterpretToFloat (fracWidth : Int) (v : WireVal) : Option WireVal :=
  let p := fracWidth.toNat
  if 2 ≤ v.ty.width - p ∧ 2 ≤ p then some ⟨.float ⟨v.ty.width - p, p⟩, v.bits⟩ else none

/-- `reint_out`: `Reinterpret(arith_type = Unsigned, bin_pt = 0)`. -/
def reinterpretToUnsigned (v : WireVal) : WireVal := ⟨.fixed v.ty.width false 0, v.bits⟩

/-- Floating-mode `AddSub`: both operands must carry the same floating format.
Any `.fixed` operand (including the `.fixed`/`.float` mix) is outside this
floating-point model and yields `none`. -/
def evalFloatAddWire (a b : WireVal) : Option WireVal :=
  match a.ty, b.ty with
  | .float fa, .float fb =>
      if fa = fb then some ⟨.float fa, addFloat fa a.bits b.bits⟩ else none
  | _, _ => none

def zeroBits (v : WireVal) : WireVal := ⟨v.ty, 0⟩

/-- Per-node step function read directly from a `SourceTree.add` node's own
`AddSettings` (reading both `st.enabled` and `st.latency`, never caller-chosen). -/
def addNodeStep (st : AddSettings) (en : ℕ → Bool) : ℕ → Option ℕ :=
  if st.enabled then enabledOriginStep st.latency.toNat en
  else clockOriginStep st.latency.toNat

def delayNodeStep (L : Int) (enabled : Bool) (en : ℕ → Bool) : ℕ → Option ℕ :=
  if enabled then enabledOriginStep L.toNat en else clockOriginStep L.toNat

def widthCheck (expected : Option Nat) (v : WireVal) : Option WireVal :=
  match expected with
  | none => some v
  | some w => if v.ty.width = w then some v else none

theorem width_check_exact (w : ℕ) (v : WireVal) :
    widthCheck (some w) v = (if w = v.ty.width then some v else none) ∧
    widthCheck none v = some v := by simp [widthCheck, eq_comm]

def evalFloatSourceTree (en : ℕ → Bool) (inputs : ℕ → ℕ → Option WireVal) :
    SourceTree → ℕ → Option WireVal
  | .input i, t => inputs i t
  | .add st a b, t =>
      if 0 ≤ st.latency then
        match addNodeStep st en t with
        | some s => (evalFloatSourceTree en inputs a s).bind fun x =>
            (evalFloatSourceTree en inputs b s).bind fun y => evalFloatAddWire x y
        | none => ((evalFloatSourceTree en inputs a t).bind fun x =>
            (evalFloatSourceTree en inputs b t).bind fun y =>
              evalFloatAddWire x y).map zeroBits
      else none
  | .delay L flag a, t =>
      if 0 ≤ L then
        match delayNodeStep L flag en t with
        | some s => evalFloatSourceTree en inputs a s
        | none => (evalFloatSourceTree en inputs a t).map zeroBits
      else none
  | .floatCast bp expected a, t =>
      ((evalFloatSourceTree en inputs a t).bind (widthCheck expected)).bind (reinterpretToFloat bp)
  | .unsignedCast a, t => (evalFloatSourceTree en inputs a t).map reinterpretToUnsigned

/-- Full source-config-faithful floating-point data evaluator reading the drawn
`SourceTree` from `sourceForConfig cfg`. -/
def evalFloatForConfig (cfg : SourceConfig) (en : ℕ → Bool)
    (inputs : ℕ → ℕ → Option WireVal) (t : ℕ) : Option WireVal :=
  (sourceForConfig cfg).bind fun T =>
    if cfg.nInputs = 1 then (inputs 0 t).bind (widthCheck (packedWidth cfg))
    else evalFloatSourceTree en inputs T t

/-- Physical `sync_delay` step on an optional `WireVal` stream, aligned identically
with `optDelayStep` (`AdderTreeFixed.lean`): requires the current sample `syncIn t`
to be present (poisoning output to `none` when `syncIn t = none`), then emits
`syncIn (t - L)` for `L ≤ t` and `some (zeroBits now)` during startup `t < L`. -/
def optWireDelayStep (L : ℕ) (syncIn : ℕ → Option WireVal) (t : ℕ) : Option WireVal :=
  match syncIn t with
  | none => none
  | some now =>
      match clockOriginStep L t with
      | some s => syncIn s
      | none => some (zeroBits now)

theorem optWireDelayStep_zero (syncIn : ℕ → Option WireVal) (t : ℕ) :
    optWireDelayStep 0 syncIn t = syncIn t := by
  cases h : syncIn t <;> simp [optWireDelayStep, clockOriginStep, h]

theorem optWireDelayStep_none_poisons (L : ℕ) (syncIn : ℕ → Option WireVal) (t : ℕ)
    (h : syncIn t = none) : optWireDelayStep L syncIn t = none := by
  simp [optWireDelayStep, h]

def evalFloatSyncForConfig (cfg : SourceConfig) (en : ℕ → Bool)
    (syncIn : ℕ → Option WireVal) (t : ℕ) : Option WireVal :=
  if validation cfg = none then
    let d := (syncDelayLatency cfg).toNat
    if d = 0 then syncIn t
    else if gate cfg then enabledDelaySpec d ((syncIn 0).map zeroBits) en syncIn t
    else optWireDelayStep d syncIn t
  else none

theorem invalid_float_rejected (p : SourceConfig) (h : validation p ≠ none)
    (en : ℕ → Bool) (ins : ℕ → ℕ → Option WireVal) (sy : ℕ → Option WireVal) (t : ℕ) :
    evalFloatForConfig p en ins t = none ∧ evalFloatSyncForConfig p en sy t = none := by
  simp [evalFloatForConfig, evalFloatSyncForConfig, sourceForConfig, h]

def iterStep (k : ℕ) (step : ℕ → Option ℕ) (t : ℕ) : Option ℕ :=
  match k with
  | 0 => some t
  | k + 1 => (step t).bind (iterStep k step)

theorem iterStep_step_right (k : ℕ) (step : ℕ → Option ℕ) (t : ℕ) :
    (iterStep k step t).bind step = iterStep (k + 1) step t := by
  induction k generalizing t with
  | zero => simp [iterStep]
  | succ k ih =>
      conv => lhs; rw [iterStep]
      conv => rhs; rw [iterStep]
      cases h : step t with
      | none => rfl
      | some s => simpa [Option.bind_some] using ih s

theorem iterStep_clockOriginStep (k L t : ℕ) :
    iterStep k (clockOriginStep L) t = clockOriginStep (k * L) t := by
  induction k generalizing t with
  | zero => simp [iterStep, clockOriginStep]
  | succ k ih =>
      rw [iterStep]
      simp only [clockOriginStep, Nat.succ_mul]
      by_cases h : L ≤ t
      · simp only [h, ↓reduceIte, Option.bind_some, ih, clockOriginStep]
        by_cases h2 : k * L ≤ t - L
        · rw [ite_eq_left h2, ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
      · simp only [h, ↓reduceIte, Option.bind_none]
        rw [ite_eq_right (by omega)]

theorem iterStep_enabledOriginStep (k L : ℕ) (en : ℕ → Bool) (t : ℕ) :
    iterStep k (enabledOriginStep L en) t = enabledOriginStep (k * L) en t := by
  induction k generalizing t with
  | zero => simp [iterStep]
  | succ k ih =>
      have hf : iterStep k (enabledOriginStep L en) = enabledOriginStep (k * L) en := funext ih
      simp only [iterStep, hf]
      rw [enabledOriginStep_compose, Nat.succ_mul, Nat.add_comm]

/-- Effective format produced by Stage-1 `Reinterpret` on a `W`-bit wire. -/
def effectiveFormat (cfg : SourceConfig) (W : ℕ) : FloatFormat :=
  ⟨W - (selectedFraction cfg).toNat, (selectedFraction cfg).toNat⟩

/-! ## Independent reduction and leaf-origin clock specification on raw words -/

def floatTreeStage (f : FloatFormat) : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: rest => addFloat f a b :: floatTreeStage f rest

theorem floatTreeStage_length (f : FloatFormat) (xs : List Nat) :
    (floatTreeStage f xs).length = (xs.length + 1) / 2 := by
  induction xs using floatTreeStage.induct with
  | case1 => simp [floatTreeStage]
  | case2 => simp [floatTreeStage]
  | case3 a b rest h =>
      simp only [floatTreeStage, List.length_cons] at h ⊢
      omega

theorem floatTreeStage_getD (f : FloatFormat) (xs : List Nat) (q : ℕ)
    (hq : q < (xs.length + 1) / 2) :
    (floatTreeStage f xs).getD q 0 =
      if q < xs.length / 2 then addFloat f (xs.getD (2 * q) 0) (xs.getD (2 * q + 1) 0)
      else xs.getD (2 * q) 0 := by
  match xs, q with
  | [], _ => simp at hq
  | [_], 0 => simp [floatTreeStage]
  | [_], _ + 1 => simp at hq
  | _ :: _ :: _, 0 => simp [floatTreeStage]
  | _ :: _ :: rest, q + 1 =>
      have hq' : q < (rest.length + 1) / 2 := by simp only [List.length_cons] at hq ⊢; omega
      have ih := floatTreeStage_getD f rest q hq'
      have hc : (q + 1 < (rest.length + 1 + 1) / 2) ↔ q < rest.length / 2 := by omega
      rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring,
          show 2 * q + 1 + 1 + 1 = 2 * q + 1 + 1 + 1 from rfl]
      simp only [floatTreeStage, List.getD_cons_succ, List.length_cons, ih, hc]
termination_by xs.length

def floatTreeFold (f : FloatFormat) (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | [a] => some a
  | a :: b :: rest => floatTreeFold f (floatTreeStage f (a :: b :: rest))
termination_by xs.length
decreasing_by
  rw [floatTreeStage_length]
  simp only [List.length_cons]
  omega

theorem floatTreeFold_singleton (f : FloatFormat) (a : Nat) : floatTreeFold f [a] = some a := by
  rw [floatTreeFold]

theorem floatTreeFold_cons_cons (f : FloatFormat) (a b : Nat) (rest : List Nat) :
    floatTreeFold f (a :: b :: rest) = floatTreeFold f (floatTreeStage f (a :: b :: rest)) := by
  rw [floatTreeFold]

theorem floatTreeStage_replicate_zero (f : FloatFormat) (hv : f.Valid) (n : ℕ) :
    floatTreeStage f (List.replicate n 0) = List.replicate ((n + 1) / 2) 0 := by
  match n with
  | 0 => simp [floatTreeStage]
  | 1 => simp [floatTreeStage]
  | n + 2 =>
      rw [show List.replicate (n + 2) 0 = 0 :: 0 :: List.replicate n 0 from rfl,
          floatTreeStage, addFloat_zero_zero f hv, floatTreeStage_replicate_zero f hv n,
          show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega]
      rfl
termination_by n

theorem floatTreeFold_replicate_zero (f : FloatFormat) (hv : f.Valid) (n : ℕ) (hn : 0 < n) :
    floatTreeFold f (List.replicate n 0) = some 0 := by
  match n with
  | 0 => omega
  | 1 => exact floatTreeFold_singleton f 0
  | n + 2 =>
      rw [show List.replicate (n + 2) 0 = 0 :: 0 :: List.replicate n 0 from rfl,
          floatTreeFold_cons_cons]
      have hst := floatTreeStage_replicate_zero f hv (n + 2)
      rw [show List.replicate (n + 2) 0 = 0 :: 0 :: List.replicate n 0 from rfl] at hst
      rw [hst]
      exact floatTreeFold_replicate_zero f hv ((n + 3) / 2) (by omega)
termination_by n

/-- Number of stages drawn by the `while cur_n > 1` loop (`sourceStages`). -/
def treeDepth (n : ℕ) : ℕ := sourceStages n

theorem treeDepth_step (n : ℕ) (h : 2 ≤ n) : treeDepth n = treeDepth ((n + 1) / 2) + 1 :=
  sourceStages_step n h

theorem treeDepth_one : treeDepth 1 = 0 := sourceStages_one

theorem treeDepth_pow2 (k : ℕ) : treeDepth (2 ^ k) = k := sourceStages_pow2 k

def inputFrame (x : ℕ → ℕ → ℕ) (n s : ℕ) : List ℕ := (List.range n).map fun i => x i s

/-- Independent per-lane origin clock backtracking from optional root clock `o` through
the binary-tree pairing structure of width `n`: paired lanes (`i < 2 * (n / 2)`) step
through `addStep`, and an odd tail (`i = n - 1`) steps through `delayStep`. -/
def floatLeafClockOpt (addStep delayStep : ℕ → Option ℕ) (n i : ℕ) (o : Option ℕ) : Option ℕ :=
  if _h : n ≤ 1 then o
  else
    (floatLeafClockOpt addStep delayStep ((n + 1) / 2) (i / 2) o).bind
      (if i < 2 * (n / 2) then addStep else delayStep)
termination_by n
decreasing_by omega

/-- Per-lane origin clock for lane `i` at root clock `t`. -/
def floatLeafClock (addStep delayStep : ℕ → Option ℕ) (n i t : ℕ) : Option ℕ :=
  floatLeafClockOpt addStep delayStep n i (some t)

/-- Config-bound `AddSub` step function: enabled origin when `cfg.dvalidEn = true`,
ungated wall-clock origin when `cfg.dvalidEn = false`. -/
def floatCfgAddStep (cfg : SourceConfig) (en : ℕ → Bool) : ℕ → Option ℕ :=
  if gate cfg then enabledOriginStep cfg.latency.toNat en else clockOriginStep cfg.latency.toNat

def floatCfgDelayStep (cfg : SourceConfig) (en : ℕ → Bool) : ℕ → Option ℕ :=
  if gate cfg then enabledOriginStep cfg.latency.toNat en else clockOriginStep cfg.latency.toNat

/-- Frame of `n` input words sampled at each lane's exact source-wired origin clock
(`+0.0 = 0` when that lane's origin clock is in startup `none`). -/
def floatOriginFrame (addStep delayStep : ℕ → Option ℕ) (x : ℕ → ℕ → ℕ) (n : ℕ)
    (o : Option ℕ) : List ℕ :=
  (List.range n).map fun i =>
    match floatLeafClockOpt addStep delayStep n i o with
    | some s => x i s
    | none => 0

theorem floatLeafClockOpt_le_one (addStep delayStep : ℕ → Option ℕ) {n : ℕ} (h : n ≤ 1)
    (i : ℕ) (o : Option ℕ) :
    floatLeafClockOpt addStep delayStep n i o = o := by
  rw [floatLeafClockOpt]; simp [h]

theorem floatLeafClockOpt_step (addStep delayStep : ℕ → Option ℕ) {n : ℕ} (h : 2 ≤ n)
    (i : ℕ) (o : Option ℕ) :
    floatLeafClockOpt addStep delayStep n i o =
      (floatLeafClockOpt addStep delayStep ((n + 1) / 2) (i / 2) o).bind
        (if i < 2 * (n / 2) then addStep else delayStep) := by
  rw [floatLeafClockOpt]; simp [show ¬ n ≤ 1 by omega]

theorem floatLeafClockOpt_same_step (step : ℕ → Option ℕ) (n i : ℕ) (o : Option ℕ) :
    floatLeafClockOpt step step n i o = o.bind (iterStep (treeDepth n) step) := by
  match n with
  | 0 =>
      rw [floatLeafClockOpt_le_one _ _ (by omega)]
      cases o <;> simp [treeDepth, sourceStages, iterStep]
  | 1 =>
      rw [floatLeafClockOpt_le_one _ _ (by omega)]
      cases o <;> simp [treeDepth, sourceStages, iterStep]
  | n + 2 =>
      rw [floatLeafClockOpt_step _ _ (by omega), ite_self,
          floatLeafClockOpt_same_step step ((n + 3) / 2) (i / 2) o,
          treeDepth_step (n + 2) (by omega)]
      cases o with
      | none => rfl
      | some t => simpa [Option.bind_some] using iterStep_step_right (treeDepth ((n + 3) / 2)) step t
termination_by n

theorem floatLeafClockOpt_pow2 (addStep delayStep : ℕ → Option ℕ) (k i : ℕ) (hi : i < 2 ^ k)
    (o : Option ℕ) :
    floatLeafClockOpt addStep delayStep (2 ^ k) i o = o.bind (iterStep k addStep) := by
  induction k generalizing i with
  | zero =>
      rw [floatLeafClockOpt_le_one _ _ (by simp)]
      cases o <;> rfl
  | succ k ih =>
      have hk := Nat.one_le_two_pow (n := k)
      have hge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have hpair : i < 2 * (2 ^ (k + 1) / 2) := by rw [Nat.pow_succ] at hi ⊢; omega
      have hhalf : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
      have hi2 : i / 2 < 2 ^ k := by rw [Nat.pow_succ] at hi; omega
      rw [floatLeafClockOpt_step _ _ hge, ite_eq_left hpair, hhalf, ih (i / 2) hi2]
      cases o with
      | none => rfl
      | some t => simpa [Option.bind_some] using iterStep_step_right k addStep t

/-! ## Source-bound all-count floating tree proofs -/

section TreeProofs

/-- `T` carries format `f` and evaluates at every clock `t` to `v (some t)`,
with startup convention `v none = 0` (`+0.0`). -/
def TreeStreamRep (en : ℕ → Bool) (inputs : ℕ → ℕ → Option WireVal)
    (f : FloatFormat) (T : SourceTree) (v : Option ℕ → ℕ) : Prop :=
  v none = 0 ∧ ∀ t, evalFloatSourceTree en inputs T t = some ⟨.float f, v (some t)⟩

theorem rep_add_src {en : ℕ → Bool} {inputs : ℕ → ℕ → Option WireVal}
    {f : FloatFormat} (hv : f.Valid) {a b : SourceTree} {va vb : Option ℕ → ℕ}
    (st : AddSettings) (hL : 0 ≤ st.latency)
    (ha : TreeStreamRep en inputs f a va) (hb : TreeStreamRep en inputs f b vb) :
    TreeStreamRep en inputs f (.add st a b)
      (fun o => addFloat f (va (o.bind (addNodeStep st en))) (vb (o.bind (addNodeStep st en)))) := by
  refine ⟨by simp [ha.1, hb.1, addFloat_zero_zero f hv], fun t => ?_⟩
  simp only [evalFloatSourceTree, hL, ↓reduceIte, Option.bind_some]
  cases h : addNodeStep st en t with
  | none =>
      simp [ha.2 t, hb.2 t, evalFloatAddWire, zeroBits, ha.1, hb.1, addFloat_zero_zero f hv]
  | some s =>
      simp [ha.2 s, hb.2 s, evalFloatAddWire]

theorem rep_delay_src {en : ℕ → Bool} {inputs : ℕ → ℕ → Option WireVal}
    {f : FloatFormat} {a : SourceTree} {v : Option ℕ → ℕ} (L : Int) (flag : Bool) (hL : 0 ≤ L)
    (ha : TreeStreamRep en inputs f a v) :
    TreeStreamRep en inputs f (.delay L flag a) (fun o => v (o.bind (delayNodeStep L flag en))) := by
  refine ⟨by simp [ha.1], fun t => ?_⟩
  simp only [evalFloatSourceTree, hL, ↓reduceIte, Option.bind_some]
  cases h : delayNodeStep L flag en t with
  | none => simp [ha.2 t, zeroBits, ha.1]
  | some s => simp [ha.2 s]

theorem rep_input_src {en : ℕ → Bool} {inputs : ℕ → ℕ → Option WireVal}
    {f : FloatFormat} {i : ℕ} {x : ℕ → ℕ}
    (hin : ∀ t, inputs i t = some ⟨.float f, x t⟩) :
    TreeStreamRep en inputs f (.input i) (fun o => match o with | some s => x s | none => 0) :=
  ⟨rfl, fun t => by simp [evalFloatSourceTree, hin t]⟩

theorem rep_cast_src {en : ℕ → Bool} {inputs : ℕ → ℕ → Option WireVal}
    {W : ℕ} (expected : Option ℕ) (hwid : expected = none ∨ expected = some W) {bp : Int} {i : ℕ} {x : ℕ → ℕ}
    (hv : (⟨W - bp.toNat, bp.toNat⟩ : FloatFormat).Valid)
    (hin : ∀ t, ∃ ty : WireType, ty.width = W ∧ inputs i t = some ⟨ty, x t⟩) :
    TreeStreamRep en inputs ⟨W - bp.toNat, bp.toNat⟩ (.floatCast bp expected (.input i))
      (fun o => match o with | some s => x s | none => 0) := by
  refine ⟨rfl, fun t => ?_⟩
  obtain ⟨ty, hw, h⟩ := hin t
  have hv' : 2 ≤ W - bp.toNat ∧ 2 ≤ bp.toNat := hv
  rcases hwid with rfl | rfl <;> simp [evalFloatSourceTree, h, widthCheck, reinterpretToFloat, hw, hv']

theorem rep_unsigned_src {en : ℕ → Bool} {inputs : ℕ → ℕ → Option WireVal}
    {f : FloatFormat} {T : SourceTree} {v : Option ℕ → ℕ}
    (h : TreeStreamRep en inputs f T v) (t : ℕ) :
    evalFloatSourceTree en inputs (.unsignedCast T) t =
      some ⟨.fixed f.width false 0, v (some t)⟩ := by
  simp [evalFloatSourceTree, h.2 t, reinterpretToUnsigned, WireType.width]

/-- Pure word-stream stage with arbitrary `addStep` and `delayStep`. -/
def timedStageStreams (f : FloatFormat) (addStep delayStep : ℕ → Option ℕ) :
    List (Option ℕ → ℕ) → List (Option ℕ → ℕ)
  | [] => []
  | [a] => [fun o => a (o.bind delayStep)]
  | a :: b :: rest =>
      (fun o => addFloat f (a (o.bind addStep)) (b (o.bind addStep))) ::
        timedStageStreams f addStep delayStep rest

theorem timedStageStreams_length (f : FloatFormat) (addStep delayStep : ℕ → Option ℕ)
    (ws : List (Option ℕ → ℕ)) :
    (timedStageStreams f addStep delayStep ws).length = (ws.length + 1) / 2 := by
  match ws with
  | [] => simp [timedStageStreams]
  | [_] => simp [timedStageStreams]
  | _ :: _ :: rest =>
      simp only [timedStageStreams, List.length_cons,
        timedStageStreams_length f addStep delayStep rest]
      omega
termination_by ws.length

theorem timedStageStreams_getD (f : FloatFormat) (addStep delayStep : ℕ → Option ℕ)
    (ws : List (Option ℕ → ℕ)) (q : ℕ) (hq : q < (ws.length + 1) / 2) (o : Option ℕ) :
    ((timedStageStreams f addStep delayStep ws).getD q (fun _ => 0)) o =
      if q < ws.length / 2 then
        addFloat f ((ws.getD (2 * q) (fun _ => 0)) (o.bind addStep))
                   ((ws.getD (2 * q + 1) (fun _ => 0)) (o.bind addStep))
      else (ws.getD (2 * q) (fun _ => 0)) (o.bind delayStep) := by
  match ws, q with
  | [], _ => simp at hq
  | [_], 0 => simp [timedStageStreams]
  | [_], _ + 1 => simp at hq
  | _ :: _ :: _, 0 => simp [timedStageStreams]
  | _ :: _ :: rest, q + 1 =>
      have hq' : q < (rest.length + 1) / 2 := by simp only [List.length_cons] at hq ⊢; omega
      have ih := timedStageStreams_getD f addStep delayStep rest q hq' o
      have hc : (q + 1 < (rest.length + 1 + 1) / 2) ↔ q < rest.length / 2 := by omega
      rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring,
          show 2 * q + 1 + 1 + 1 = 2 * q + 1 + 1 + 1 from rfl]
      simp only [timedStageStreams, List.getD_cons_succ, List.length_cons, ih, hc]
termination_by ws.length

/-- Evaluate a list of optional-clock streams at their exact per-lane leaf clocks. -/
def evalWithClocks (addStep delayStep : ℕ → Option ℕ) (ws : List (Option ℕ → ℕ))
    (o : Option ℕ) : List ℕ :=
  (List.range ws.length).map fun i =>
    (ws.getD i (fun _ => 0)) (floatLeafClockOpt addStep delayStep ws.length i o)

theorem evalWithClocks_getD (addStep delayStep : ℕ → Option ℕ) (ws : List (Option ℕ → ℕ))
    (o : Option ℕ) (i : ℕ) (hi : i < ws.length) :
    (evalWithClocks addStep delayStep ws o).getD i 0 =
      (ws.getD i (fun _ => 0)) (floatLeafClockOpt addStep delayStep ws.length i o) := by
  simp [evalWithClocks, List.getD_eq_getElem?_getD, hi]

theorem floatTreeStage_evalWithClocks (f : FloatFormat) (addStep delayStep : ℕ → Option ℕ)
    (ws : List (Option ℕ → ℕ)) (hge : 2 ≤ ws.length) (o : Option ℕ) :
    floatTreeStage f (evalWithClocks addStep delayStep ws o) =
      evalWithClocks addStep delayStep (timedStageStreams f addStep delayStep ws) o := by
  have hl1 : (floatTreeStage f (evalWithClocks addStep delayStep ws o)).length =
      (ws.length + 1) / 2 := by
    simp [floatTreeStage_length, evalWithClocks]
  have hl2 : (evalWithClocks addStep delayStep (timedStageStreams f addStep delayStep ws) o).length =
      (ws.length + 1) / 2 := by
    simp [evalWithClocks, timedStageStreams_length]
  apply List.ext_getElem (by omega)
  intro q hq1 hq2
  have hq : q < (ws.length + 1) / 2 := by omega
  have h1 : (floatTreeStage f (evalWithClocks addStep delayStep ws o))[q]'hq1 =
      (floatTreeStage f (evalWithClocks addStep delayStep ws o)).getD q 0 := by
    simp [List.getD_eq_getElem?_getD, hq1]
  have h2 : (evalWithClocks addStep delayStep (timedStageStreams f addStep delayStep ws) o)[q]'hq2 =
      (evalWithClocks addStep delayStep (timedStageStreams f addStep delayStep ws) o).getD q 0 := by
    simp [List.getD_eq_getElem?_getD, hq2]
  have hl0 : (evalWithClocks addStep delayStep ws o).length = ws.length := by
    simp [evalWithClocks]
  rw [h1, h2, floatTreeStage_getD f _ q (by rw [hl0]; exact hq), hl0,
      evalWithClocks_getD _ _ _ o q (by rw [timedStageStreams_length]; exact hq),
      timedStageStreams_getD f addStep delayStep ws q hq,
      timedStageStreams_length]
  by_cases hp : q < ws.length / 2
  · rw [ite_eq_left hp, ite_eq_left hp,
        evalWithClocks_getD _ _ _ o (2 * q) (by omega),
        evalWithClocks_getD _ _ _ o (2 * q + 1) (by omega),
        floatLeafClockOpt_step _ _ hge (2 * q) o,
        floatLeafClockOpt_step _ _ hge (2 * q + 1) o,
        ite_eq_left (by omega), ite_eq_left (by omega),
        show (2 * q) / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]
  · rw [ite_eq_right hp, ite_eq_right hp,
        evalWithClocks_getD _ _ _ o (2 * q) (by omega),
        floatLeafClockOpt_step _ _ hge (2 * q) o,
        ite_eq_right (by omega), show (2 * q) / 2 = q by omega]

theorem addNodeStep_addSettings (p : SourceConfig) (first : Bool) (en : ℕ → Bool) :
    addNodeStep (addSettings p first) en = floatCfgAddStep p en := rfl

theorem delayNodeStep_cfg (p : SourceConfig) (en : ℕ → Bool) :
    delayNodeStep p.latency (gate p) en = floatCfgDelayStep p en := rfl

theorem stage_rest_timed {en : ℕ → Bool} {inputs : ℕ → ℕ → Option WireVal}
    {f : FloatFormat} (hv : f.Valid) (p : SourceConfig) (hL : 0 ≤ p.latency)
    (ts : List SourceTree) (ws : List (Option ℕ → ℕ))
    (h : List.Forall₂ (TreeStreamRep en inputs f) ts ws) :
    List.Forall₂ (TreeStreamRep en inputs f) (sourceStage p false ts)
      (timedStageStreams f (floatCfgAddStep p en) (floatCfgDelayStep p en) ws) := by
  induction ts using sourceStage.induct generalizing ws with
  | case1 => cases h; exact List.Forall₂.nil
  | case2 a =>
      cases h with
      | cons ha hrest =>
          cases hrest
          exact List.Forall₂.cons (by simpa [delayNodeStep_cfg, firstInput] using rep_delay_src p.latency (gate p) hL ha)
            List.Forall₂.nil
  | case3 a b rest ih =>
      cases h with
      | cons ha h2 =>
          cases h2 with
          | cons hb hrest =>
              simp only [sourceStage, firstInput, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, timedStageStreams]
              exact List.Forall₂.cons
                (by simpa [addNodeStep_addSettings] using rep_add_src hv (addSettings p false) hL ha hb)
                (ih _ hrest)

theorem stage_first_timed {en : ℕ → Bool} {inputs : ℕ → ℕ → Option WireVal}
    {f : FloatFormat} (hv : f.Valid) (p : SourceConfig)
    (hf : p.floatingPoint = true) (hL : 0 ≤ p.latency) (ns : List ℕ) (x : ℕ → ℕ → ℕ)
    (hcast : ∀ i ∈ ns, TreeStreamRep en inputs f
      (.floatCast (selectedFraction p) (packedWidth p) (.input i)) (fun o => match o with | some s => x i s | none => 0))
    :
    List.Forall₂ (TreeStreamRep en inputs f) (sourceStage p true (ns.map .input))
      (timedStageStreams f (floatCfgAddStep p en) (floatCfgDelayStep p en)
        (ns.map fun i o => match o with | some s => x i s | none => 0)) := by
  induction ns using List.twoStepInduction with
  | nil => exact List.Forall₂.nil
  | singleton a =>
      simp only [sourceStage, List.map_cons, List.map_nil, firstInput, hf, Bool.and_true, ↓reduceIte]
      exact List.Forall₂.cons
        (rep_delay_src p.latency (gate p) hL (hcast a (by simp))) List.Forall₂.nil
  | cons_cons a b rest ih =>
      simp only [List.map_cons, sourceStage, firstInput, hf, Bool.and_true, ↓reduceIte,
        timedStageStreams]
      refine List.Forall₂.cons
        (by simpa [addNodeStep_addSettings] using
          rep_add_src hv (addSettings p true) hL (hcast a (by simp)) (hcast b (by simp))) ?_
      exact ih (fun i hi => hcast i (by simp [hi]))

theorem reduce_timed {en : ℕ → Bool} {inputs : ℕ → ℕ → Option WireVal}
    {f : FloatFormat} (hv : f.Valid) (p : SourceConfig) (hL : 0 ≤ p.latency) :
    ∀ (m : ℕ) (ts : List SourceTree) (ws : List (Option ℕ → ℕ)), ts.length = m →
      List.Forall₂ (TreeStreamRep en inputs f) ts ws → ts ≠ [] →
      ∃ T V, reduceSource p false ts = some T ∧
        TreeStreamRep en inputs f T V ∧
        ∀ o, floatTreeFold f (evalWithClocks (floatCfgAddStep p en) (floatCfgDelayStep p en) ws o) =
          some (V o) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ts ws hm h hne
    rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact absurd rfl hne
    · cases h with
      | cons ha hrest =>
          cases hrest
          refine ⟨a, _, by rw [reduceSource], ha, fun o => ?_⟩
          simp [evalWithClocks, floatLeafClockOpt_le_one (n := 1) _ _ (by decide),
            floatTreeFold_singleton]
    · have hlen2 : 2 ≤ (a :: b :: rest).length := by simp
      have hwlen : ws.length = (a :: b :: rest).length := h.length_eq.symm
      have hst := stage_rest_timed hv p hL _ _ h
      have hslen := sourceStage_length p false (a :: b :: rest)
      have hlt : (sourceStage p false (a :: b :: rest)).length < m := by
        rw [hslen, ← hm]; simp only [List.length_cons]; omega
      obtain ⟨T, V, hT, hrep, hfold⟩ := ih _ hlt _ _ rfl hst
        (sourceStage_nonempty p false _ (by simp))
      refine ⟨T, V, by rw [reduceSource]; exact hT, hrep, fun o => ?_⟩
      have hev : 2 ≤ (evalWithClocks (floatCfgAddStep p en) (floatCfgDelayStep p en) ws o).length := by
        simp [evalWithClocks, hwlen]
      obtain ⟨u, v, zs, huv⟩ : ∃ u v zs,
          evalWithClocks (floatCfgAddStep p en) (floatCfgDelayStep p en) ws o = u :: v :: zs := by
        rcases hq : evalWithClocks (floatCfgAddStep p en) (floatCfgDelayStep p en) ws o with
          _ | ⟨u, _ | ⟨v, zs⟩⟩
        · rw [hq] at hev; simp at hev
        · rw [hq] at hev; simp at hev
        · exact ⟨u, v, zs, rfl⟩
      rw [huv, floatTreeFold_cons_cons, ← huv,
          floatTreeStage_evalWithClocks f _ _ ws (by omega) o]
      exact hfold o

theorem reduceSource_true_eq (p : SourceConfig) (xs : List SourceTree) (h : 2 ≤ xs.length) :
    reduceSource p true xs = reduceSource p false (sourceStage p true xs) := by
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at h
  · simp at h
  · rw [reduceSource]

theorem range_getLast (n : ℕ) (hn : 1 ≤ n) : (List.range n).getLast? = some (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [List.range_succ]

/-- Master source-bound floating-tree core for EVERY `n ≥ 2`, `0 ≤ p.latency`,
and BOTH `p.dvalidEn = false` and `p.dvalidEn = true` (including non-power-of-two
enabled coherent trees). -/
theorem float_all_count_core {en : ℕ → Bool} {inputs : ℕ → ℕ → Option WireVal}
    {f : FloatFormat} (hv : f.Valid) (p : SourceConfig)
    (hf : p.floatingPoint = true) (hL : 0 ≤ p.latency) (n : ℕ) (hn : 2 ≤ n)
    (x : ℕ → ℕ → ℕ)
    (hcast : ∀ i < n, TreeStreamRep en inputs f
      (.floatCast (selectedFraction p) (packedWidth p) (.input i))
      (fun o => match o with | some s => x i s | none => 0))
    :
    ∃ T V, dataSource p n = some (.unsignedCast T) ∧
      TreeStreamRep en inputs f T V ∧
      ∀ o, floatTreeFold f
        (floatOriginFrame (floatCfgAddStep p en) (floatCfgDelayStep p en) x n o) = some (V o) := by
  have hlen : ((List.range n).map SourceTree.input).length = n := by simp
  let leaves : List (Option ℕ → ℕ) :=
    (List.range n).map fun i o => match o with | some s => x i s | none => 0
  have hst := stage_first_timed hv p hf hL (List.range n) x
    (fun i hi => hcast i (List.mem_range.mp hi))
  obtain ⟨T, V, hT, hrep, hfold⟩ := reduce_timed hv p hL _ _ _ rfl hst
    (sourceStage_nonempty p true _ (by
      intro h; have := congrArg List.length h; simp at this; omega))
  refine ⟨T, V, ?_, hrep, fun o => ?_⟩
  · simp [dataSource, reduceSource_true_eq p _ (by rw [hlen]; exact hn), hT, hf,
      show 1 < n by omega]
  · have hfr : floatOriginFrame (floatCfgAddStep p en) (floatCfgDelayStep p en) x n o =
        evalWithClocks (floatCfgAddStep p en) (floatCfgDelayStep p en) leaves o := by
      apply List.ext_getElem (by simp [floatOriginFrame, evalWithClocks, leaves])
      intro i hi1 hi2
      have hi : i < n := by simpa [floatOriginFrame] using hi1
      simp only [floatOriginFrame, evalWithClocks, leaves, List.length_map, List.length_range,
        List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    rw [hfr]
    have hev : 2 ≤ (evalWithClocks (floatCfgAddStep p en) (floatCfgDelayStep p en) leaves o).length := by
      simp [evalWithClocks, leaves]; exact hn
    obtain ⟨u, v, zs, huv⟩ : ∃ u v zs,
        evalWithClocks (floatCfgAddStep p en) (floatCfgDelayStep p en) leaves o = u :: v :: zs := by
      rcases hq : evalWithClocks (floatCfgAddStep p en) (floatCfgDelayStep p en) leaves o with
        _ | ⟨u, _ | ⟨v, zs⟩⟩
      · rw [hq] at hev; simp at hev
      · rw [hq] at hev; simp at hev
      · exact ⟨u, v, zs, rfl⟩
    rw [huv, floatTreeFold_cons_cons, ← huv,
        floatTreeStage_evalWithClocks f _ _ leaves (by simp [leaves]; exact hn) o]
    exact hfold o

theorem effectiveFormat_width (cfg : SourceConfig) (W : ℕ) (hv : (effectiveFormat cfg W).Valid) :
    (effectiveFormat cfg W).width = W := by
  have := hv.1
  simp only [FloatFormat.width, effectiveFormat] at this ⊢
  omega

end TreeProofs

/-! ## Effective format and `exp_width` -/

theorem reinterpret_effective (cfg : SourceConfig) (v : WireVal) (W : ℕ) (hw : v.ty.width = W) :
    reinterpretToFloat (selectedFraction cfg) v =
      if (effectiveFormat cfg W).Valid then some ⟨.float (effectiveFormat cfg W), v.bits⟩
      else none := by
  simp only [reinterpretToFloat, hw, effectiveFormat]
  rfl

theorem floating_single_effective_format (cfg : SourceConfig) (hs : cfg.floatType ≠ 2) (W : ℕ) :
    effectiveFormat cfg W = ⟨W - 24, 24⟩ ∧ effectiveFormat cfg 32 = singleFormat := by
  simp [effectiveFormat, selectedFraction, hs, singleFormat]

theorem floating_custom_effective_format (cfg : SourceConfig) (hf : cfg.floatingPoint = true)
    (hc : cfg.floatType = 2) (W : ℕ) :
    effectiveFormat cfg W = ⟨W - cfg.fracWidth.toNat, cfg.fracWidth.toNat⟩ := by
  simp [effectiveFormat, selectedFraction, hf, hc]

theorem custom_format_checked (cfg : SourceConfig) (hf : cfg.floatingPoint = true)
    (hc : cfg.floatType = 2) (hok : validation cfg = none) :
    packedWidth cfg = some (cfg.expWidth.toNat + cfg.fracWidth.toNat) ∧
    effectiveFormat cfg (cfg.expWidth.toNat + cfg.fracWidth.toNat) =
      ⟨cfg.expWidth.toNat, cfg.fracWidth.toNat⟩ := by
  obtain ⟨he, _, hp, _⟩ := ((validation_exact cfg).mp hok).2.2.2.2 hf hc
  rw [(floating_custom_effective_format cfg hf hc _)]
  simp [packedWidth, hf, hc]
  omega

theorem floating_singleton_passthrough (cfg : SourceConfig) (h1 : cfg.nInputs = 1)
    (hok : validation cfg = none)
    (en : ℕ → Bool) (inputs : ℕ → ℕ → Option WireVal) (syncIn : ℕ → Option WireVal) :
    sourceForConfig cfg = some (.input 0) ∧ syncDelayLatency cfg = 0 ∧
    (∀ t, evalFloatForConfig cfg en inputs t = (inputs 0 t).bind (widthCheck (packedWidth cfg))) ∧
    (∀ t, evalFloatSyncForConfig cfg en syncIn t = syncIn t) := by
  have hs : sourceForConfig cfg = some (.input 0) := by
    simp [sourceForConfig, hok, h1, dataSource_one]
  have hsync : syncDelayLatency cfg = 0 := by simp [syncDelayLatency, h1, sourceStages_one]
  simp [hs, hsync, evalFloatForConfig, h1, evalFloatSyncForConfig, hok]

theorem floating_all_mode_contract (cfg : SourceConfig)
    (hf : cfg.floatingPoint = true) (hN : 2 ≤ cfg.nInputs) (hok : validation cfg = none)
    (W : ℕ) (hw : packedWidth cfg = none ∨ packedWidth cfg = some W)
    (hv : (effectiveFormat cfg W).Valid)
    (en : ℕ → Bool) (inputs : ℕ → ℕ → Option WireVal) (x : ℕ → ℕ → ℕ)
    (hin : ∀ i < cfg.nInputs.toNat, ∀ t, ∃ ty : WireType, ty.width = W ∧ inputs i t = some ⟨ty, x i t⟩) :
    ∃ T, sourceForConfig cfg = some (.unsignedCast T) ∧ ∀ t,
      evalFloatForConfig cfg en inputs t =
        (floatTreeFold (effectiveFormat cfg W)
          (floatOriginFrame (floatCfgAddStep cfg en) (floatCfgDelayStep cfg en) x
            cfg.nInputs.toNat (some t))).map fun w => ⟨.fixed W false 0, w⟩ := by
  have hL := ((validation_exact cfg).mp hok).2.2.1
  obtain ⟨T, V, hT, hrep, hfold⟩ := float_all_count_core (en := en) (inputs := inputs)
    hv cfg hf hL cfg.nInputs.toNat (by omega) x
    (fun i hi => rep_cast_src _ hw hv (hin i hi))
  have hsrc : sourceForConfig cfg = some (.unsignedCast T) := by
    simp [sourceForConfig, hok, hT]
  refine ⟨T, hsrc, fun t => ?_⟩
  simp only [evalFloatForConfig, hsrc, Option.bind_some, show cfg.nInputs ≠ 1 by omega,
    ↓reduceIte, rep_unsigned_src hrep t, hfold (some t), Option.map_some,
    effectiveFormat_width cfg W hv]

theorem floatOriginFrame_same_step (step : ℕ → Option ℕ) (x : ℕ → ℕ → ℕ) (n t : ℕ) :
    floatOriginFrame step step x n (some t) =
      match iterStep (treeDepth n) step t with
      | some s => inputFrame x n s
      | none => List.replicate n 0 := by
  cases h : iterStep (treeDepth n) step t with
  | none =>
      apply List.ext_getElem (by simp [floatOriginFrame])
      intro i hi1 hi2
      simp [floatOriginFrame, floatLeafClockOpt_same_step, h]
  | some s =>
      apply List.ext_getElem (by simp [floatOriginFrame, inputFrame])
      intro i hi1 hi2
      simp [floatOriginFrame, inputFrame, floatLeafClockOpt_same_step, h]

theorem floatOriginFrame_pow2 (addStep delayStep : ℕ → Option ℕ) (x : ℕ → ℕ → ℕ) (k t : ℕ) :
    floatOriginFrame addStep delayStep x (2 ^ k) (some t) =
      match iterStep k addStep t with
      | some s => inputFrame x (2 ^ k) s
      | none => List.replicate (2 ^ k) 0 := by
  cases h : iterStep k addStep t with
  | none =>
      apply List.ext_getElem (by simp [floatOriginFrame])
      intro i hi1 hi2
      have hi : i < 2 ^ k := by simpa [floatOriginFrame] using hi1
      simp [floatOriginFrame, floatLeafClockOpt_pow2 _ _ k i hi, h]
  | some s =>
      apply List.ext_getElem (by simp [floatOriginFrame, inputFrame])
      intro i hi1 hi2
      have hi : i < 2 ^ k := by simpa [floatOriginFrame] using hi1
      simp [floatOriginFrame, inputFrame, floatLeafClockOpt_pow2 _ _ k i hi, h]

theorem float_steps (cfg : SourceConfig) (en : ℕ → Bool) :
    floatCfgAddStep cfg en = (if cfg.dvalidEn then enabledOriginStep cfg.latency.toNat en
      else clockOriginStep cfg.latency.toNat) ∧
    floatCfgDelayStep cfg en = (if cfg.dvalidEn then enabledOriginStep cfg.latency.toNat en
      else clockOriginStep cfg.latency.toNat) := by
  have hz : enabledOriginStep 0 en = clockOriginStep 0 := by funext t; simp [clockOriginStep]
  by_cases h : 0 < cfg.latency
  · simp [floatCfgAddStep, floatCfgDelayStep, gate, h]
  · simp [floatCfgAddStep, floatCfgDelayStep, gate, h, show cfg.latency.toNat = 0 by omega, hz]

theorem floating_full_family_contract (cfg : SourceConfig) (hf : cfg.floatingPoint = true)
    (hn : 2 ≤ cfg.nInputs) (hok : validation cfg = none)
    (W : ℕ) (hw : packedWidth cfg = none ∨ packedWidth cfg = some W)
    (hv : (effectiveFormat cfg W).Valid)
    (en : ℕ → Bool) (inputs : ℕ → ℕ → Option WireVal) (x : ℕ → ℕ → ℕ)
    (hin : ∀ i < cfg.nInputs.toNat, ∀ t, ∃ ty : WireType, ty.width = W ∧ inputs i t = some ⟨ty, x i t⟩)
    (syncTy : WireType) (sy : ℕ → ℕ) (t : ℕ) :
    let n := cfg.nInputs.toNat
    let d := Nat.clog 2 n * cfg.latency.toNat
    let origin := if cfg.dvalidEn then enabledOriginStep d en t else clockOriginStep d t
    evalFloatForConfig cfg en inputs t =
      (floatTreeFold (effectiveFormat cfg W)
        (match origin with
        | some s => inputFrame x n s
        | none => List.replicate n 0)).map (fun w => ⟨.fixed W false 0, w⟩) ∧
    evalFloatSyncForConfig cfg en (fun u => some ⟨syncTy, sy u⟩) t =
      some ⟨syncTy, match origin with | some s => sy s | none => 0⟩ := by
  obtain ⟨_, _, he⟩ := floating_all_mode_contract cfg hf hn hok W hw hv en inputs x hin
  have hlat : (syncDelayLatency cfg).toNat = Nat.clog 2 cfg.nInputs.toNat * cfg.latency.toNat := by
    rw [total_latency_exact, Int.toNat_mul (by omega) (((validation_exact cfg).mp hok).2.2.1), Int.toNat_natCast]
  dsimp only
  constructor
  · rw [he, (float_steps cfg en).1, (float_steps cfg en).2, floatOriginFrame_same_step,
      treeDepth, stages_exact]
    cases hd : cfg.dvalidEn <;> simp [iterStep_clockOriginStep, iterStep_enabledOriginStep]
  · simp only [evalFloatSyncForConfig, hok, ↓reduceIte, hlat]
    generalize hD : Nat.clog 2 cfg.nInputs.toNat * cfg.latency.toNat = D
    by_cases hd : D = 0
    · cases hb : cfg.dvalidEn <;> simp [hd, clockOriginStep]
    have hl : 0 < cfg.latency := by
      by_contra h
      rw [show cfg.latency.toNat = 0 by omega, Nat.mul_zero] at hD
      omega
    cases hb : cfg.dvalidEn
    · simp only [gate, hb, Bool.false_and, Bool.false_eq_true, hd, ↓reduceIte, optWireDelayStep]
      cases clockOriginStep D t <;> rfl
    · simp only [gate, hb, hl, decide_true, Bool.and_self, hd, ↓reduceIte, enabledDelaySpec]
      cases enabledOriginStep D en t <;> rfl

/-! ## Concrete kernel-checked witnesses -/

/-- `1.0 + 2.0 + 3.0 + 4.0 = 10.0` in `XFloat_8_24`, as `(1+2)+(3+4)`. -/
theorem float_single_four_sum_witness :
    floatTreeFold singleFormat [0x3f800000, 0x40000000, 0x40400000, 0x40800000] =
      some 0x41200000 := by
  simp only [floatTreeFold_cons_cons, floatTreeStage, floatTreeFold_singleton]
  decide

/-- Pairing order matters: `(2^24 + 1) + (-2^24 + 0) = +0` but
`(2^24 + -2^24) + (1 + 0) = 1`. -/
theorem float_single_nonassociative_witness :
    floatTreeFold singleFormat [0x4b800000, 0x3f800000, 0xcb800000, 0x00000000] = some 0 ∧
    floatTreeFold singleFormat [0x4b800000, 0xcb800000, 0x3f800000, 0x00000000] =
      some 0x3f800000 := by
  simp only [floatTreeFold_cons_cons, floatTreeStage, floatTreeFold_singleton]
  decide

/-- The denormal operand `0x00400000` is read as `+0`. -/
theorem float_single_subnormal_flush_witness :
    floatDecode singleFormat 0x00400000 = .zero false ∧
    addFloat singleFormat 0x00400000 0x00000000 = 0x00000000 := by decide

/-- `2^-126 + -(2^-126 + 2^-149) = -2^-149` is denormal before rounding: `-0`. -/
theorem float_single_underflow_flush_witness :
    addFloat singleFormat 0x00800000 0x80800001 = 0x80000000 := by decide

/-- `FLT_MAX + FLT_MAX = +Inf`. -/
theorem float_single_overflow_inf_witness :
    addFloat singleFormat 0x7f7fffff 0x7f7fffff = 0x7f800000 := by decide

/-- `+Inf + -Inf = qNaN`. -/
theorem float_single_inf_cancel_nan_witness :
    addFloat singleFormat 0x7f800000 0xff800000 = 0x7fc00000 := by decide

/-- `(-0) + (-0) = -0` and `(-0) + (+0) = +0`. -/
theorem float_single_signed_zero_witness :
    addFloat singleFormat 0x80000000 0x80000000 = 0x80000000 ∧
    addFloat singleFormat 0x80000000 0x00000000 = 0x00000000 := by decide

def customHalfConfig : SourceConfig :=
  { nInputs := 2, floatingPoint := true, floatType := 2, expWidth := 5, fracWidth := 11 }

def customHalfInputs : ℕ → ℕ → Option WireVal
  | 0, _ => some ⟨.fixed 16 false 0, 0x3e00⟩
  | 1, _ => some ⟨.fixed 16 false 0, 0x4080⟩
  | _, _ => none

theorem customHalf_source :
    sourceForConfig customHalfConfig = some (.unsignedCast
      (.add (addSettings customHalfConfig true)
        (.floatCast 11 (some 16) (.input 0)) (.floatCast 11 (some 16) (.input 1)))) := by
  have h : validation customHalfConfig = none := by decide
  simp only [sourceForConfig, h, ↓reduceIte]
  simp [dataSource, List.range_succ, reduceSource, sourceStage, firstInput,
    customHalfConfig, selectedFraction, packedWidth]

theorem float_custom_half_witness (en : ℕ → Bool) :
    effectiveFormat customHalfConfig 16 = ⟨5, 11⟩ ∧
    evalFloatForConfig customHalfConfig en customHalfInputs 1 =
      some ⟨.fixed 16 false 0, 0x4380⟩ ∧
    evalFloatForConfig customHalfConfig en customHalfInputs 0 =
      some ⟨.fixed 16 false 0, 0⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [evalFloatForConfig, customHalf_source]
    simp only [Option.bind_some, evalFloatSourceTree, addNodeStep, addSettings, gate,
      customHalfConfig, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    decide
  · rw [evalFloatForConfig, customHalf_source]
    simp only [Option.bind_some, evalFloatSourceTree, addNodeStep, addSettings, gate,
      customHalfConfig, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    decide

end Casper.Blocks.AdderTreeFamily

namespace Casper.Blocks.AdderTreeFamily
namespace Simulink
open Casper.Simulink

inductive Pin (c : SourceConfig)
  | din (i : Fin c.nInputs.toNat)
  | enable (h : c.dvalidEn = true)

def inputs (c : SourceConfig) (w : Nat) : Ports :=
  ⟨Pin c, fun
    | .din _ => packed w
    | .enable _ => flagTy, true⟩

def outputs (w : Nat) : Ports := single (packed w)
def latency (c : SourceConfig) : Nat := Nat.clog 2 c.nInputs.toNat * c.latency.toNat

variable {c : SourceConfig} {w : Nat}

def enabled (x : Stream (inputs c w)) (t : Nat) : Bool :=
  if h : c.dvalidEn then (x t).data (.enable h) == 1 else true

def word (x : Stream (inputs c w)) (i t : Nat) : Nat :=
  if h : i < c.nInputs.toNat then ((x t).data (.din ⟨i, h⟩)).toNat else 0

def wires (x : Stream (inputs c w)) (i t : Nat) : Option WireVal :=
  some ⟨.fixed w false 0, word x i t⟩

def block (c : SourceConfig) (w : Nat) : SimulinkBlock (inputs c w) (outputs w) :=
  ⟨fun x t =>
    let y := evalFloatForConfig c (enabled x) (wires x) t
    let s := evalFloatSyncForConfig c (enabled x)
      (fun k => some ⟨.fixed 1 false 0, (x k).sync.toNat⟩) t
    ⟨fun _ => BitVec.ofNat w ((y.map WireVal.bits).getD 0),
      (s.map WireVal.bits).getD 0 == 1⟩⟩

def origin (x : Stream (inputs c w)) (t : Nat) : Option Nat :=
  if c.dvalidEn then enabledOriginStep (latency c) (enabled x) t
  else clockOriginStep (latency c) t

theorem spec (hf : c.floatingPoint = true) (hn : 2 ≤ c.nInputs) (hok : validation c = none)
    (hw : packedWidth c = none ∨ packedWidth c = some w) (hv : (effectiveFormat c w).Valid)
    (x : Stream (inputs c w)) (t : Nat) :
    let xs := match origin x t with
      | some k => inputFrame (word x) c.nInputs.toNat k
      | none => List.replicate c.nInputs.toNat 0
    ((block c w).run x t).data () =
      BitVec.ofNat w ((floatTreeFold (effectiveFormat c w) xs).getD 0) ∧
    ((block c w).run x t).sync = ((origin x t).map (pulses x)).getD false := by
  obtain ⟨hy, hs⟩ := floating_full_family_contract c hf hn hok w hw hv (enabled x)
    (wires x) (word x) (fun _ _ _ => ⟨.fixed w false 0, rfl, rfl⟩)
    (.fixed 1 false 0) (fun k => (x k).sync.toNat) t
  constructor
  · simp [block, hy, origin, latency, Function.comp_def]
    rfl
  · change (true && ((Option.map WireVal.bits (evalFloatSyncForConfig c (enabled x)
      (fun k => some ⟨.fixed 1 false 0, (x k).sync.toNat⟩) t)).getD 0 == 1)) = _
    rw [hs]
    change (true && ((match origin x t with
      | some s => (x s).sync.toNat
      | none => 0) == 1)) = _
    cases origin x t with
    | none => rfl
    | some s => simp [pulses]

theorem sync (hf : c.floatingPoint = true) (hn : 2 ≤ c.nInputs) (hok : validation c = none)
    (hw : packedWidth c = none ∨ packedWidth c = some w) (hv : (effectiveFormat c w).Valid)
    (fixed : c.dvalidEn = false ∨ latency c = 0) : SyncContract (block c w) (latency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change ((block c w).run x t).sync = _
  rw [(spec hf hn hok hw hv x t).2]
  rcases fixed with h | h
  · by_cases ht : latency c ≤ t <;> simp [origin, h, clockOriginStep, shift, ht]
  · simp [origin, h, enabledOriginStep, clockOriginStep, shift]

end Simulink
end Casper.Blocks.AdderTreeFamily
