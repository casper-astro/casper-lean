/-
Independent arithmetic and bit-test specification for the resolved convert_of
family. None of the specification functions calls the generated netlist, its
runner, convertOfWord, convertOfFlag, or the primitive conversion function.
-/
import CasperLean.Blocks.ConvertOfConfig
import CasperLean.Core.FixedProofs

namespace Casper.ConvertOfFamily

open Casper.HW Casper.Convert

/-- Mathematical two's-complement interpretation of a declared-width word.
Canonical physical input words additionally satisfy `raw < 2^w`. -/
def decode (w raw : ℕ) : ℤ :=
  if 2^(w-1) ≤ raw ∧ 0 < w then (raw : ℤ) - 2^w else raw

/-- Quantization in output-LSB units, before overflow handling. The three
branches are the three quantization choices exposed by the source mask. -/
def quantized (c : Config) (raw : ℕ) : ℤ :=
  let x := decode c.wi.toNat raw
  if c.bo ≥ c.bi then x * 2^(c.bo-c.bi).toNat
  else
    let d : ℤ := 2^(c.bi-c.bo).toNat
    let k := x / d
    let r := x % d
    match c.quantization with
    | .truncate => k
    | .nearestAway =>
      if 2*r < d then k else if d < 2*r then k+1 else if 0 ≤ x then k+1 else k
    | .nearestEven =>
      if 2*r < d then k else if d < 2*r then k+1 else k + k%2

/-- Signed representable bounds. These apply to productive, positive output widths. -/
def lower (c : Config) : ℤ := -2^(c.wo.toNat-1)
def upper (c : Config) : ℤ := 2^(c.wo.toNat-1)-1

/-- The documented hardware interpretation of Error is Wrap; Error remains
distinct in Config and in `errorDiagnostic` below. This is a model interpretation,
not a proof that the raw CASPER token is accepted by an installed vendor library. -/
def fitted (c : Config) (raw : ℕ) : ℤ :=
  let y := quantized c raw
  match c.overflow with
  | .saturate => max (lower c) (min (upper c) y)
  | .wrap | .flagError =>
    let residue := y % (2 : ℤ)^c.wo.toNat
    if 2^(c.wo.toNat-1) ≤ residue then residue - 2^c.wo.toNat else residue

/-- Public output bit pattern, independent of the executable primitive. -/
def word (c : Config) (raw : ℕ) : ℕ :=
  (fitted c raw % (2 : ℤ)^c.wo.toNat).toNat

/-- Representability after quantization and before fitting. -/
def outOfRange (c : Config) (raw : ℕ) : Bool :=
  decide (quantized c raw < lower c ∨ upper c < quantized c raw)

def errorDiagnostic (c : Config) (raw : ℕ) : Bool :=
  decide (c.overflow = .flagError) && outOfRange c raw

theorem decode_eq_fixed (w raw : ℕ) :
    decode w raw = Casper.Fixed.ofBits true w raw := by
  simp [decode, Casper.Fixed.ofBits]

theorem quantized_eq_primitive (c : Config) (raw : ℕ) :
    quantized c raw = Casper.Fixed.requant c.toLegacy.q
      (Casper.Fixed.ofBits true c.wi.toNat raw) c.bi c.bo := by
  cases hq : c.quantization <;>
    simp [quantized, Config.toLegacy, Quantization.toFixed, hq, Casper.Fixed.requant, Casper.Fixed.round,
      decode_eq_fixed]

theorem fitted_eq_primitive (c : Config) (raw : ℕ) :
    fitted c raw = Casper.Fixed.fit c.toLegacy.o true c.wo.toNat
      (Casper.Fixed.requant c.toLegacy.q
        (Casper.Fixed.ofBits true c.wi.toNat raw) c.bi c.bo) := by
  rw [← quantized_eq_primitive]
  cases ho : c.overflow <;>
    simp [fitted, Config.toLegacy, Overflow.hardware, ho, Casper.Fixed.fit, Casper.Fixed.lo,
      Casper.Fixed.hi, lower, upper]

/-- Arithmetic bridge used by the complete runner theorem; the public formula
does not depend on the runner or the primitive implementation. -/
theorem word_eq_legacy (c : Config) (raw : ℕ) :
    word c raw = convertOfWord c.toLegacy raw := by
  unfold word
  rw [fitted_eq_primitive]
  rfl

theorem word_width (c : Config) (raw : ℕ) : word c raw < 2^c.wo.toNat := by
  exact Casper.Fixed.toBits_lt _ _

theorem fitted_range (c : Config) (hwo : 0 < c.wo) (raw : ℕ) :
    lower c ≤ fitted c raw ∧ fitted c raw ≤ upper c := by
  rw [fitted_eq_primitive]
  have hw : 0 < c.wo.toNat := by omega
  have h := Casper.Fixed.fit_signed_bounds c.toLegacy.o c.wo.toNat
    (Casper.Fixed.requant c.toLegacy.q
      (Casper.Fixed.ofBits true c.wi.toNat raw) c.bi c.bo) hw
  constructor
  · exact h.1
  · have := h.2
    unfold upper
    omega

/-- Decoding the output recovers exactly the overflow-fitted mathematical value. -/
theorem word_decodes (c : Config) (hwo : 0 < c.wo) (raw : ℕ) :
    decode c.wo.toNat (word c raw) = fitted c raw := by
  rw [decode_eq_fixed]
  unfold word
  have h := fitted_range c hwo raw
  exact Casper.Fixed.ofBits_toBits_signed c.wo.toNat _ (by omega) h.1 (by
    have := h.2
    unfold upper at this
    omega)

theorem input_range (c : Config) (hwi : 0 < c.wi) (raw : ℕ)
    (hraw : raw < 2^c.wi.toNat) :
    -(2 : ℤ)^(c.wi.toNat-1) ≤ decode c.wi.toNat raw ∧
      decode c.wi.toNat raw < (2 : ℤ)^(c.wi.toNat-1) := by
  rw [decode_eq_fixed]
  exact Casper.Fixed.ofBits_signed_bounds _ _ (by omega) hraw

theorem errorDiagnostic_iff (c : Config) (raw : ℕ) :
    errorDiagnostic c raw = true ↔ c.overflow = .flagError ∧
      (quantized c raw < lower c ∨ upper c < quantized c raw) := by
  simp [errorDiagnostic, outOfRange]

/-- Exact rescaling when the output retains or adds fractional bits. -/
theorem quantized_shift_left (c : Config) (raw : ℕ) (h : c.bi ≤ c.bo) :
    quantized c raw = decode c.wi.toNat raw * 2^(c.bo-c.bi).toNat := by
  simp [quantized, h]

theorem quantized_equal_binary_points (c : Config) (raw : ℕ) (h : c.bo = c.bi) :
    quantized c raw = decode c.wi.toNat raw := by
  simp [quantized, h]

/-- Truncation is floor division, including negative inputs. -/
theorem truncation_interval (c : Config) (raw : ℕ)
    (hq : c.quantization = .truncate) (hbp : c.bo < c.bi) :
    let d : ℤ := 2^(c.bi-c.bo).toNat
    d * quantized c raw ≤ decode c.wi.toNat raw ∧
      decode c.wi.toNat raw < d * (quantized c raw + 1) := by
  have hd : (0 : ℤ) < 2^(c.bi-c.bo).toNat := by positivity
  have he := Int.emod_add_mul_ediv (decode c.wi.toNat raw) ((2 : ℤ)^(c.bi-c.bo).toNat)
  have hr0 := Int.emod_nonneg (decode c.wi.toNat raw) (ne_of_gt hd)
  have hr1 := Int.emod_lt_of_pos (decode c.wi.toNat raw) hd
  simp only [quantized, show ¬ c.bo ≥ c.bi by omega, ↓reduceIte, hq]
  constructor <;> nlinarith

/-- Unsigned extraction followed by signed reinterpretation at point zero. -/
def field (w n raw : Nat) : Int := decode n (raw / 2^(w-n))

def outside (z : Int) := decide (z > 0) || decide (z < -1)

def stockFlag (c : Config) (raw : Nat) : Bool :=
  match detector c with
  | .never => false
  | .raw => decide (decode c.wi.toNat raw ≠ 0)
  | .direct => outside (field c.wi.toNat (sliceCount c) raw)
  | .rounded =>
    let w := (roundedWidth c).toNat
    outside (field w (sliceCount c) (Fixed.toBits w (quantized c raw)))

theorem field_signed (w n raw : Nat) (hn : 0 < n) (hw : n ≤ w) :
    field w n raw = decode w raw / (2 : Int)^(w-n) := by
  have hs : 2^(n-1) ≤ raw / 2^(w-n) ↔ 2^(w-1) ≤ raw := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, show n-1+(w-n) = w-1 by omega]
  have hd : (2 : Int)^(w-n) ∣ (2 : Int)^w := pow_dvd_pow 2 (by omega)
  have he : (2 : Int)^w / 2^(w-n) = 2^n := by
    conv_lhs => lhs; rw [show w = n+(w-n) by omega, pow_add]
    exact Int.mul_ediv_cancel _ (by positivity)
  simp only [field, decode, hs, hn, show 0 < w by omega, and_true, Int.natCast_ediv,
    Int.natCast_pow, Int.cast_ofNat_Int]
  split
  · rw [Int.sub_ediv_of_dvd _ hd, he]
  · rfl

theorem outside_iff (z : Int) (e : Nat) :
    outside (z / 2^e) = true ↔ z < -2^e ∨ (2 : Int)^e ≤ z := by
  have h := Int.ediv_lt_iff_lt_mul (a := z) (b := -1) (c := 2^e) (by positivity)
  have h' := Int.le_ediv_iff_mul_le (a := 1) (b := z) (c := 2^e) (by positivity)
  simp [outside] at *
  omega

theorem quantized_step (c : Config) (raw : Nat) (h : c.bo < c.bi) :
    let k := decode c.wi.toNat raw / (2 : Int)^(c.bi-c.bo).toNat
    k ≤ quantized c raw ∧ quantized c raw ≤ k+1 := by
  cases hq : c.quantization <;>
    simp only [quantized, hq, show ¬c.bo ≥ c.bi by omega, ↓reduceIte] <;>
    omega

/-- Even if all bits are discarded, the extra bit and minimum width two
    suffice to encode the unwrapped rounded value. -/
theorem carry_range (c : Config) (hp : Productive c) (hr : rounding c)
    (raw : Nat) (hb : raw < 2^c.wi.toNat) :
    -(2 : Int)^((roundedWidth c).toNat-1) ≤ quantized c raw ∧
    quantized c raw < (2 : Int)^((roundedWidth c).toNat-1) := by
  have hi := hp.1
  have hs : c.bo < c.bi := by have := hr.1; unfold shift at this; omega
  have hx := input_range c hi raw hb
  have hq := quantized_step c raw hs
  let k := (roundedWidth c).toNat-2
  let d := (c.bi-c.bo).toNat
  have he : c.wi.toNat-1 ≤ k+d := by unfold k d roundedWidth shift; omega
  have hpow := pow_le_pow_right₀ (show (1:Int) ≤ 2 by decide) he
  rw [pow_add] at hpow
  have h1 : -(2:Int)^k ≤ decode c.wi.toNat raw / 2^d := by
    rw [Int.le_ediv_iff_mul_le (by positivity), neg_mul]
    omega
  have h2 : decode c.wi.toNat raw / (2:Int)^d < 2^k := by
    rw [Int.ediv_lt_iff_lt_mul (by positivity)]
    omega
  rw [show (roundedWidth c).toNat-1 = k+1 by unfold k roundedWidth; omega, pow_succ]
  have h3 : (0:Int) < 2^k := by positivity
  unfold d at h1 h2
  omega

theorem rounded_unwrapped (c : Config) (hp : Productive c) (hr : rounding c)
    (raw : Nat) (hb : raw < 2^c.wi.toNat) :
    let w := (roundedWidth c).toNat
    decode w (Fixed.toBits w (quantized c raw)) = quantized c raw := by
  have h := carry_range c hp hr raw hb
  dsimp
  rw [decode_eq_fixed]
  exact Fixed.ofBits_toBits_signed _ _ (by unfold roundedWidth; omega) h.1 h.2

theorem direct_quotient (c : Config) (hp : Productive c) (hr : ¬rounding c)
    (hs : shift c < c.wo) (raw : Nat) :
    quantized c raw / (2:Int)^(c.wo.toNat-1) =
      decode c.wi.toNat raw / 2^(c.wo-1-shift c).toNat := by
  have hw := hp.2.1
  unfold rounding shift at *
  by_cases hg : c.bi ≤ c.bo
  · rw [quantized_shift_left c raw hg]
    conv_lhs => rhs; rw [show c.wo.toNat-1 = (c.wo-1-(c.bo-c.bi)).toNat + (c.bo-c.bi).toNat by
      omega, pow_add]
    exact Int.mul_ediv_mul_of_pos_left _ _ (by positivity)
  · have hq : c.quantization = .truncate := by by_contra h; exact hr ⟨by omega,h⟩
    simp only [quantized, show ¬c.bo ≥ c.bi from hg, ↓reduceIte, hq]
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add,
        show (c.bi-c.bo).toNat + (c.wo.toNat-1) = (c.wo-1-(c.bo-c.bi)).toNat by omega]

theorem overflow_quotient (c : Config) (raw : Nat) :
    outOfRange c raw = outside (quantized c raw / (2:Int)^(c.wo.toNat-1)) := by
  apply Bool.eq_iff_iff.mpr
  rw [outside_iff]
  unfold outOfRange
  rw [decide_eq_true_eq]
  unfold lower upper
  omega

theorem never_fits (c : Config) (hp : Productive c) (h : detector c = .never)
    (raw : Nat) (hb : raw < 2^c.wi.toNat) : outOfRange c raw = false := by
  have hl := (detector_exact c).1.mp h
  have hi := hp.1
  have ho := hp.2.1
  unfold lost at hl
  split at hl
  next hr =>
    have hq := carry_range c hp hr raw hb
    have he : (roundedWidth c).toNat-1 ≤ c.wo.toNat-1 := by omega
    have := pow_le_pow_right₀ (show (1:Int) ≤ 2 by decide) he
    unfold outOfRange
    rw [decide_eq_false_iff_not]
    unfold lower upper
    omega
  next hr =>
    rw [overflow_quotient, direct_quotient c hp hr (by omega)]
    have hx := input_range c hi raw hb
    have he : c.wi.toNat-1 ≤ (c.wo-1-shift c).toNat := by omega
    have := pow_le_pow_right₀ (show (1:Int) ≤ 2 by decide) he
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, outside_iff]
    omega

theorem raw_nonzero_iff (c : Config) (hp : Productive c) (h : detector c = .raw) (raw : Nat) :
    outOfRange c raw = decide (decode c.wi.toNat raw ≠ 0) := by
  have hs := ((detector_exact c).2.1.mp h).2
  have ho := hp.2.1
  unfold shift at hs
  have he : c.wo.toNat-1 ≤ (c.bo-c.bi).toNat := by omega
  have hle := pow_le_pow_right₀ (show (1:Int) ≤ 2 by decide) he
  have hpos : (0:Int) < 2^(c.wo.toNat-1) := by positivity
  rw [overflow_quotient, quantized_shift_left c raw (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [outside_iff, decide_eq_true_eq]
  have hp' : (0:Int) < 2^(c.bo-c.bi).toNat := by positivity
  rcases lt_trichotomy (decode c.wi.toNat raw) 0 with hn | hz | hpv
  · have hstrict := pow_lt_pow_right₀ (show (1:Int) < 2 by decide)
      (show c.wo.toNat-1 < (c.bo-c.bi).toNat by omega)
    have hneg := Int.mul_le_mul_of_nonneg_right (show decode c.wi.toNat raw ≤ -1 by omega) hp'.le
    rw [neg_one_mul] at hneg
    omega
  · rw [hz,zero_mul]; omega
  · have hge := Int.mul_le_mul_of_nonneg_right (show 1 ≤ decode c.wi.toNat raw by omega) hp'.le
    rw [one_mul] at hge
    omega

/-- Both implications hold for every legal format and every physical input word. -/
theorem post_rounding_overflow (c : Config) (hp : Productive c) (raw : Nat)
    (hb : raw < 2^c.wi.toNat) : stockFlag c raw = outOfRange c raw := by
  unfold stockFlag
  cases h : detector c with
  | never => exact (never_fits c hp h raw hb).symm
  | raw => exact (raw_nonzero_iff c hp h raw).symm
  | direct =>
    have ha := (detector_exact c).2.2.1.mp h
    have hs := productive_slice_bound c hp (Or.inl h)
    simp only [sourceWidth,ha.2.2,↓reduceIte] at hs
    rw [field_signed _ _ _ (by omega) hs.2.1, hs.2.2, overflow_quotient,
      direct_quotient c hp ha.2.2 ha.2.1]
  | rounded =>
    have hr := ((detector_exact c).2.2.2.mp h).2.2
    have hs := productive_slice_bound c hp (Or.inr h)
    simp only [sourceWidth,hr,↓reduceIte] at hs
    have hw := hp.2.1
    dsimp
    rw [field_signed _ _ _ (by omega) hs.2.1, hs.2.2, rounded_unwrapped c hp hr raw hb,
        show (c.wo-1).toNat = c.wo.toNat-1 by omega, overflow_quotient]

theorem stockFlag_iff (c : Config) (hp : Productive c) (raw : Nat) (hb : raw < 2^c.wi.toNat) :
    stockFlag c raw = true ↔ quantized c raw < lower c ∨ upper c < quantized c raw := by
  rw [post_rounding_overflow c hp raw hb]
  simp [outOfRange]

def roundingCounterexample : Config :=
  { wi := 4, bi := 3, wo := 3, bo := 2, latency := 0,
    quantization := .nearestAway, overflow := .wrap }

theorem rounding_overflow_detected :
    quantized roundingCounterexample 7 = 4 ∧ stockFlag roundingCounterexample 7 = true ∧
    word roundingCounterexample 7 = 4 ∧
    word {roundingCounterexample with overflow := .saturate} 7 = 3 ∧
    errorDiagnostic {roundingCounterexample with overflow := .flagError} 7 = true := by decide

theorem rounding_false_positive_excluded :
    let c : Config := {wi := 4, bi := 1, wo := 2, bo := 0, latency := 0, quantization := .nearestEven}
    decode 4 11 = -5 ∧ quantized c 11 = -2 ∧ stockFlag c 11 = false ∧ word c 11 = 2 := by decide

/-- Error and Wrap have the same represented hardware arithmetic and sideband;
their separate simulation-diagnostic predicates are not identified. -/
theorem error_hardware_word (c : Config) (raw : ℕ) :
    word {c with overflow := .flagError} raw = word {c with overflow := .wrap} raw ∧
    stockFlag {c with overflow := .flagError} raw = stockFlag {c with overflow := .wrap} raw := by
  constructor <;> rfl

/-- Ties and signs distinguish the supported rounding modes, while truncation
of a negative half-integer rounds down rather than toward zero. -/
theorem signed_tie_witnesses :
    let c : Config := { wi := 4, bi := 1, wo := 4, bo := 0, latency := 0 }
    quantized { c with quantization := .nearestAway } 5 = 3 ∧
    quantized { c with quantization := .nearestEven } 5 = 2 ∧
    quantized { c with quantization := .nearestAway } 11 = -3 ∧
    quantized { c with quantization := .nearestEven } 11 = -2 ∧
    quantized { c with quantization := .truncate } 11 = -3 := by
  decide

end Casper.ConvertOfFamily
