import CasperLean.Mathlib

/-!
Bit-accurate arithmetic for the pinned static `power_dsp48e` drawing.
The two DSPs use a signed 25-by-18 multiplier and a 48-bit accumulator.
The public unsigned slice has width `2*w` and binary point `2*(w-1)`.
The specification below is an integer expression independent of the primitive
composition. The saved SLX still permits narrow-B wrapping above 18.
The constructor guard in PowerDsp48eModel excludes those configurations.
-/

namespace Casper.PowerDsp48e

def modulus (w : Nat) : Int := 2 ^ w

theorem modulus_pos (w : Nat) : 0 < modulus w := by
  unfold modulus
  positivity

theorem modulus_succ (w : Nat) : modulus (w + 1) = modulus w * 2 := by
  simp [modulus, pow_succ]

theorem modulus_mono {a b : Nat} (hab : a ≤ b) : modulus a ≤ modulus b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Nat.add_succ, modulus_succ]
      have := modulus_pos (a + d)
      omega

theorem modulus_dvd {a b : Nat} (hab : a ≤ b) : modulus a ∣ modulus b := by
  refine ⟨modulus (b-a), ?_⟩
  unfold modulus
  rw [← pow_add]
  congr 1
  omega

theorem modulus_twice {w : Nat} (hw : 0 < w) :
    modulus w = 2 * modulus (w-1) := by
  calc
    modulus w = modulus ((w-1)+1) := congrArg modulus (by omega)
    _ = 2 * modulus (w-1) := by rw [modulus_succ]; ring

theorem modulus_double (w : Nat) : modulus (2*w) = modulus w * modulus w := by
  unfold modulus
  rw [show 2*w = w+w by omega, pow_add]

/-- A total two's-complement decoder; zero-width words decode to zero.
For positive widths this is the centered representative of the word residue. -/
def signed (w : Nat) (x : Int) : Int :=
  if w = 0 then 0 else (x + modulus (w-1)) % modulus w - modulus (w-1)

def LaneRange (w : Nat) (x : Int) : Prop :=
  -modulus (w-1) ≤ x ∧ x < modulus (w-1)

theorem signed_range {w : Nat} (hw : 0 < w) (x : Int) : LaneRange w (signed w x) := by
  have hn := Int.emod_nonneg (x + modulus (w-1)) (ne_of_gt (modulus_pos w))
  have hl := Int.emod_lt_of_pos (x + modulus (w-1)) (modulus_pos w)
  have hm := modulus_twice hw
  simp only [signed, ite_eq_right (Nat.ne_of_gt hw), LaneRange]
  constructor <;> omega

theorem signed_of_range {w : Nat} {x : Int} (hw : 0 < w)
    (hx : LaneRange w x) : signed w x = x := by
  have hm := modulus_twice hw
  rcases hx with ⟨hlo, hhi⟩
  simp only [signed, ite_eq_right (Nat.ne_of_gt hw)]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem laneRange_mono {a b : Nat} {x : Int} (hab : a ≤ b)
    (hx : LaneRange a x) : LaneRange b x := by
  have hm := modulus_mono (Nat.sub_le_sub_right hab 1)
  rcases hx with ⟨hl, hu⟩
  constructor <;> omega

theorem signed_residue (w : Nat) (x : Int) :
    signed w x % modulus w = x % modulus w := by
  by_cases hw : w = 0
  · simp [signed, hw, modulus]
  · simp [signed, hw, Int.emod_sub_emod]

theorem signed_emod (w : Nat) (x : Int) :
    signed w (x % modulus w) = signed w x := by
  by_cases hw : w = 0
  · simp [signed, hw]
  · simp [signed, hw, Int.emod_add_emod]

theorem signed_add_mul (w : Nat) (x k : Int) :
    signed w (x + k * modulus w) = signed w x := by
  by_cases hw : w = 0
  · simp [signed, hw]
  · simp only [signed, ite_eq_right hw]
    rw [show x + k * modulus w + modulus (w-1) =
      (x + modulus (w-1)) + k * modulus w by ring]
    rw [Int.add_mul_emod_self_right]

theorem signed_zero (w : Nat) : signed w 0 = 0 := by
  by_cases hw : w = 0
  · simp [signed, hw]
  · apply signed_of_range (by omega)
    have := modulus_pos (w-1)
    constructor <;> omega

/-- The upper and lower slices are relative to the inherited input width.
`n=2*w` is conventional packing; overlap and an ignored middle region are
also represented. The raw natural can be noncanonical: slicing removes its
bits above the inherited word width. -/
def realLane (n w raw : Nat) : Int := signed w (raw / 2^(n-w) : Nat)
def imagLane (w raw : Nat) : Int := signed w raw

theorem realLane_range {w : Nat} (hw : 0 < w) (n raw : Nat) :
    LaneRange w (realLane n w raw) := signed_range hw _

theorem imagLane_range {w : Nat} (hw : 0 < w) (raw : Nat) :
    LaneRange w (imagLane w raw) := signed_range hw _

theorem conventional_packing (w r i : Nat) (hi : i < 2^w) :
    realLane (2*w) w (r*2^w+i) = signed w r ∧
    imagLane w (r*2^w+i) = signed w i := by
  have hp : 0 < (2:Nat)^w := by positivity
  have hdiv : (r*2^w+i) / 2^w = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi]
    simp
  constructor
  · simp only [realLane, show 2*w-w=w by omega, hdiv]
  · unfold imagLane
    have he : ((r*2^w+i : Nat) : Int) = (i:Int) + (r:Int)*modulus w := by
      simp [modulus]
      ring
    rw [he, signed_add_mul]

theorem allOnes_signed {n w : Nat} (hw : 0 < w) (hwn : w ≤ n) :
    signed w ((2^n-1 : Nat) : Int) = -1 := by
  have hp : 1 ≤ (2:Nat)^n := by
    have : 0 < (2:Nat)^n := by positivity
    omega
  have he : ((2^n-1 : Nat) : Int) = modulus n - 1 := by
    simp [Nat.cast_sub hp, modulus]
  obtain ⟨k, hk⟩ := modulus_dvd hwn
  rw [he, hk, show modulus w * k - 1 = -1 + k * modulus w by ring,
    signed_add_mul]
  exact signed_of_range hw (laneRange_mono (by omega : 1 ≤ w)
    (by norm_num [LaneRange, modulus]))

/-- Both the overlapping-slice and separated-slice cases have an actual input
word producing the two negative unit lanes. -/
theorem allOnes_lanes {n w : Nat} (hw : 0 < w) (hwn : w ≤ n) :
    realLane n w (2^n-1) = -1 ∧ imagLane w (2^n-1) = -1 := by
  have he : (2:Nat)^n = 2^(n-w) * 2^w := by
    rw [← pow_add]
    congr 1
    omega
  have hdiv : (2^n-1 : Nat) / 2^(n-w) = 2^w-1 := by
    rw [he]
    simpa using Nat.mul_sub_div 0 (2^(n-w)) (2^w) (by positivity)
  constructor
  · unfold realLane
    rw [hdiv]
    exact allOnes_signed hw le_rfl
  · exact allOnes_signed hw hwn

/-- Convert to the 30-bit A port, then interpret the DSP's low 25 multiplier bits. -/
def convertA (x : Int) : Int := signed 25 (signed 30 x)
def convertB (x : Int) : Int := signed 18 x
def dspProduct (a b : Int) : Int := (a*b) % modulus 48
def dspAdd (product pcin : Int) : Int := (product+pcin) % modulus 48
def outputBits (w : Nat) (p : Int) : Int := p % modulus (2*w)

def implementationValue (w : Nat) (real imag : Int) : Int :=
  outputBits w (dspAdd (dspProduct (convertA real) (convertB real))
    (dspProduct (convertA imag) (convertB imag)))

/-- Independent public arithmetic expression, including narrow-B wrapping. -/
def specificationValue (w : Nat) (real imag : Int) : Int :=
  (real * signed 18 real + imag * signed 18 imag) % modulus (2*w)

theorem convertA_of_range {w : Nat} {x : Int} (hw : w ≤ 24)
    (hx : LaneRange w x) : convertA x = x := by
  have h30 : LaneRange 30 x := laneRange_mono (by omega) hx
  have h25 : LaneRange 25 x := laneRange_mono (by omega) hx
  unfold convertA
  rw [signed_of_range (by decide) h30, signed_of_range (by decide) h25]

theorem convertB_of_range {w : Nat} {x : Int} (hw : w ≤ 18)
    (hx : LaneRange w x) : convertB x = x :=
  signed_of_range (by decide) (laneRange_mono hw hx)

theorem composed_value {w : Nat} (hw : 0 < w) (hw24 : w ≤ 24)
    (real imag : Int) (hr : LaneRange w real) (hi : LaneRange w imag) :
    implementationValue w real imag = specificationValue w real imag := by
  unfold implementationValue
  rw [convertA_of_range hw24 hr, convertA_of_range hw24 hi]
  simp only [outputBits, dspAdd, dspProduct, convertB, specificationValue]
  rw [← Int.add_emod]
  exact Int.emod_emod_of_dvd _ (modulus_dvd (by omega))

theorem lanes_composed_value {w : Nat} (hw : 0 < w) (hw24 : w ≤ 24)
    (n raw : Nat) :
    implementationValue w (realLane n w raw) (imagLane w raw) =
    specificationValue w (realLane n w raw) (imagLane w raw) :=
  composed_value hw hw24 _ _ (realLane_range hw n raw) (imagLane_range hw raw)

theorem output_bounds (w : Nat) (p : Int) :
    0 ≤ outputBits w p ∧ outputBits w p < modulus (2*w) := by
  exact ⟨Int.emod_nonneg _ (ne_of_gt (modulus_pos _)),
    Int.emod_lt_of_pos _ (modulus_pos _)⟩

theorem specification_bounds (w : Nat) (r i : Int) :
    0 ≤ specificationValue w r i ∧ specificationValue w r i < modulus (2*w) := by
  exact output_bounds _ _

theorem square_headroom {w : Nat} (hw : 0 < w) (r i : Int)
    (hr : LaneRange w r) (hi : LaneRange w i) :
    0 ≤ r*r+i*i ∧ r*r+i*i ≤ 2*modulus (w-1)*modulus (w-1) ∧
    r*r+i*i < modulus (2*w) := by
  rcases hr with ⟨hrl, hru⟩
  rcases hi with ⟨hil, hiu⟩
  have hp := modulus_pos (w-1)
  have hr2 : r*r ≤ modulus (w-1)*modulus (w-1) := by
    have h := mul_nonneg (show 0 ≤ modulus (w-1)-r by omega)
      (show 0 ≤ modulus (w-1)+r by omega)
    nlinarith
  have hi2 : i*i ≤ modulus (w-1)*modulus (w-1) := by
    have h := mul_nonneg (show 0 ≤ modulus (w-1)-i by omega)
      (show 0 ≤ modulus (w-1)+i by omega)
    nlinarith
  have hm := modulus_double w
  have ht := modulus_twice hw
  rw [ht] at hm
  have hs : 0 < modulus (w-1)*modulus (w-1) := mul_pos hp hp
  constructor
  · nlinarith [sq_nonneg r, sq_nonneg i]
  constructor
  · nlinarith
  · nlinarith

theorem specification_square {w : Nat} (hw : 0 < w) (hw18 : w ≤ 18)
    (r i : Int) (hr : LaneRange w r) (hi : LaneRange w i) :
    specificationValue w r i = r*r+i*i := by
  have hr18 := signed_of_range (show 0 < 18 by decide) (laneRange_mono hw18 hr)
  have hi18 := signed_of_range (show 0 < 18 by decide) (laneRange_mono hw18 hi)
  have hh := square_headroom hw r i hr hi
  unfold specificationValue
  rw [hr18, hi18, Int.emod_eq_of_lt hh.1 hh.2.2]

theorem implementation_square {w : Nat} (hw : 0 < w) (hw18 : w ≤ 18)
    (r i : Int) (hr : LaneRange w r) (hi : LaneRange w i) :
    implementationValue w r i = r*r+i*i := by
  rw [composed_value hw (by omega) r i hr hi, specification_square hw hw18 r i hr hi]

def decodedValue (w : Nat) (word : Int) : Rat :=
  (word : Rat) / (modulus (2*(w-1)) : Rat)

theorem decoded_square {w : Nat} (hw : 0 < w) (hw18 : w ≤ 18)
    (r i : Int) (hr : LaneRange w r) (hi : LaneRange w i) :
    decodedValue w (specificationValue w r i) =
      ((r : Rat) / (modulus (w-1) : Rat))^2 +
      ((i : Rat) / (modulus (w-1) : Rat))^2 := by
  rw [specification_square hw hw18 r i hr hi]
  unfold decodedValue
  rw [modulus_double]
  have hp : (modulus (w-1) : Rat) ≠ 0 := by
    exact_mod_cast (ne_of_gt (modulus_pos (w-1)))
  push_cast
  field_simp [hp]

theorem decoded_square_headroom {w : Nat} (hw : 0 < w) (hw18 : w ≤ 18)
    (r i : Int) (hr : LaneRange w r) (hi : LaneRange w i) :
    0 ≤ decodedValue w (specificationValue w r i) ∧
    decodedValue w (specificationValue w r i) ≤ 2 := by
  have hh := square_headroom hw r i hr hi
  rw [specification_square hw hw18 r i hr hi]
  unfold decodedValue
  rw [modulus_double]
  have hp : (0 : Rat) < (modulus (w-1) : Rat) := by exact_mod_cast modulus_pos (w-1)
  have hz : (0 : Rat) ≤ ((r*r+i*i : Int) : Rat) := by exact_mod_cast hh.1
  have hu : ((r*r+i*i : Int) : Rat) ≤ 2*(modulus (w-1) : Rat)*(modulus (w-1) : Rat) := by
    exact_mod_cast hh.2.1
  have hd : (0 : Rat) < (modulus (w-1) : Rat) * (modulus (w-1) : Rat) := mul_pos hp hp
  push_cast at hz hu ⊢
  constructor
  · exact div_nonneg hz hd.le
  · apply (div_le_iff₀ hd).2
    nlinarith

/-- Every positive supported width has a nonzero useful arithmetic witness. -/
theorem productive_value {w : Nat} (hw : 0 < w) (hw24 : w ≤ 24) :
    LaneRange w (-1) ∧
    implementationValue w (-1) (-1) = 2 := by
  have hr : LaneRange w (-1) := laneRange_mono (by omega : 1 ≤ w) (by norm_num [LaneRange, modulus])
  refine ⟨hr, ?_⟩
  rw [composed_value hw hw24 _ _ hr hr]
  have hm : (2 : Int) < modulus (2*w) := by
    have h := modulus_mono (show 2 ≤ 2*w by omega)
    norm_num [modulus] at h ⊢
    omega
  unfold specificationValue
  norm_num [signed, modulus]
  exact Int.emod_eq_of_lt (by norm_num) (by simpa [modulus] using hm)

theorem allOnes_productive {n w : Nat} (hw : 0 < w) (hw24 : w ≤ 24)
    (hwn : w ≤ n) :
    implementationValue w (realLane n w (2^n-1)) (imagLane w (2^n-1)) = 2 := by
  rw [(allOnes_lanes hw hwn).1, (allOnes_lanes hw hwn).2]
  exact (productive_value hw hw24).2

theorem maximum_power_attained {w : Nat} (hw : 0 < w) (hw18 : w ≤ 18) :
    implementationValue w (-modulus (w-1)) (-modulus (w-1)) =
      2*modulus (w-1)*modulus (w-1) := by
  have hp := modulus_pos (w-1)
  have hr : LaneRange w (-modulus (w-1)) := by constructor <;> omega
  rw [implementation_square hw hw18 _ _ hr hr]
  ring

/-- Primitive bit selections, including sizes that make no numerical
difference within the constructor domain. -/
theorem primitive_layout (n w raw : Nat) (a b : Int) :
    realLane n w raw = signed w (raw / 2^(n-w) : Nat) ∧
    imagLane w raw = signed w raw ∧
    convertA a = signed 25 (signed 30 a) ∧ convertB b = signed 18 b ∧
    dspProduct a b = (a*b) % (2^48) ∧ dspAdd a b = (a+b) % (2^48) ∧
    outputBits w a = a % (2^(2*w)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Casper.PowerDsp48e
