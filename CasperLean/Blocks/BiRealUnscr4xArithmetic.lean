import CasperLean.Blocks.BiRealUnscr4xConfig
import CasperLean.Blocks.HilbertFamilyRun

/-! Concrete packed Hilbert arithmetic. Numerical floating values use the
accepted minimum-quantum model; IEEE payload/sign-of-zero and vendor operator
correspondence remain explicit boundaries. No arithmetic oracle is supplied. -/
namespace Casper.BiRealUnscr4x

open Casper.Blocks.HilbertFamily

def field (width index bits : Nat) : Nat := (bits / 2 ^ (width * index)) % 2 ^ width

def signedComponent (width bits : Nat) : Int :=
  decodeSigned (halfRange (width - 1))
    ((bits : Int) % (2 * halfRange (width - 1)))

theorem signedComponent_range (width bits : Nat) :
    SignedRange (halfRange (width - 1)) (signedComponent width bits) := by
  have hp := halfRange_positive (width - 1)
  have h0 := Int.emod_nonneg (bits : Int) (show 2 * halfRange (width - 1) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (bits : Int) (show 0 < 2 * halfRange (width - 1) by omega)
  unfold signedComponent decodeSigned SignedRange
  split <;> omega

def fixedBus (n width bits : Nat) : Fin n → Complex Int :=
  fun i => ⟨signedComponent width (field width (2 * (n - 1 - i.val) + 1) bits),
    signedComponent width (field width (2 * (n - 1 - i.val)) bits)⟩

def fixedFrame (n width a b : Nat) : Frame Int n :=
  ⟨fixedBus n width a, fixedBus n width b⟩

theorem fixedFrame_legal (n width a b : Nat) :
    FrameLegal (halfRange (width - 1)) (fixedFrame n width a b) := by
  intro i
  exact ⟨signedComponent_range _ _, signedComponent_range _ _,
    signedComponent_range _ _, signedComponent_range _ _⟩

def encodeSignedWord (width : Nat) (v : Int) : Nat := (v % (2 : Int) ^ width).toNat

def packBus (n width : Nat) (encode : α → Nat) (x : Fin n → Complex α) : Nat :=
  ((List.finRange n).map fun i =>
    (encode (x i).re % 2 ^ width) * 2 ^ width + encode (x i).im % 2 ^ width).foldl
    (fun acc word => acc * 2 ^ (2 * width) + word) 0

def packOutputs (n width : Nat) (encode : α → Nat) (y : Outputs α n) : Nat × Nat :=
  ⟨packBus n width encode y.even, packBus n width encode y.odd⟩

def fixedPair (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) : Nat × Nat :=
  packOutputs c.lanes c.width (encodeSignedWord c.width)
    (executeFixed (halfRange (c.width - 1)) (fixedFrame c.lanes c.width a b))

def fixedPairSpec (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) : Nat × Nat :=
  packOutputs c.lanes c.width (encodeSignedWord c.width)
    (fixedFormula (halfRange (c.width - 1)) (fixedFrame c.lanes c.width a b))

theorem hilbert_fixed_contract (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) :
    fixedPair c a b = fixedPairSpec c a b ∧
    FixedContract (halfRange (c.width - 1)) (fixedFrame c.lanes c.width a b)
      (executeFixed (halfRange (c.width - 1)) (fixedFrame c.lanes c.width a b)) := by
  constructor
  · unfold fixedPair fixedPairSpec
    rw [fixed_sample_contract _ _ (fixedFrame_legal _ _ _ _)]
  · exact fixed_numerical_contract _ (halfRange_positive _) _ (fixedFrame_legal _ _ _ _)

def floatSign (f : Casper.Blocks.HilbertFamily.Float.Format) (bits : Nat) : Bool :=
  (bits / 2 ^ (f.bitWidth - 1)) % 2 == 1
def floatExponent (f : Casper.Blocks.HilbertFamily.Float.Format) (bits : Nat) : Nat :=
  (bits / 2 ^ (f.precision - 1)) % 2 ^ f.expWidth
def floatFraction (f : Casper.Blocks.HilbertFamily.Float.Format) (bits : Nat) : Nat := bits % 2 ^ (f.precision - 1)
def floatMagnitude (f : Casper.Blocks.HilbertFamily.Float.Format) (bits : Nat) : Nat :=
  if floatExponent f bits = 0 then floatFraction f bits
  else (2 ^ (f.precision - 1) + floatFraction f bits) * 2 ^ (floatExponent f bits - 1)

/-- A concrete resolved-format adapter, with NaNs canonicalized numerically. -/
def decodeFloatWord (f : Casper.Blocks.HilbertFamily.Float.Format) (bits : Nat) : Casper.Blocks.HilbertFamily.Float.Value :=
  if floatExponent f bits = 2 ^ f.expWidth - 1 then
    if floatFraction f bits = 0 then (if floatSign f bits then .negInf else .posInf)
    else .nan
  else .finite (if floatSign f bits then -(floatMagnitude f bits : Int)
    else (floatMagnitude f bits : Int))

def infinityCode (f : Casper.Blocks.HilbertFamily.Float.Format) : Nat :=
  (2 ^ f.expWidth - 1) * 2 ^ (f.precision - 1)
def finiteMagnitudeCode (f : Casper.Blocks.HilbertFamily.Float.Format) (m : Nat) : Nat :=
  if m < 2 ^ (f.precision - 1) then m
  else let shift := m.log2 + 1 - f.precision
       (shift + 1) * 2 ^ (f.precision - 1) +
         (m / 2 ^ shift - 2 ^ (f.precision - 1))
def encodeFloatWord (f : Casper.Blocks.HilbertFamily.Float.Format) : Casper.Blocks.HilbertFamily.Float.Value → Nat
  | .nan => infinityCode f + 1
  | .posInf => infinityCode f
  | .negInf => 2 ^ (f.bitWidth - 1) + infinityCode f
  | .finite v => (if v < 0 then 2 ^ (f.bitWidth - 1) else 0) +
      finiteMagnitudeCode f v.natAbs

def floatingBus (n width : Nat) (f : Casper.Blocks.HilbertFamily.Float.Format) (bits : Nat) : Fin n → Complex Casper.Blocks.HilbertFamily.Float.Value :=
  fun i => ⟨decodeFloatWord f (field width (2 * (n - 1 - i.val) + 1) bits),
    decodeFloatWord f (field width (2 * (n - 1 - i.val)) bits)⟩
def floatingFrame (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) : Frame Casper.Blocks.HilbertFamily.Float.Value c.lanes :=
  ⟨floatingBus c.lanes c.width (floatFormat c) a,
    floatingBus c.lanes c.width (floatFormat c) b⟩

/-- Public lane equations, independent of the regroup/Concat/reassemble path.
The fixed Hilbert Float.add/sub operations perform one correctly rounded
half-sum/half-difference, including subnormal, infinity and NaN cases. -/
def floatingFormula (f : Casper.Blocks.HilbertFamily.Float.Format) (x : Frame Casper.Blocks.HilbertFamily.Float.Value n) : Outputs Casper.Blocks.HilbertFamily.Float.Value n :=
  ⟨fun i => ⟨Casper.Blocks.HilbertFamily.Float.add f (x.a i).re (x.b i).re, Casper.Blocks.HilbertFamily.Float.sub f (x.a i).im (x.b i).im⟩,
   fun i => ⟨Casper.Blocks.HilbertFamily.Float.add f (x.a i).im (x.b i).im, Casper.Blocks.HilbertFamily.Float.sub f (x.b i).re (x.a i).re⟩⟩

def floatingPair (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) : Nat × Nat :=
  packOutputs c.lanes c.width (encodeFloatWord (floatFormat c))
    (executeFloat (floatFormat c) (floatingFrame c a b))
def floatingPairSpec (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) : Nat × Nat :=
  packOutputs c.lanes c.width (encodeFloatWord (floatFormat c))
    (floatingFormula (floatFormat c) (floatingFrame c a b))

theorem floatingFormula_correct (f : Casper.Blocks.HilbertFamily.Float.Format) (x : Frame Casper.Blocks.HilbertFamily.Float.Value n) :
    executeFloat f x = floatingFormula f x := by rfl

theorem hilbert_float_contract (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) :
    floatingPair c a b = floatingPairSpec c a b ∧
    FloatingContract (floatFormat c) (floatingFrame c a b)
      (executeFloat (floatFormat c) (floatingFrame c a b)) := by
  exact ⟨rfl, float_sample_contract _ _⟩

def hilbertPair (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) : Nat × Nat :=
  match c.mode with
  | .fixed => fixedPair c a b
  | .single | .custom => floatingPair c a b
def hilbertPairSpec (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) : Nat × Nat :=
  match c.mode with
  | .fixed => fixedPairSpec c a b
  | .single | .custom => floatingPairSpec c a b

theorem hilbert_pair_contract (c : Casper.Blocks.HilbertFamily.Config) (a b : Nat) :
    hilbertPair c a b = hilbertPairSpec c a b := by
  cases hm : c.mode with
  | fixed => simpa [hilbertPair, hilbertPairSpec, hm] using (hilbert_fixed_contract c a b).1
  | single => simpa [hilbertPair, hilbertPairSpec, hm] using (hilbert_float_contract c a b).1
  | custom => simpa [hilbertPair, hilbertPairSpec, hm] using (hilbert_float_contract c a b).1

theorem fixed_tie_witness :
    roundHalf 1 = 0 ∧ roundHalf 3 = 2 ∧ roundHalf (-1) = 0 ∧ roundHalf (-3) = -2 := by decide

/-- CASPER-054 regression: the generated floating arithmetic preserves one
when averaging one with one. -/
theorem floating_half_sum_witness :
    Casper.Blocks.HilbertFamily.Float.add Casper.Blocks.HilbertFamily.Float.Format.single
      (Casper.Blocks.HilbertFamily.Float.one Casper.Blocks.HilbertFamily.Float.Format.single)
      (Casper.Blocks.HilbertFamily.Float.one Casper.Blocks.HilbertFamily.Float.Format.single) =
      Casper.Blocks.HilbertFamily.Float.one Casper.Blocks.HilbertFamily.Float.Format.single :=
  Casper.Blocks.HilbertFamily.Float.single_one_add_one

/-- All finite lanes of the executed floating Hilbert circuit satisfy the
single-rounding half-sum relation, before packing the four components. -/
theorem floating_finite_halving (f : Casper.Blocks.HilbertFamily.Float.Format)
    (x : Frame Casper.Blocks.HilbertFamily.Float.Value n) (i : Fin n) (a b : Int)
    (ha : (x.a i).re = .finite a) (hb : (x.b i).re = .finite b) :
    Casper.Blocks.HilbertFamily.Float.NumericSpec f (a+b) ((executeFloat f x).even i).re := by
  have h := (float_sample_contract f x i).1
  simpa [Casper.Blocks.HilbertFamily.Float.AddSpec, ha, hb] using h

/-- A legal maximal positive half-difference is saturated to the largest
positive code by the executed fixed Hilbert child, never wrapped negative. -/
theorem fixed_full_scale_half_difference (width n : Nat) (i : Fin n) :
    ((executeFixed (halfRange (width-1))
      (⟨fun _ => ⟨-(halfRange (width-1)), 0⟩,
        fun _ => ⟨halfRange (width-1)-1, 0⟩⟩ : Frame Int n)).odd i).im =
      halfRange (width-1)-1 := by
  let h := halfRange (width-1)
  have hh : 0 < h := halfRange_positive _
  have legal : FrameLegal h
      (⟨fun _ => ⟨-h, 0⟩, fun _ => ⟨h-1, 0⟩⟩ : Frame Int n) := by
    intro j
    dsimp [SignedRange]
    omega
  change ((executeFixed h
    (⟨fun _ => ⟨-h,0⟩, fun _ => ⟨h-1,0⟩⟩ : Frame Int n)).odd i).im = h-1
  rw [fixed_sample_contract h _ legal]
  change convertFixed h (h-1-(-h)) = h-1
  have e : h-1-(-h) = 2*h-1 := by omega
  rw [e]
  exact positive_difference_saturates h hh

end Casper.BiRealUnscr4x
