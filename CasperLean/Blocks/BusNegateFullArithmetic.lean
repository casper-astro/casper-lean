import CasperLean.Blocks.BusNegateFullTypes
import CasperLean.Core.FixedProofs

/-!
Executable word arithmetic and an independent signed-integer/sign-field contract.
The floating case is an encoded sign-field model: it preserves every lower bit,
including a NaN payload. Its equivalence to a vendor floating-point primitive is
an external correspondence boundary, not a correctness hypothesis.
-/
namespace Casper.BusNegateFull

open Casper.Fixed

/-- Signed interpretation after selecting precisely the declared input field. -/
def signedInput (w bits : Nat) : Int := ofBits true w (bits % 2 ^ w)

/-- Independent mathematical result, in integer units of the unchanged binary point.
Only negating the minimum signed integer can overflow. -/
def signedSpec (o : Overflow) (w : Nat) (x : Int) : Except ArithmeticError Int :=
  let h : Int := 2 ^ (w - 1)
  match o with
  | .wrap => .ok (if x = -h then -h else -x)
  | .saturate => .ok (if x = -h then h - 1 else -x)
  | .flagError => if x = -h then .error .overflow else .ok (-x)

/-- The represented floating primitive adds the sign-bit weight modulo word size.
For a canonical word this toggles exactly the highest bit. -/
def floatExec (w bits : Nat) : Nat := (bits + 2 ^ (w - 1)) % 2 ^ w

/-- Independent encoded floating contract: negate the sign and retain the payload. -/
def floatSpec (w bits : Nat) : Nat :=
  let x := bits % 2 ^ w
  let h := 2 ^ (w - 1)
  if x < h then x + h else x - h

/-- Executable scalar primitive. Flag-as-error is an arithmetic failure, never a
fabricated output-valid or overflow pin. The binary point does not change. -/
def laneExec (mode : Mode) (l : Lane) (bits : Nat) : Except ArithmeticError Nat :=
  match mode with
  | .floating => .ok (floatExec l.width bits)
  | .fixed =>
    let x := signedInput l.width bits
    match l.overflow with
    | .wrap => .ok (toBits l.width (fit .wrap true l.width (-x)))
    | .saturate => .ok (toBits l.width (fit .saturate true l.width (-x)))
    | .flagError =>
      if hi true l.width < -x then .error .overflow
      else .ok (toBits l.width (-x))

/-- Public word contract, specified by exact integer negation or sign/payload fields. -/
def laneSpec (mode : Mode) (l : Lane) (bits : Nat) : Except ArithmeticError Nat :=
  match mode with
  | .floating => .ok (floatSpec l.width bits)
  | .fixed => (signedSpec l.overflow l.width (signedInput l.width bits)).map
      (toBits l.width)

theorem signedInput_bounds (w bits : Nat) (hw : 0 < w) :
    -(2 : Int) ^ (w - 1) ≤ signedInput w bits ∧
      signedInput w bits < (2 : Int) ^ (w - 1) :=
  ofBits_signed_bounds w _ hw (Nat.mod_lt _ (by positivity))

private theorem wrap_in_range (w : Nat) (z : Int) (hw : 0 < w)
    (hlo : -(2 : Int) ^ (w - 1) ≤ z) (hhi : z < (2 : Int) ^ (w - 1)) :
    fit .wrap true w z = z := by
  have hp := pow_width w hw
  have hh : (0 : Int) < 2 ^ (w - 1) := by positivity
  by_cases hz : 0 ≤ z
  · have hzfull : z < (2 : Int) ^ w := by omega
    simp only [fit, Int.emod_eq_of_lt hz hzfull, true_and]
    split_ifs <;> omega
  · have hn : 0 ≤ z + (2 : Int) ^ w := by omega
    have hl : z + (2 : Int) ^ w < (2 : Int) ^ w := by omega
    have hmod : z % (2 : Int) ^ w = z + (2 : Int) ^ w := by
      calc
        z % (2 : Int) ^ w = (z + (2 : Int) ^ w) % (2 : Int) ^ w := by simp
        _ = z + (2 : Int) ^ w := Int.emod_eq_of_lt hn hl
    simp only [fit, hmod, true_and]
    split_ifs <;> omega

private theorem wrap_neg (w : Nat) (x : Int) (hw : 0 < w)
    (hlo : -(2 : Int) ^ (w - 1) ≤ x) (hhi : x < (2 : Int) ^ (w - 1)) :
    fit .wrap true w (-x) =
      if x = -(2 : Int) ^ (w - 1) then -(2 : Int) ^ (w - 1) else -x := by
  by_cases hx : x = -(2 : Int) ^ (w - 1)
  · have hp := pow_width w hw
    have hh : (0 : Int) < 2 ^ (w - 1) := by positivity
    have hmod : (2 : Int) ^ (w - 1) % 2 ^ w = 2 ^ (w - 1) :=
      Int.emod_eq_of_lt (by positivity) (by omega)
    simp [hx, fit, hmod]; omega
  · rw [ite_eq_right hx]
    exact wrap_in_range w (-x) hw (by omega) (by omega)

private theorem saturate_neg (w : Nat) (x : Int)
    (hlo : -(2 : Int) ^ (w - 1) ≤ x) (hhi : x < (2 : Int) ^ (w - 1)) :
    fit .saturate true w (-x) =
      if x = -(2 : Int) ^ (w - 1) then (2 : Int) ^ (w - 1) - 1 else -x := by
  have hh : (0 : Int) < 2 ^ (w - 1) := by positivity
  simp only [fit, lo, hi, ↓reduceIte]
  split_ifs <;> omega

theorem float_correct (w bits : Nat) (hw : 0 < w) :
    floatExec w bits = floatSpec w bits := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
    exact_mod_cast pow_width w hw
  have hh : 0 < (2 : Nat) ^ (w - 1) := by positivity
  have hx : bits % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
  have he : (bits + 2 ^ (w - 1)) % 2 ^ w =
      (bits % 2 ^ w + 2 ^ (w - 1)) % 2 ^ w := by simp [Nat.add_mod]
  unfold floatExec floatSpec
  rw [he]
  dsimp only
  split_ifs with hs
  · rw [Nat.mod_eq_of_lt (by omega)]
  · have heq : bits % 2 ^ w + 2 ^ (w - 1) =
        (bits % 2 ^ w - 2 ^ (w - 1)) + 2 ^ w := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Every positive-width primitive implements the independent public word contract. -/
theorem lane_correct (mode : Mode) (l : Lane) (bits : Nat) (hw : 0 < l.width) :
    laneExec mode l bits = laneSpec mode l bits := by
  cases mode with
  | floating => simp [laneExec, laneSpec, float_correct l.width bits hw]
  | fixed =>
    obtain ⟨hlo, hhi⟩ := signedInput_bounds l.width bits hw
    cases ho : l.overflow with
    | wrap =>
      simp [laneExec, laneSpec, ho, signedSpec, wrap_neg l.width _ hw hlo hhi,
        Except.map]
    | saturate =>
      simp [laneExec, laneSpec, ho, signedSpec, saturate_neg l.width _ hlo hhi,
        Except.map]
    | flagError =>
      have he : hi true l.width < -signedInput l.width bits ↔
          signedInput l.width bits = -(2 : Int) ^ (l.width - 1) := by
        simp only [hi, ↓reduceIte]
        omega
      by_cases hm : signedInput l.width bits = -(2 : Int) ^ (l.width - 1)
      · have hc : hi true l.width < -signedInput l.width bits := he.mpr hm
        rw [hm] at hc
        simp only [laneExec, laneSpec, ho, signedSpec, hc, hm, Except.map, ↓reduceIte]
      · have hc : ¬ hi true l.width < -signedInput l.width bits := fun h => hm (he.mp h)
        simp only [laneExec, laneSpec, ho, signedSpec, hc, hm, Except.map, ↓reduceIte]

theorem lane_width (mode : Mode) (l : Lane) (bits out : Nat)
    (h : laneExec mode l bits = .ok out) : out < 2 ^ l.width := by
  cases mode with
  | floating =>
    simp only [laneExec, Except.ok.injEq] at h
    rw [← h]
    exact Nat.mod_lt _ (by positivity)
  | fixed =>
    cases ho : l.overflow <;> simp only [laneExec, ho] at h
    · cases h
      exact toBits_lt _ _
    · cases h
      exact toBits_lt _ _
    · split_ifs at h
      all_goals cases h; exact toBits_lt _ _

private theorem signedSpec_bounds (o : Overflow) (w : Nat) (x y : Int)
    (hlo : -(2 : Int) ^ (w - 1) ≤ x) (hhi : x < (2 : Int) ^ (w - 1))
    (h : signedSpec o w x = .ok y) :
    -(2 : Int) ^ (w - 1) ≤ y ∧ y < (2 : Int) ^ (w - 1) := by
  have hh : (0 : Int) < 2 ^ (w - 1) := by positivity
  cases o <;> simp only [signedSpec] at h
  all_goals (split_ifs at h <;> (try cases h) <;> omega)

/-- Decoding the executable fixed-point result yields the exact signed contract.
The proof includes error cases and the two's-complement encoding bridge. -/
theorem fixed_decoded (l : Lane) (bits : Nat) (hw : 0 < l.width) :
    (laneExec .fixed l bits).map (signedInput l.width) =
      signedSpec l.overflow l.width (signedInput l.width bits) := by
  rw [lane_correct .fixed l bits hw]
  obtain ⟨hlo, hhi⟩ := signedInput_bounds l.width bits hw
  cases hs : signedSpec l.overflow l.width (signedInput l.width bits) with
  | error e => simp [laneSpec, hs, Except.map]
  | ok y =>
    obtain ⟨hyl, hyh⟩ := signedSpec_bounds _ _ _ _ hlo hhi hs
    simp only [laneSpec, hs, Except.map]
    congr 1
    unfold signedInput
    rw [Nat.mod_eq_of_lt (toBits_lt _ _)]
    exact ofBits_toBits_signed _ _ hw hyl hyh

/-- Away from the unique signed minimum, every overflow mode gives exact negation. -/
theorem fixed_exact (l : Lane) (bits : Nat) (hw : 0 < l.width)
    (hmin : signedInput l.width bits ≠ -(2 : Int) ^ (l.width - 1)) :
    (laneExec .fixed l bits).map (signedInput l.width) =
      .ok (-signedInput l.width bits) := by
  rw [fixed_decoded l bits hw]
  cases l.overflow <;> simp [signedSpec, hmin]

/-- Error from ideal negation in integer units of the configured binary point.
Multiplication by `2^(-bp)` gives the corresponding fixed-point numerical error. -/
def residualSpec (o : Overflow) (w : Nat) (x : Int) : Except ArithmeticError Int :=
  if x = -(2 : Int) ^ (w - 1) then
    match o with
    | .wrap => .ok (-(2 : Int) ^ w)
    | .saturate => .ok (-1)
    | .flagError => .error .overflow
  else .ok 0

/-- Exact quantified numerical error: zero except signed-minimum overflow;
saturation loses one LSB and wrap loses one complete word modulus. -/
theorem fixed_residual (l : Lane) (bits : Nat) (hw : 0 < l.width) :
    (laneExec .fixed l bits).map (fun y =>
      signedInput l.width y + signedInput l.width bits) =
      residualSpec l.overflow l.width (signedInput l.width bits) := by
  calc
    (laneExec .fixed l bits).map (fun y =>
        signedInput l.width y + signedInput l.width bits) =
      ((laneExec .fixed l bits).map (signedInput l.width)).map
        (fun y => y + signedInput l.width bits) := by
          cases laneExec .fixed l bits <;> rfl
    _ = residualSpec l.overflow l.width (signedInput l.width bits) := by
      rw [fixed_decoded l bits hw]
      have hp := pow_width l.width hw
      cases l.overflow <;>
        by_cases hm : signedInput l.width bits = -(2 : Int) ^ (l.width - 1) <;>
        simp [signedSpec, residualSpec, hm, Except.map] <;> omega

/-- The only arithmetic failure is the selected Flag-as-error signed-minimum case. -/
theorem fixed_error_iff (l : Lane) (bits : Nat) (hw : 0 < l.width) :
    laneExec .fixed l bits = .error .overflow ↔
      l.overflow = .flagError ∧
        signedInput l.width bits = -(2 : Int) ^ (l.width - 1) := by
  rw [lane_correct .fixed l bits hw]
  cases ho : l.overflow <;>
    by_cases hm : signedInput l.width bits = -(2 : Int) ^ (l.width - 1) <;>
    simp [laneSpec, signedSpec, ho, hm, Except.map]

/-- Every active width and overflow mode admits useful fixed-point operation. -/
theorem fixed_zero (l : Lane) (hw : 0 < l.width) :
    laneExec .fixed l 0 = .ok 0 := by
  have hn : ¬ (2 : Nat) ^ (l.width - 1) ≤ 0 := Nat.not_le.mpr (by positivity)
  have hi : (0 : Int) ≠ -(2 : Int) ^ (l.width - 1) := by
    have : (0 : Int) < 2 ^ (l.width - 1) := by positivity
    omega
  rw [lane_correct .fixed l 0 hw]
  cases ho : l.overflow <;>
    simp [laneSpec, signedSpec, signedInput, ofBits, ho, hn, hi, Except.map, toBits]

/-- Floating zero has a productive negative-zero encoding at every positive width. -/
theorem floating_zero (l : Lane) (hw : 0 < l.width) :
    laneExec .floating l 0 = .ok (2 ^ (l.width - 1)) := by
  rw [lane_correct .floating l 0 hw]
  simp [laneSpec, floatSpec, show 0 < (2 : Nat) ^ (l.width - 1) by positivity]

/-- Neither branch changes the configured binary point; negation at a fixed
binary point requires no coefficient multiplication or quantization step. -/
theorem lane_binary_point_irrelevant (mode : Mode) (l : Lane) (bits : Nat) (bp : Int) :
    laneExec mode {l with bp := bp} bits = laneExec mode l bits := by
  obtain ⟨w, b, o⟩ := l
  cases mode <;> cases o <;> rfl

/-- In floating mode the overflow selection is passed to the source primitive,
but sign negation itself has no magnitude overflow. -/
theorem float_overflow_irrelevant (l : Lane) (bits : Nat) (o : Overflow) :
    laneExec .floating {l with overflow := o} bits = laneExec .floating l bits := rfl

theorem float_payload_preserved (w bits : Nat) (hw : 0 < w) :
    floatExec w bits % 2 ^ (w - 1) = bits % 2 ^ (w - 1) := by
  have hd : 2 ^ (w - 1) ∣ (2 : Nat) ^ w := by
    exact pow_dvd_pow 2 (by omega)
  rw [floatExec, Nat.mod_mod_of_dvd _ hd, Nat.add_mod_right]

theorem float_involution (w bits : Nat) (hw : 0 < w) :
    floatExec w (floatExec w bits) = bits % 2 ^ w := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
    exact_mod_cast pow_width w hw
  unfold floatExec
  calc
    ((bits + 2 ^ (w - 1)) % 2 ^ w + 2 ^ (w - 1)) % 2 ^ w =
        (bits + 2 ^ (w - 1) + 2 ^ (w - 1)) % 2 ^ w := by simp [Nat.add_mod]
    _ = (bits + 2 ^ w) % 2 ^ w := by congr 1; omega
    _ = bits % 2 ^ w := Nat.add_mod_right _ _

theorem float_sign_changes (w bits : Nat) (hw : 0 < w) :
    (floatExec w bits < 2 ^ (w - 1)) ↔ 2 ^ (w - 1) ≤ bits % 2 ^ w := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
    exact_mod_cast pow_width w hw
  have hh : 0 < (2 : Nat) ^ (w - 1) := by positivity
  have hx : bits % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
  rw [float_correct w bits hw]
  unfold floatSpec
  dsimp only
  split_ifs <;> omega

theorem fixed_minimum_wrap :
    laneExec .fixed ⟨4, 3, .wrap⟩ 8 = .ok 8 := by decide

theorem fixed_minimum_saturate :
    laneExec .fixed ⟨4, 3, .saturate⟩ 8 = .ok 7 := by decide

theorem fixed_minimum_error :
    laneExec .fixed ⟨4, 3, .flagError⟩ 8 = .error .overflow := by decide

theorem fixed_negative_input :
    laneExec .fixed ⟨4, -2, .flagError⟩ 13 = .ok 3 := by decide

theorem floating_signed_zero :
    floatExec 32 0 = 2147483648 ∧ floatExec 32 2147483648 = 0 := by decide

theorem floating_infinity_bits :
    floatExec 32 2139095040 = 4286578688 := by decide

theorem floating_nan_payload_bits :
    floatExec 32 2143289345 = 4290772993 := by decide

end Casper.BusNegateFull
