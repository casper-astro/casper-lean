import CasperLean.Blocks.Of1Contract

/-! Nonvacuity, signed-parameter classes, and distinguishing source witnesses.
All closed witnesses use kernel reduction; none uses an external oracle. -/
namespace CasperLean.Of1

theorem exact_weight_positive (b : Int) : 0 < (2 : Rat) ^ b :=
  Rat.zpow_pos (by decide)

/-- Every signed parameter pair has a concrete overflowing input, and the
result is nonzero even for negative bit indices. -/
theorem every_parameter_productive (n b : Int) :
    runEvent (resolveExact ⟨n, b⟩) ⟨.finite (-1), .finite 0⟩ =
      some (.finite ((2 : Rat) ^ b)) ∧ 0 < (2 : Rat) ^ b := by
  constructor
  · rw [exact_integer_contract]
    simp [show (-1 : Rat) < 0 by decide]
  · exact exact_weight_positive b

theorem two_pow_nat_at_least_one (n : Nat) : 1 ≤ (2 : Rat) ^ n := by
  have hp : (0 : Rat) < (2 : Rat) ^ n := Rat.pow_pos (by decide)
  have hi : (0 : Int) < (2 : Int) ^ n := by simpa [Rat.lt_iff] using hp
  have hi' : (1 : Int) ≤ (2 : Int) ^ n := by omega
  simpa [Rat.le_iff] using hi'

theorem nonnegative_bits_threshold (n : Int) (hn : 0 ≤ n) :
    0 ≤ (2 : Rat) ^ n - 1 := by
  cases n with
  | ofNat k =>
    apply (Rat.le_iff_sub_nonneg 1 _).mp
    exact two_pow_nat_at_least_one k
  | negSucc k => omega

/-- Every ordinary width, including zero, has a useful non-overflow event. -/
theorem nonnegative_bits_safe (n b : Int) (hn : 0 ≤ n) :
    runEvent (resolveExact ⟨n, b⟩) ⟨.finite 0, .finite 0⟩ = some (.finite 0) := by
  have hb := Rat.not_lt.mpr (nonnegative_bits_threshold n hn)
  rw [exact_integer_contract]
  simp [hb]

/-- Both endpoints are included for every nonnegative width, not merely for
the default eight-bit configuration. -/
theorem nonnegative_bits_endpoints (n b : Int) (hn : 0 ≤ n) :
    runEvent (resolveExact ⟨n, b⟩)
      ⟨.finite 0, .finite ((2 : Rat) ^ n - 1)⟩ = some (.finite 0) := by
  have hb := Rat.not_lt.mpr (nonnegative_bits_threshold n hn)
  rw [exact_integer_contract]
  simp [hb]

/-- Threshold plus one triggers either port independently for every signed
exponent and bit index. -/
theorem every_parameter_upper_overflow (n b : Int) :
    runEvent (resolveExact ⟨n, b⟩) ⟨.finite ((2 : Rat) ^ n), .finite 0⟩ =
      some (.finite ((2 : Rat) ^ b)) ∧
    runEvent (resolveExact ⟨n, b⟩) ⟨.finite 0, .finite ((2 : Rat) ^ n)⟩ =
      some (.finite ((2 : Rat) ^ b)) := by
  have hu : (2 : Rat) ^ n - 1 < (2 : Rat) ^ n := by
    rw [Rat.sub_lt_iff]
    simpa only [Rat.add_zero] using (Rat.add_lt_add_left (c := (2 : Rat) ^ n)).mpr
      (by decide : (0 : Rat) < 1)
  constructor <;> rw [exact_integer_contract] <;> simp [hu]

theorem negative_bits_threshold (n : Int) (hn : n < 0) :
    (2 : Rat) ^ n - 1 < 0 := by
  cases n with
  | ofNat k =>
    exact False.elim ((Int.not_lt.mpr (Int.natCast_nonneg k)) hn)
  | negSucc k =>
    have hp : (0 : Rat) < (2 : Rat) ^ (k + 1) := Rat.pow_pos (by decide)
    have htwo : (2 : Rat) ≤ (2 : Rat) ^ (k + 1) := by
      rw [Rat.pow_succ]
      simpa using Rat.mul_le_mul_of_nonneg_right
        (c := (2 : Rat)) (two_pow_nat_at_least_one k) (by decide)
    have hlarge : (1 : Rat) < (2 : Rat) ^ (k + 1) := by
      apply Rat.not_le.mp
      intro h
      exact (by decide : ¬ (2 : Rat) ≤ 1) (Rat.le_trans htwo h)
    have hinv : ((2 : Rat) ^ (k + 1))⁻¹ < 1 := by
      apply Rat.lt_of_mul_lt_mul_right (c := (2 : Rat) ^ (k + 1))
        (hc := Rat.le_of_lt hp)
      simpa [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)] using hlarge
    rw [show Int.negSucc k = -((k + 1 : Nat) : Int) from rfl,
      Rat.zpow_neg, Rat.zpow_natCast, Rat.sub_lt_iff]
    simpa only [Rat.zero_add] using hinv

/-- Negative ADC widths are not silently discarded: their exact interval is
empty, and every finite input pair must overflow. -/
theorem negative_bits_always_overflow (n b : Int) (hn : n < 0) (x y : Rat) :
    Overflow (resolveExact ⟨n, b⟩) ⟨.finite x, .finite y⟩ := by
  have hu := negative_bits_threshold n hn
  change x < 0 ∨ (2 : Rat) ^ n - 1 < x ∨ y < 0 ∨ (2 : Rat) ^ n - 1 < y
  by_cases hx : x < 0
  · exact Or.inl hx
  · apply Or.inr
    apply Or.inl
    apply Rat.not_le.mp
    intro h
    exact (Rat.not_le.mpr hu) (Rat.le_trans (Rat.not_lt.mp hx) h)

theorem negative_bits_output (n b : Int) (hn : n < 0) (x y : Rat) :
    runEvent (resolveExact ⟨n, b⟩) ⟨.finite x, .finite y⟩ =
      some (.finite ((2 : Rat) ^ b)) := by
  rw [runEvent_contract, publicSpec,
    ite_eq_left (negative_bits_always_overflow n b hn x y)]
  rfl

/-- At width zero, only the exact pair (0,0) avoids overflow. -/
theorem zero_bits_safe_iff (b : Int) (x y : Rat) :
    ¬ Overflow (resolveExact ⟨0, b⟩) ⟨.finite x, .finite y⟩ ↔ x = 0 ∧ y = 0 := by
  simp only [resolveExact, Rat.zpow_zero, Rat.sub_self]
  rw [finite_no_overflow_iff]
  constructor
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    exact ⟨Rat.le_antisymm hx1 hx0, Rat.le_antisymm hy1 hy0⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩

theorem default_endpoints :
    runEvent (resolveExact libraryDefaults) ⟨.finite 0, .finite 255⟩ = some (.finite 0) ∧
    runEvent (resolveExact libraryDefaults) ⟨.finite 255, .finite 0⟩ = some (.finite 0) := by
  decide +kernel

theorem four_overflow_causes :
    runEvent (resolveExact libraryDefaults) ⟨.finite (-1), .finite 0⟩ = some (.finite 1) ∧
    runEvent (resolveExact libraryDefaults) ⟨.finite 256, .finite 0⟩ = some (.finite 1) ∧
    runEvent (resolveExact libraryDefaults) ⟨.finite 0, .finite (-1)⟩ = some (.finite 1) ∧
    runEvent (resolveExact libraryDefaults) ⟨.finite 0, .finite 256⟩ = some (.finite 1) := by
  decide +kernel

theorem fractional_sample_preserved :
    runEvent (resolveExact libraryDefaults) ⟨.finite (511 / 2), .finite 0⟩ =
      some (.finite 1) := by
  decide +kernel

theorem nondefault_weight :
    runEvent (resolveExact ⟨8, 3⟩) ⟨.finite 0, .finite 256⟩ = some (.finite 8) := by
  decide +kernel

theorem negative_bit_fraction :
    runEvent (resolveExact ⟨8, -1⟩) ⟨.finite 0, .finite 256⟩ =
      some (.finite (1 / 2)) := by
  decide +kernel

theorem zero_and_negative_width_boundaries :
    runEvent (resolveExact ⟨0, 0⟩) ⟨.finite 0, .finite 0⟩ = some (.finite 0) ∧
    runEvent (resolveExact ⟨0, 0⟩) ⟨.finite 0, .finite 1⟩ = some (.finite 1) ∧
    runEvent (resolveExact ⟨-1, 0⟩) ⟨.finite 0, .finite 0⟩ = some (.finite 1) := by
  decide +kernel

theorem one_bit_boundary :
    runEvent (resolveExact ⟨1, 0⟩) ⟨.finite 0, .finite 1⟩ = some (.finite 0) ∧
    runEvent (resolveExact ⟨1, 0⟩) ⟨.finite 2, .finite 0⟩ = some (.finite 1) := by
  decide +kernel

/-- NaN is unordered rather than being treated as an ordinary out-of-range
real. A NaN on one port does not suppress overflow on the other port. -/
theorem nan_comparison_witness :
    runEvent (resolveExact libraryDefaults) ⟨.nan, .finite 0⟩ = some (.finite 0) ∧
    runEvent (resolveExact libraryDefaults) ⟨.nan, .nan⟩ = some (.finite 0) ∧
    runEvent (resolveExact libraryDefaults) ⟨.nan, .finite 256⟩ = some (.finite 1) := by
  decide +kernel

theorem infinite_samples_overflow :
    runEvent (resolveExact libraryDefaults) ⟨.negInf, .finite 0⟩ = some (.finite 1) ∧
    runEvent (resolveExact libraryDefaults) ⟨.finite 0, .posInf⟩ = some (.finite 1) := by
  decide +kernel

theorem infinite_gain_zero_witness :
    runEvent { resolveExact libraryDefaults with gain := .posInf }
      ⟨.finite 0, .finite 0⟩ = some .nan ∧
    runEvent { resolveExact libraryDefaults with gain := .posInf }
      ⟨.finite 0, .finite 256⟩ = some .posInf ∧
    runEvent { resolveExact libraryDefaults with gain := .negInf }
      ⟨.finite (-1), .finite 0⟩ = some .negInf := by
  decide +kernel

theorem nan_gain_witness (c : Resolved) (s : Samples) :
    runEvent { c with gain := .nan } s = some .nan := by
  rw [runEvent_contract]
  unfold publicSpec
  split <;> rfl

/-- Port-specific resolved threshold casts cannot be replaced by one global
threshold without losing this legal resolved behavior. -/
theorem port_specific_thresholds :
    runEvent ⟨.finite 0, .finite 127, .finite 0, .finite 255, .finite 8⟩
      ⟨.finite 128, .finite 128⟩ = some (.finite 8) ∧
    runEvent ⟨.finite 0, .finite 127, .finite 0, .finite 255, .finite 8⟩
      ⟨.finite 0, .finite 128⟩ = some (.finite 0) := by
  decide +kernel

/-- A scalar broadcasts without a reduction across the two array lanes. -/
def witnessBroadcastFrame : Frame [2] :=
  { constants := fun _ => resolveExact ⟨8, 3⟩
    s0 := .scalar (.finite 0)
    s1 := .array (fun lane => if lane.val = 0 then .finite 255 else .finite 256) }

theorem scalar_broadcast_lane_witness :
    runFrame witnessBroadcastFrame ⟨0, by decide⟩ = some (.finite 0) ∧
    runFrame witnessBroadcastFrame ⟨1, by decide⟩ = some (.finite 8) := by
  decide +kernel

theorem broadcast_origin_witness (event : Nat) :
    runStream (fun _ => witnessBroadcastFrame) event ⟨0, by decide⟩ =
      some ⟨event, 0, .finite 0⟩ ∧
    runStream (fun _ => witnessBroadcastFrame) event ⟨1, by decide⟩ =
      some ⟨event, 1, .finite 8⟩ := by
  constructor
  · unfold runStream
    rw [scalar_broadcast_lane_witness.1]
    rfl
  · unfold runStream
    rw [scalar_broadcast_lane_witness.2]
    rfl

def witnessAlternatingInput (event : Nat) : Frame [] :=
  { constants := fun _ => resolveExact libraryDefaults
    s0 := .scalar (if event % 2 = 0 then .finite 256 else .finite 0)
    s1 := .scalar (.finite 0) }

/-- Overflow is visible at event zero and clears at the very next safe event;
there is neither startup fill, one-event delay, nor sticky accumulation. -/
theorem immediate_alternating_witness :
    runPrefix witnessAlternatingInput 4 ⟨0, by decide⟩ =
      [some ⟨0, 0, .finite 1⟩, some ⟨1, 0, .finite 0⟩,
       some ⟨2, 0, .finite 1⟩, some ⟨3, 0, .finite 0⟩] := by
  decide +kernel

/-- Shape changes scalar → two lanes → empty → scalar, independently of
history. The two-lane event also distinguishes its two output identities. -/
def witnessChangingShapeInput (event : Nat) : DynamicFrame :=
  if event % 3 = 0 then
    ⟨[], { constants := fun _ => resolveExact libraryDefaults
           s0 := .scalar (.finite 256), s1 := .scalar (.finite 0) }⟩
  else if event % 3 = 1 then
    ⟨[2], witnessBroadcastFrame⟩
  else
    ⟨[0], { constants := fun _ => resolveExact libraryDefaults
            s0 := .scalar (.finite 256), s1 := .scalar (.finite 0) }⟩

theorem changing_shape_witness :
    runDynamicPrefix witnessChangingShapeInput 4 =
      [[some ⟨0, 0, .finite 1⟩],
       [some ⟨1, 0, .finite 0⟩, some ⟨1, 1, .finite 8⟩],
       [], [some ⟨3, 0, .finite 1⟩]] := by
  decide +kernel

end CasperLean.Of1
