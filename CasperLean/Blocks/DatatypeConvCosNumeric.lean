import CasperLean.Blocks.DatatypeConvCosModel

namespace Casper.DatatypeConvCos

theorem power_two_positive (n : Nat) : 0 < (2 : Nat) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [Nat.pow_succ]; omega

theorem scale_nonnegative (c : Config) : 0 ≤ scale c := by
  have h := power_two_positive c.commonBinaryPoint
  unfold scale
  omega

theorem scale_positive (c : Config) : 0 < scale c := by
  have h := power_two_positive c.commonBinaryPoint
  unfold scale
  omega

/-- Complete raw-input partition; order here is the model classifier's order. -/
theorem raw_configurations_exhaustive (r : RawConfig) :
    r.thetaBits ≤ 0 ∨
    (0 < r.thetaBits ∧ r.fftBits ≤ 0) ∨
    (0 < r.thetaBits ∧ 0 < r.fftBits ∧ r.commonBinaryPoint < 17) ∨
    (0 < r.thetaBits ∧ 0 < r.fftBits ∧ 17 ≤ r.commonBinaryPoint ∧
      r.commonWidth < r.commonBinaryPoint + 3) ∨
    (0 < r.thetaBits ∧ 0 < r.fftBits ∧ 17 ≤ r.commonBinaryPoint ∧
      r.commonBinaryPoint + 3 ≤ r.commonWidth ∧ r.commonWidth < r.thetaBits) ∨
    RawLegal r := by
  unfold RawLegal
  omega

theorem resolve_success_iff (r : RawConfig) :
    resolve r = .ok (resolved r) ↔ RawLegal r := by
  by_cases ht : r.thetaBits ≤ 0
  · have hn : ¬ RawLegal r := by unfold RawLegal; omega
    simp [resolve, ht, hn]
  by_cases hf : r.fftBits ≤ 0
  · have hn : ¬ RawLegal r := by unfold RawLegal; omega
    simp [resolve, ht, hf, hn]
  by_cases hb : r.commonBinaryPoint < 17
  · have hn : ¬ RawLegal r := by unfold RawLegal; omega
    simp [resolve, ht, hf, hb, hn]
  by_cases hw : r.commonWidth < r.commonBinaryPoint + 3
  · have hn : ¬ RawLegal r := by unfold RawLegal; omega
    simp [resolve, ht, hf, hb, hw, hn]
  by_cases hs : r.commonWidth < r.thetaBits
  · have hn : ¬ RawLegal r := by unfold RawLegal; omega
    simp [resolve, ht, hf, hb, hw, hs, hn]
  have hr : RawLegal r := by unfold RawLegal; omega
  simp [resolve, ht, hf, hb, hw, hs, hr]

theorem resolved_admissible (r : RawConfig) (h : RawLegal r) :
    Admissible (resolved r) := by
  unfold RawLegal at h
  dsimp [Admissible, resolved]
  omega

theorem resolve_rejects_nonpositive_theta (r : RawConfig) (h : r.thetaBits ≤ 0) :
    resolve r = .error .nonpositiveTheta := by
  simp [resolve, h]

theorem resolve_rejects_nonpositive_fft (r : RawConfig)
    (ht : 0 < r.thetaBits) (hf : r.fftBits ≤ 0) :
    resolve r = .error .nonpositiveFFT := by
  have hn : ¬ r.thetaBits ≤ 0 := by omega
  simp [resolve, hn, hf]

theorem resolve_rejects_slice (r : RawConfig)
    (ht : 0 < r.thetaBits) (hf : 0 < r.fftBits)
    (hb : 17 ≤ r.commonBinaryPoint) (hw : r.commonBinaryPoint + 3 ≤ r.commonWidth)
    (hs : r.commonWidth < r.thetaBits) :
    resolve r = .error .sliceOutsideInput := by
  have hnt : ¬ r.thetaBits ≤ 0 := by omega
  have hnf : ¬ r.fftBits ≤ 0 := by omega
  have hnb : ¬ r.commonBinaryPoint < 17 := by omega
  have hnw : ¬ r.commonWidth < r.commonBinaryPoint + 3 := by omega
  simp [resolve, hnt, hnf, hnb, hnw, hs]

theorem mask_defaults_admissible : Admissible defaultConfig := by decide

theorem every_positive_width_pair_has_configuration (theta fft fractional : Nat)
    (ht : 0 < theta) (hf : 0 < fft) :
    Admissible (witnessConfig theta fft fractional) := by
  dsimp [Admissible, witnessConfig]
  omega

theorem source_structure : sourceNodes.length = 25 ∧ sourceWires.length = 36 ∧
    sourcePorts = [(2, "In1", 1), (26, "out0", 1)] ∧
    sourceMask = [("theta_binary_bits", "17"), ("fft_bits", "18")] := by decide

/-- The source compares to fixed 20.17 constants, independent of both mask widths. -/
theorem source_constant_parameters :
    (7, "n_bits", "20") ∈ sourceParameters ∧
    (7, "bin_pt", "17") ∈ sourceParameters ∧
    (8, "n_bits", "20") ∈ sourceParameters ∧
    (8, "bin_pt", "17") ∈ sourceParameters ∧
    (9, "quantization", "Truncate") ∈ sourceParameters ∧
    (9, "overflow", "Wrap") ∈ sourceParameters ∧
    (13, "force_arith_type", "off") ∈ sourceParameters := by decide

/-- No control setting or combinational suffix adds a second clock. -/
theorem source_latency_parameters :
    (10, "latency", "1") ∈ sourceParameters ∧
    (14, "latency", "1") ∈ sourceParameters ∧
    (16, "latency", "1") ∈ sourceParameters ∧
    (9, "latency", "0") ∈ sourceParameters ∧
    (11, "latency", "0") ∈ sourceParameters ∧
    (12, "latency", "0") ∈ sourceParameters ∧
    (15, "latency", "0") ∈ sourceParameters := by decide

/-- The two comparator flags cannot simultaneously be true for any integer sample. -/
theorem comparators_mutually_exclusive (c : Config) (x : Int) :
    ¬ (gtOne c x = true ∧ ltMinusOne c x = true) := by
  have h := scale_nonnegative c
  simp only [gtOne, ltMinusOne, decide_eq_true_eq]
  omega

theorem selector_legal (c : Config) (x : Int) :
    concat11 (gtOne c x) (ltMinusOne c x) ≤ 2 := by
  have h := comparators_mutually_exclusive c x
  cases ha : gtOne c x <;> cases hb : ltMinusOne c x <;>
    simp_all [concat11]

/-- Nontrivial control-composition bridge from Concat11 and Mux9 to saturation. -/
theorem clamp_routing (c : Config) (x : Int) :
    mux9 c (concat11 (gtOne c x) (ltMinusOne c x)) x = clampSpec c x := by
  have hp := scale_nonnegative c
  by_cases ha : scale c < x
  · have hb : ¬ x < -scale c := by omega
    have hle : scale c ≤ x := by omega
    have hn : -scale c ≤ scale c := by omega
    simp [mux9, concat11, gtOne, ltMinusOne, ha, hb,
      clampSpec, Int.min_def, Int.max_def, hle, hn]
  by_cases hb : x < -scale c
  · have hle : ¬ scale c ≤ x := by omega
    have hn : ¬ -scale c ≤ x := by omega
    simp [mux9, concat11, gtOne, ltMinusOne, ha, hb,
      clampSpec, Int.min_def, Int.max_def, hle, hn]
  have hn : -scale c ≤ x := by omega
  by_cases hle : scale c ≤ x
  · have heq : x = scale c := by omega
    subst x
    have hnn : -scale c ≤ scale c := by omega
    simp [mux9, concat11, gtOne, ltMinusOne, ha, hb,
      clampSpec, Int.max_def, hnn]
  · simp [mux9, concat11, gtOne, ltMinusOne, ha, hb,
      clampSpec, Int.min_def, Int.max_def, hle, hn]

/-- Exact refinement for every mask pair, resolved word format, and integer input. -/
theorem circuit_eq_spec (c : Config) (x : Int) : circuit c x = numericSpec c x := by
  unfold circuit finish
  rw [clamp_routing]
  by_cases h : (clampSpec c x % (2 ^ c.commonWidth : Int)).toNat /
      2 ^ (c.commonWidth - 3) % 8 = 1
  · simp [reinterpret10, convert6, concat10, mux10, relational18,
      slice32, slice34, commonCode, numericSpec, specBits, h]
  · simp [reinterpret10, convert6, concat10, mux10, relational18,
      slice32, slice34, slice37, commonCode, numericSpec, specBits, h]

/-- This aligns the public contract with the reachable three-register state. -/
theorem finish_aligned_eq_spec (c : Config) (x : Int) :
    finish c (gtOne c x) (ltMinusOne c x) x = numericSpec c x :=
  circuit_eq_spec c x

theorem common_code_canonical (c : Config) (x : Int) :
    commonCode c x < 2 ^ c.commonWidth := by
  have hp := power_two_positive c.commonWidth
  have hpos : (0 : Int) < (2 ^ c.commonWidth : Nat) := by omega
  have hnonneg := Int.emod_nonneg x (by omega : ((2 ^ c.commonWidth : Nat) : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos x hpos
  unfold commonCode
  omega

theorem slices_bounded (c : Config) (code : Nat) :
    slice32 c code < 2 ∧ slice34 c code < 8 ∧ slice37 c code < 2 ^ c.thetaBits := by
  unfold slice32 slice34 slice37
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (power_two_positive c.thetaBits)⟩

theorem output_metadata (c : Config) (x : Int) :
    (circuit c x).width = c.fftBits ∧
    (circuit c x).binaryPoint = (c.fftBits : Int) - 1 ∧
    (circuit c x).signed = true := by
  rw [circuit_eq_spec]
  exact ⟨rfl, rfl, rfl⟩

theorem output_code_canonical (c : Config) (x : Int) :
    (circuit c x).code < 2 ^ c.fftBits := by
  rw [circuit_eq_spec]
  exact Nat.mod_lt _ (power_two_positive c.fftBits)

theorem numerical_contract (c : Config) (x : Int) :
    (circuit c x).integerNumerator =
      if specBits c x < 2 ^ (c.fftBits - 1) then (specBits c x : Int)
      else (specBits c x : Int) - (2 ^ c.fftBits : Nat) := by
  rw [circuit_eq_spec]
  rfl

theorem signed_integer_bounds (width code : Nat) (hw : 0 < width)
    (hc : code < 2 ^ width) :
    -((2 ^ (width - 1) : Nat) : Int) ≤ signedInteger width code ∧
      signedInteger width code < (2 ^ (width - 1) : Nat) := by
  cases width with
  | zero => omega
  | succ width =>
    have hp := power_two_positive width
    simp only [Nat.add_sub_cancel, signedInteger, Nat.pow_succ] at *
    split <;> omega

theorem output_signed_range (c : Config) (x : Int) (hc : Admissible c) :
    -((2 ^ (c.fftBits - 1) : Nat) : Int) ≤ (circuit c x).integerNumerator ∧
      (circuit c x).integerNumerator < (2 ^ (c.fftBits - 1) : Nat) := by
  have hw : 0 < c.fftBits := hc.2.1
  have hb := output_code_canonical c x
  rw [circuit_eq_spec] at hb ⊢
  exact signed_integer_bounds c.fftBits (specBits c x) hw hb

theorem convert_wrap (c : Config) (code : Nat) :
    (convert6 c code).code = code % 2 ^ c.fftBits ∧
    (convert6 c code).binaryPoint = 0 ∧ (convert6 c code).signed = true := by
  exact ⟨rfl, rfl, rfl⟩

theorem convert_no_wrap (c : Config) (code : Nat) (h : code < 2 ^ c.fftBits) :
    (convert6 c code).code = code := by simp [convert6, Nat.mod_eq_of_lt h]

theorem reinterpret_preserves_bits (c : Config) (w : Word) :
    (reinterpret10 c w).code = w.code ∧
    (reinterpret10 c w).signed = w.signed ∧
    (reinterpret10 c w).width = w.width := by exact ⟨rfl, rfl, rfl⟩

theorem compatible_promotion_shift (c : Config) (f : InputFormat)
    (h : InputCompatible c f) :
    ((((c.commonBinaryPoint : Int) - f.binaryPoint).toNat : Nat) : Int) =
      (c.commonBinaryPoint : Int) - f.binaryPoint := by
  unfold InputCompatible at h
  omega

theorem unsigned_promotion (c : Config) (f : InputFormat) (raw : Nat)
    (hs : f.signed = false) :
    promote c f raw = (raw % 2 ^ f.width : Nat) *
      (2 ^ (((c.commonBinaryPoint : Int) - f.binaryPoint).toNat) : Nat) := by
  simp [promote, inputInteger, unsignedCode, hs]

theorem signed_promotion (c : Config) (f : InputFormat) (raw : Nat)
    (hs : f.signed = true) :
    promote c f raw = signedInteger f.width (raw % 2 ^ f.width) *
      (2 ^ (((c.commonBinaryPoint : Int) - f.binaryPoint).toNat) : Nat) := by
  simp [promote, inputInteger, unsignedCode, hs]

theorem zero_sample (c : Config) :
    circuit c 0 = ⟨c.fftBits, (c.fftBits : Int) - 1, true, 0⟩ := by
  have hp := scale_positive c
  have hnotabove : ¬ scale c < 0 := by omega
  simp [circuit, finish, gtOne, ltMinusOne, hnotabove,
    concat11, mux9, commonCode, concat10, slice32, mux10,
    relational18, slice34, slice37, convert6, reinterpret10]

theorem default_boundary_witnesses :
    (circuit defaultConfig 131072).integerNumerator = 131071 ∧
    (circuit defaultConfig (-131072)).integerNumerator = -131072 ∧
    (circuit defaultConfig 262144).integerNumerator = 131071 ∧
    (circuit defaultConfig (-262144)).integerNumerator = -131072 ∧
    (circuit defaultConfig 65536).integerNumerator = 65536 ∧
    (circuit defaultConfig (-65536)).integerNumerator = -65536 := by decide

/-- Source-preserved counterexample: widening fftBits is numeric zero extension. -/
theorem widening_changes_sign :
    (circuit ⟨17, 19, 20, 17⟩ (-65536)).integerNumerator = 196608 ∧
    (circuit defaultConfig (-65536)).integerNumerator = -65536 := by decide

/-- Source-preserved counterexample: top three bits test depends on integer headroom. -/
theorem extra_headroom_loses_positive_endpoint :
    (circuit ⟨17, 18, 21, 17⟩ 131072).integerNumerator = 0 ∧
    (circuit defaultConfig 131072).integerNumerator = 131071 := by decide

/-- Source-preserved counterexample: thetaBits is a slice width, not a scaling request. -/
theorem changed_theta_loses_half_scale :
    (circuit ⟨16, 18, 20, 17⟩ 65536).integerNumerator = 0 ∧
    (circuit defaultConfig 65536).integerNumerator = 65536 := by decide

/-- Smallest mask widths are represented, with their actual signed wrap result. -/
theorem one_bit_width_witness :
    Admissible ⟨1, 1, 20, 17⟩ ∧
    (circuit ⟨1, 1, 20, 17⟩ 131072).integerNumerator = -1 := by decide

theorem resolve_rejects_fractional (r : RawConfig)
    (ht : 0 < r.thetaBits) (hf : 0 < r.fftBits) (hb : r.commonBinaryPoint < 17) :
    resolve r = .error .insufficientFractionalPrecision := by
  have hnt : ¬ r.thetaBits ≤ 0 := by omega
  have hnf : ¬ r.fftBits ≤ 0 := by omega
  simp [resolve, hnt, hnf, hb]

theorem resolve_rejects_headroom (r : RawConfig)
    (ht : 0 < r.thetaBits) (hf : 0 < r.fftBits) (hb : 17 ≤ r.commonBinaryPoint)
    (hw : r.commonWidth < r.commonBinaryPoint + 3) :
    resolve r = .error .insufficientCommonHeadroom := by
  have hnt : ¬ r.thetaBits ≤ 0 := by omega
  have hnf : ¬ r.fftBits ≤ 0 := by omega
  have hnb : ¬ r.commonBinaryPoint < 17 := by omega
  simp [resolve, hnt, hnf, hnb, hw]

theorem diagnostic_scopes_are_sinks :
    ∀ e ∈ sourceWires, e.1 ≠ 17 ∧ e.1 ≠ 18 := by decide

theorem diagnostic_slices_feed_only_scope :
    ∀ e ∈ sourceWires,
      (e.1 = 20 ∨ e.1 = 22 ∨ e.1 = 23 ∨ e.1 = 25) → e.2.2.1 = 18 := by decide

theorem packed_word_width (c : Config) (code : Nat) :
    concat10 c code < 2 ^ (c.thetaBits + 1) := by
  have hp := power_two_positive c.thetaBits
  have hb := slices_bounded c code
  have hlow : mux10 c code < 2 ^ c.thetaBits := by
    unfold mux10
    split
    · omega
    · exact hb.2.2
  have hsign : slice32 c code = 0 ∨ slice32 c code = 1 := by omega
  unfold concat10
  rcases hsign with hz | ho
  · rw [hz]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
    omega
  · rw [ho]
    simp only [Nat.one_mul, Nat.pow_succ]
    omega

/-- Default width arithmetic, factored so the proof has no circuit-stage assumptions. -/
theorem default_arithmetic (y : Int) (hy : -131072 ≤ y ∧ y ≤ 131072) :
    signedInteger 18
      ((((y % 1048576).toNat / 524288 % 2) * 131072 +
        (if (y % 1048576).toNat / 131072 % 8 = 1 then 131071
          else (y % 1048576).toNat % 131072)) % 262144) = min 131071 y := by
  by_cases he : y = 131072
  · subst y
    decide
  have htop : ¬ (y % 1048576).toNat / 131072 % 8 = 1 := by omega
  rw [ite_eq_right htop]
  unfold signedInteger
  change (if ((((y % 1048576).toNat / 524288 % 2) * 131072 +
    (y % 1048576).toNat % 131072) % 262144) < 131072 then
    (((((y % 1048576).toNat / 524288 % 2) * 131072 +
      (y % 1048576).toNat % 131072) % 262144 : Nat) : Int)
    else (((((y % 1048576).toNat / 524288 % 2) * 131072 +
      (y % 1048576).toNat % 131072) % 262144 : Nat) : Int) - 262144) = min 131071 y
  split <;> omega

theorem default_all_inputs (x : Int) :
    (circuit defaultConfig x).integerNumerator = max (-131072) (min 131071 x) := by
  rw [circuit_eq_spec]
  have hy : -131072 ≤ clampSpec defaultConfig x ∧
      clampSpec defaultConfig x ≤ 131072 := by
    change -131072 ≤ max (-131072) (min 131072 x) ∧
      max (-131072) (min 131072 x) ≤ 131072
    omega
  have h := default_arithmetic (clampSpec defaultConfig x) hy
  change signedInteger 18 (specBits defaultConfig x) = _
  change signedInteger 18
    ((((clampSpec defaultConfig x % 1048576).toNat / 524288 % 2) * 131072 +
      (if (clampSpec defaultConfig x % 1048576).toNat / 131072 % 8 = 1 then 131071
        else (clampSpec defaultConfig x % 1048576).toNat % 131072)) % 262144) = _
  rw [h]
  change min 131071 (max (-131072) (min 131072 x)) = max (-131072) (min 131071 x)
  omega

/-- Every admissible resolved common format accepts the saved constants' signed type. -/
theorem signed_input_witness (c : Config) (hc : Admissible c) :
    InputCompatible c ⟨20, 17, true⟩ := by
  unfold Admissible at hc
  dsimp [InputCompatible]
  omega

/-- Unsigned input is also represented without losing its highest bit. -/
theorem unsigned_input_witness (c : Config) (hc : Admissible c) :
    InputCompatible c ⟨19, 17, false⟩ := by
  unfold Admissible at hc
  dsimp [InputCompatible]
  omega


/-- Multiplication by powers of two is the exact change of fixed-point binary point. -/
theorem power_two_product (a b : Nat) :
    ((2 ^ a : Nat) : Int) * ((2 ^ b : Nat) : Int) = ((2 ^ (a + b) : Nat) : Int) := by
  rw [Nat.pow_add, Int.natCast_mul]

theorem power_two_monotone {a b : Nat} (h : a ≤ b) :
    ((2 ^ a : Nat) : Int) ≤ ((2 ^ b : Nat) : Int) :=
  Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h)

/-- Capacity is used here: compatible promotion loses neither sign nor magnitude bits. -/
theorem compatible_promote_representable (c : Config) (f : InputFormat) (raw : Nat)
    (hc : InputCompatible c f) :
    -((2 ^ (c.commonWidth - 1) : Nat) : Int) ≤ promote c f raw ∧
      promote c f raw < ((2 ^ (c.commonWidth - 1) : Nat) : Int) := by
  let d := ((c.commonBinaryPoint : Int) - f.binaryPoint).toNat
  have hd : (d : Int) = (c.commonBinaryPoint : Int) - f.binaryPoint :=
    compatible_promotion_shift c f hc
  have hp : (0 : Int) < ((2 ^ d : Nat) : Int) := by
    have h := power_two_positive d
    omega
  have hhalf : (0 : Int) < ((2 ^ (c.commonWidth - 1) : Nat) : Int) := by
    have h := power_two_positive (c.commonWidth - 1)
    omega
  have hcanon := Nat.mod_lt raw (power_two_positive f.width)
  have hwidth : 0 < f.width := hc.1
  change -((2 ^ (c.commonWidth - 1) : Nat) : Int) ≤
      inputInteger f raw * ((2 ^ d : Nat) : Int) ∧
    inputInteger f raw * ((2 ^ d : Nat) : Int) <
      ((2 ^ (c.commonWidth - 1) : Nat) : Int)
  cases hs : f.signed with
  | false =>
    have hcap : f.width + d ≤ c.commonWidth - 1 := by
      have hcp : (f.width : Int) + (c.commonBinaryPoint : Int) - f.binaryPoint + 1 ≤
          (c.commonWidth : Int) := by simpa [hs] using hc.2.2
      omega
    have hbound : (0 : Int) ≤ inputInteger f raw ∧
        inputInteger f raw < ((2 ^ f.width : Nat) : Int) := by
      have heq : inputInteger f raw = ((raw % 2 ^ f.width : Nat) : Int) := by
        simp [inputInteger, hs, unsignedCode]
      rw [heq]
      exact ⟨by omega, Int.ofNat_lt.mpr hcanon⟩
    have hl := Int.mul_le_mul_of_nonneg_right hbound.1 (by omega :
      (0 : Int) ≤ ((2 ^ d : Nat) : Int))
    have hu := Int.mul_lt_mul_of_pos_right hbound.2 hp
    simp only [Int.zero_mul] at hl
    rw [power_two_product] at hu
    have hb := power_two_monotone hcap
    omega
  | true =>
    have hcap : f.width - 1 + d ≤ c.commonWidth - 1 := by
      have hcp : (f.width : Int) + (c.commonBinaryPoint : Int) - f.binaryPoint ≤
          (c.commonWidth : Int) := by simpa [hs] using hc.2.2
      omega
    have hbound : -((2 ^ (f.width - 1) : Nat) : Int) ≤ inputInteger f raw ∧
        inputInteger f raw < ((2 ^ (f.width - 1) : Nat) : Int) := by
      have heq : inputInteger f raw = signedInteger f.width (raw % 2 ^ f.width) := by
        simp [inputInteger, hs, unsignedCode]
      rw [heq]
      exact signed_integer_bounds f.width (raw % 2 ^ f.width) hwidth hcanon
    have hl := Int.mul_le_mul_of_nonneg_right hbound.1 (by omega :
      (0 : Int) ≤ ((2 ^ d : Nat) : Int))
    have hu := Int.mul_lt_mul_of_pos_right hbound.2 hp
    rw [Int.neg_mul, power_two_product] at hl
    rw [power_two_product] at hu
    have hb := power_two_monotone hcap
    omega

/-- Encoding a representable signed integer and decoding its bits is exact. -/
theorem signed_code_roundtrip (width : Nat) (x : Int) (hw : 0 < width)
    (hx : -((2 ^ (width - 1) : Nat) : Int) ≤ x ∧
      x < ((2 ^ (width - 1) : Nat) : Int)) :
    signedInteger width (x % (2 ^ width : Nat)).toNat = x := by
  have hp : (0 : Int) < ((2 ^ (width - 1) : Nat) : Int) := by
    have h := power_two_positive (width - 1)
    omega
  have hm : ((2 ^ width : Nat) : Int) = 2 * ((2 ^ (width - 1) : Nat) : Int) := by
    cases width with
    | zero => omega
    | succ n => simp only [Nat.add_sub_cancel, Nat.pow_succ, Int.natCast_mul]; omega
  by_cases hneg : x < 0
  · have hshift0 : (0 : Int) ≤ (2 ^ width : Nat) + x := by omega
    have hshiftlt : ((2 ^ width : Nat) : Int) + x < (2 ^ width : Nat) := by omega
    have hmod := Int.emod_eq_of_lt hshift0 hshiftlt
    rw [Int.add_emod_left] at hmod
    have hu : (((x % (2 ^ width : Nat)).toNat : Nat) : Int) =
        (2 ^ width : Nat) + x := by omega
    have htest : ¬ (x % (2 ^ width : Nat)).toNat < 2 ^ (width - 1) := by omega
    simp only [signedInteger, ite_eq_right htest]
    omega
  · have hmod : x % (2 ^ width : Nat) = x :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hu : (((x % (2 ^ width : Nat)).toNat : Nat) : Int) = x := by omega
    have htest : (x % (2 ^ width : Nat)).toNat < 2 ^ (width - 1) := by omega
    simp only [signedInteger, ite_eq_left htest]
    exact hu

/-- A compatible source word really is preserved by the common signed representation. -/
theorem compatible_promote_roundtrip (c : Config) (f : InputFormat) (raw : Nat)
    (hc : InputCompatible c f) :
    signedInteger c.commonWidth (commonCode c (promote c f raw)) = promote c f raw := by
  have hd := compatible_promotion_shift c f hc
  have hw : 0 < c.commonWidth := by
    have hcp := hc.2.2
    have hn := hc.1
    cases hs : f.signed <;> simp [hs] at hcp <;> omega
  exact signed_code_roundtrip c.commonWidth (promote c f raw) hw
    (compatible_promote_representable c f raw hc)

/-- Every admissible configuration has a compatible source format at its common precision. -/
theorem compatible_self (c : Config) (hc : Admissible c) :
    InputCompatible c ⟨c.commonWidth, (c.commonBinaryPoint : Int), true⟩ := by
  unfold Admissible at hc
  dsimp [InputCompatible]
  omega

def diagnosticNodes : List Nat := [17, 18, 20, 22, 23, 25]

theorem diagnostic_edges_closed :
    ∀ e ∈ sourceWires, e.1 ∈ diagnosticNodes → e.2.2.1 ∈ diagnosticNodes := by decide

inductive SourcePath : Nat → Nat → Prop where
  | refl (node : Nat) : SourcePath node node
  | cons (edge : Nat × Nat × Nat × Nat) (member : edge ∈ sourceWires)
      {dest : Nat} (tail : SourcePath edge.2.2.1 dest) : SourcePath edge.1 dest

theorem diagnostic_paths_closed {src dest : Nat} (path : SourcePath src dest)
    (hs : src ∈ diagnosticNodes) : dest ∈ diagnosticNodes := by
  induction path with
  | refl node => exact hs
  | cons edge member tail ih => exact ih (diagnostic_edges_closed edge member hs)

/-- No omitted diagnostic computation can reach the functional public output. -/
theorem diagnostic_no_output_path (src : Nat) (hs : src ∈ diagnosticNodes) :
    ¬ SourcePath src 26 := by
  intro hp
  have hclosed := diagnostic_paths_closed hp hs
  have hnot : 26 ∉ diagnosticNodes := by decide
  exact hnot hclosed

end Casper.DatatypeConvCos
