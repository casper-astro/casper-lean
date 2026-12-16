import CasperLean.Core.Ports
import CasperLean.Blocks.DatatypeConvSineModel

namespace Casper.DatatypeConvSine

theorem pow2_positive (n : Nat) : 0 < pow2 n := by
  unfold pow2
  induction n with
  | zero => decide
  | succ n ih => simpa [Nat.pow_succ] using Nat.mul_pos ih (by decide : 0 < 2)

theorem scale_nonnegative (c : Config) : 0 ≤ scale c := by
  exact Int.natCast_nonneg _

theorem scale_positive (c : Config) : 0 < scale c := by
  have h := pow2_positive c.muxBinaryPoint
  unfold scale
  omega

/-- Exact domain partition; failure denotes outside the resolved model domain. -/
theorem resolve_success_iff (r : RawConfig) (c : Config) :
    resolveModel r = some c ↔ RawAdmissible r ∧ r.toConfig = c := by
  by_cases h : RawAdmissible r <;> simp [resolveModel, h]

theorem resolve_failure_iff (r : RawConfig) :
    resolveModel r = none ↔ ¬RawAdmissible r := by
  by_cases h : RawAdmissible r <;> simp [resolveModel, h]

theorem resolve_admissible (r : RawConfig) (c : Config)
    (h : resolveModel r = some c) : Admissible c := by
  rcases (resolve_success_iff r c).mp h with ⟨hr, rfl⟩
  rcases hr with ⟨ht, hf, hp, hw, htw⟩
  dsimp [Admissible, RawConfig.toConfig]
  omega

theorem raw_nonpositive_theta (r : RawConfig) (h : r.thetaBits ≤ 0) :
    resolveModel r = none := by
  apply (resolve_failure_iff r).mpr
  intro hr
  have := hr.1
  omega

theorem raw_nonpositive_fft (r : RawConfig) (h : r.fftBits ≤ 0) :
    resolveModel r = none := by
  apply (resolve_failure_iff r).mpr
  intro hr
  have := hr.2.1
  omega

theorem nominal_admissible : Admissible nominalConfig := by decide

theorem productive_config_admissible (theta fft : Nat)
    (ht : 0 < theta) (hf : 0 < fft) : Admissible (productiveConfig theta fft) := by
  dsimp [Admissible, productiveConfig]
  omega

theorem source_structure :
    sourceNodes.length = 25 ∧ sourceWires.length = 35 ∧
    publicInputs = ["In1"] ∧ publicOutputs = ["out0"] ∧ controlPorts = [] ∧
    maskParameters = [("theta_binary_bits",17), ("fft_bits",18)] ∧
    sourceNodes.filter (fun n => n.latency == 1) =
      [⟨36,"Delay7","Delay",1⟩, ⟨40,"Relational17","Relational",1⟩,
       ⟨42,"Relational19","Relational",1⟩] := by decide

/-- Register and selector connections, including the potentially reversed
    positive/negative selector bits, are checked against the evaluated graph. -/
theorem register_wiring :
    driver 36 1 = some 28 ∧ driver 40 1 = some 28 ∧
    driver 42 1 = some 28 ∧ driver 40 2 = some 34 ∧ driver 42 2 = some 33 ∧
    driver 30 1 = some 42 ∧ driver 30 2 = some 40 ∧
    driver 38 1 = some 30 ∧ driver 38 2 = some 36 ∧
    driver 38 3 = some 34 ∧ driver 38 4 = some 33 := by decide

/-- Both relational predicates cannot hold; selector code three is unreachable
    from an input event, without an assumed child-correctness hypothesis. -/
theorem comparator_exclusion (c : Config) (x : Int) :
    ¬ (relational17 c x = true ∧ relational19 c x = true) := by
  have hs := scale_nonnegative c
  simp only [relational17, relational19, decide_eq_true_eq]
  omega

theorem selector_legal (c : Config) (x : Int) :
    concat11 (relational19 c x) (relational17 c x) ≤ 2 := by
  have hs := scale_nonnegative c
  by_cases hl : x < -scale c
  · have hh : ¬scale c < x := by omega
    simp [concat11, relational17, relational19, bit, hl, hh]
  · by_cases hh : scale c < x <;>
      simp [concat11, relational17, relational19, bit, hl, hh]

theorem mux9_clipping (c : Config) (x : Int) :
    mux9 c (concat11 (relational19 c x) (relational17 c x)) x =
      clippedSpec c x := by
  have hs := scale_nonnegative c
  change _ = maxInteger (-scale c) (minInteger x (scale c))
  by_cases hl : x < -scale c
  · have hh : ¬scale c < x := by omega
    have hxs : x ≤ scale c := by omega
    have hnx : ¬ -scale c ≤ x := by omega
    simp [mux9, select3, concat11, relational17, relational19, bit, hl, hh,
      minInteger, maxInteger, hxs, hnx]
  · by_cases hh : scale c < x
    · have hxs : ¬ x ≤ scale c := by omega
      have hns : -scale c ≤ scale c := by omega
      simp [mux9, select3, concat11, relational17, relational19, bit, hl, hh,
        minInteger, maxInteger, hxs, hns]
    · have hxs : x ≤ scale c := by omega
      have hnx : -scale c ≤ x := by omega
      simp [mux9, select3, concat11, relational17, relational19, bit, hl, hh,
        minInteger, maxInteger, hxs, hnx]

theorem clipping_bounds (c : Config) (x : Int) :
    -scale c ≤ clippedSpec c x ∧ clippedSpec c x ≤ scale c := by
  have hs := scale_nonnegative c
  change -scale c ≤ maxInteger (-scale c) (minInteger x (scale c)) ∧
    maxInteger (-scale c) (minInteger x (scale c)) ≤ scale c
  unfold minInteger maxInteger
  split <;> split <;> omega

/-- Closed arithmetic specification versus the composition of modeled
    comparator, selector, slice, concatenation, conversion and reinterpretation. -/
theorem scalar_correct (c : Config) (x : Int) :
    evalScalar c x = publicSpec c x := by
  unfold evalScalar
  rw [mux9_clipping]
  by_cases h : ((clippedSpec c x % (pow2 c.muxWidth : Int)).toNat /
      pow2 (c.muxWidth - 3)) % 8 = 1
  all_goals simp [evalTail, evalPack, evalSlices, encodeMux, slice32, slice34, slice37,
    concat10, mux10, constant27, relational18, convert6, reinterpret10,
    publicSpec, packedSpec, rawSpec, h]

/-- This is the structural bridge: the public recursive interpreter reads
    `sourceWires`, and agrees with the staged interpretation of those nodes.
    It holds for arbitrary stored values, not an assumed reachable-state rule. -/
theorem netlist_staged (c : Config) (s : State) (current : Option Int) :
    emit c s current = emitStaged c s := by
  rcases s with ⟨d, b, a⟩
  cases d <;> cases b <;> cases a <;> rfl

theorem emit_latch (c : Config) (t : Nat) (input current : Option Int) :
    emit c (latch c t input) current =
      input.map (fun x => ⟨t, evalScalar c x⟩) := by
  rw [netlist_staged]
  cases input <;> rfl

theorem latch_graph_correct (c : Config) (t : Nat) (input : Option Int) :
    latchGraph c t input = latch c t input := by
  cases input <;> rfl

theorem register_alignment (c : Config) (input : Nat → Option Int) (t : Nat) :
    stateAt c input (t + 1) =
      ⟨(input t).map (fun x => ⟨t, x⟩),
        (input t).map (relational17 c), (input t).map (relational19 c)⟩ := by
  exact latch_graph_correct c t (input t)

/-- Every initial register valuation is flushed by the first clock. This avoids
    treating the optional model startup as a source-proved hardware reset. -/
theorem arbitrary_startup_flush (c : Config) (start : State)
    (input : Nat → Option Int) (t : Nat) :
    stateAtFrom c start input (t + 1) = latch c t (input t) := by
  exact latch_graph_correct c t (input t)

theorem run_startup (c : Config) (input : Nat → Option Int) :
    run c input 0 = none := by
  rfl

/-- Principal unbounded-history theorem: exactly one clock, complete output
    bits and signed format, and the identity of the contributing input event. -/
theorem run_contract (c : Config) (input : Nat → Option Int) (t : Nat) :
    run c input (t + 1) = (input t).map (fun x => ⟨t, publicSpec c x⟩) := by
  change emit c (latchGraph c t (input t)) (input (t + 1)) = _
  rw [latch_graph_correct, emit_latch]
  cases h : input t with
  | none => rfl
  | some x => simp only [Option.map_some, scalar_correct]

theorem run_present_iff (c : Config) (input : Nat → Option Int) (t : Nat) :
    (∃ output, run c input (t + 1) = some output) ↔
      ∃ x, input t = some x := by
  rw [run_contract]
  cases input t <;> simp

theorem run_absent_iff (c : Config) (input : Nat → Option Int) (t : Nat) :
    run c input (t + 1) = none ↔ input t = none := by
  rw [run_contract]
  cases input t <;> simp

theorem run_delivery (c : Config) (input : Nat → Option Int) (t : Nat) (x : Int)
    (h : input t = some x) :
    run c input (t + 1) = some ⟨t, publicSpec c x⟩ := by
  rw [run_contract, h]
  rfl

/-- No modeled event may appear at any other clock, including duplicate-valued
    input samples; the proof uses origins rather than comparing payloads. -/
theorem run_origin_unique (c : Config) (input : Nat → Option Int)
    (t : Nat) (output : TaggedOutput) (h : run c input t = some output) :
    output.origin + 1 = t := by
  cases t with
  | zero => simp [run_startup] at h
  | succ n =>
    rw [run_contract] at h
    cases hx : input n with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      cases h
      rfl

theorem run_order (c : Config) (input : Nat → Option Int)
    (t u : Nat) (a b : TaggedOutput)
    (ha : run c input t = some a) (hb : run c input u = some b) :
    (a.origin < b.origin ↔ t < u) ∧ (a.origin = b.origin ↔ t = u) := by
  have hta := run_origin_unique c input t a ha
  have htb := run_origin_unique c input u b hb
  omega

theorem unique_delivery_clock (c : Config) (input : Nat → Option Int)
    (origin : Nat) (x : Int) (h : input origin = some x) :
    (∃ output, run c input (origin + 1) = some output ∧ output.origin = origin) ∧
    ∀ t output, run c input t = some output → output.origin = origin → t = origin + 1 := by
  constructor
  · exact ⟨⟨origin, publicSpec c x⟩, run_delivery c input origin x h, rfl⟩
  · intro t output hout horigin
    have ht := run_origin_unique c input t output hout
    omega

theorem prefix_consistency (c : Config) (xs ys : Nat → Option Int) (length : Nat)
    (h : ∀ t, t < length → xs t = ys t) :
    ∀ t, t ≤ length → run c xs t = run c ys t := by
  intro t ht
  cases t with
  | zero => rw [run_startup, run_startup]
  | succ n =>
    rw [run_contract, run_contract, h n (by omega)]

theorem finite_prefix_length (c : Config) (input : Nat → Option Int) (length : Nat) :
    (runPrefix c input length).length = length := by
  simp [runPrefix]

theorem output_metadata (c : Config) (x : Int) :
    (evalScalar c x).width = c.fftBits ∧
    (evalScalar c x).binaryPoint = c.fftBits - 1 ∧
    (evalScalar c x).signed = true ∧
    (evalScalar c x).bits < pow2 c.fftBits := by
  rw [scalar_correct]
  exact ⟨rfl, rfl, rfl, Nat.mod_lt _ (pow2_positive _)⟩

theorem signed_integer_range (width bits : Nat) (hw : 0 < width) :
    -(pow2 (width - 1) : Int) ≤ signedInteger width bits ∧
    signedInteger width bits < (pow2 (width - 1) : Int) := by
  have hr := Nat.mod_lt bits (pow2_positive width)
  have hp : pow2 width = 2 * pow2 (width - 1) := by
    have he : width = (width - 1) + 1 := by omega
    calc
      pow2 width = pow2 ((width - 1) + 1) := congrArg pow2 he
      _ = 2 * pow2 (width - 1) := by simp [pow2, Nat.pow_succ, Nat.mul_comm]
  dsimp only [signedInteger]
  split <;> omega

theorem pow2_monotone (a b : Nat) (h : a ≤ b) : pow2 a ≤ pow2 b := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    cases a with
    | zero =>
      have hp := pow2_positive (b + 1)
      change 1 ≤ pow2 (b + 1)
      omega
    | succ a =>
      have hi := ih a (by omega)
      simpa only [pow2, Nat.pow_succ] using Nat.mul_le_mul_right 2 hi

theorem shifted_integer_range (x : Int) (base shift : Nat)
    (hlo : -(pow2 base : Int) ≤ x) (hhi : x < (pow2 base : Int)) :
    -(pow2 (base + shift) : Int) ≤ x * (pow2 shift : Int) ∧
    x * (pow2 shift : Int) < (pow2 (base + shift) : Int) := by
  induction shift with
  | zero => simpa [pow2] using And.intro hlo hhi
  | succ shift ih =>
    have he : (pow2 (shift + 1) : Int) = (pow2 shift : Int) * 2 := by
      simp [pow2, Nat.pow_succ]
    have hb : (pow2 (base + (shift + 1)) : Int) =
        (pow2 (base + shift) : Int) * 2 := by
      change (pow2 ((base + shift) + 1) : Int) = (pow2 (base + shift) : Int) * 2
      simp [pow2, Nat.pow_succ]
    rw [he, hb, ← Int.mul_assoc]
    omega

def inputHeadroomExponent (f : InputFormat) : Nat :=
  if f.signed then f.width - 1 else f.width

theorem input_integer_range (f : InputFormat) (bits : Nat) (hw : 0 < f.width) :
    -(pow2 (inputHeadroomExponent f) : Int) ≤ inputInteger f bits ∧
    inputInteger f bits < (pow2 (inputHeadroomExponent f) : Int) := by
  cases hs : f.signed with
  | false =>
    have hr := Nat.mod_lt bits (pow2_positive f.width)
    simp [inputInteger, inputHeadroomExponent, hs] <;> omega
  | true =>
    simpa [inputInteger, inputHeadroomExponent, hs] using
      signed_integer_range f.width bits hw

/-- The inherited signed or unsigned input really fits the resolved signed
    Mux9 word after exact alignment; the width condition is discharged here. -/
theorem input_alignment_fit (c : Config) (f : InputFormat) (bits : Nat)
    (h : CompatibleInput c f) :
    -(pow2 (c.muxWidth - 1) : Int) ≤ alignInput c f bits ∧
    alignInput c f bits < (pow2 (c.muxWidth - 1) : Int) := by
  rcases h with ⟨hw, hp, hwidth⟩
  let e := ((c.muxBinaryPoint : Int) - f.binaryPoint).toNat
  have he : (e : Int) = (c.muxBinaryPoint : Int) - f.binaryPoint := by
    exact Int.toNat_of_nonneg (by omega)
  have hbase : inputHeadroomExponent f + e ≤ c.muxWidth - 1 := by
    cases hs : f.signed <;> simp [inputHeadroomExponent, hs] at * <;> omega
  have hi := input_integer_range f bits hw
  have hshift := shifted_integer_range (inputInteger f bits)
    (inputHeadroomExponent f) e hi.1 hi.2
  have hpow := pow2_monotone (inputHeadroomExponent f + e) (c.muxWidth - 1) hbase
  change -(pow2 (c.muxWidth - 1) : Int) ≤ inputInteger f bits * (pow2 e : Int) ∧
    inputInteger f bits * (pow2 e : Int) < (pow2 (c.muxWidth - 1) : Int)
  omega

theorem output_range (c : Config) (x : Int) (hf : 0 < c.fftBits) :
    -(pow2 (c.fftBits - 1) : Int) ≤ (evalScalar c x).integer ∧
    (evalScalar c x).integer < (pow2 (c.fftBits - 1) : Int) := by
  rw [scalar_correct]
  exact signed_integer_range c.fftBits (packedSpec c x % pow2 c.fftBits) hf

/-- Every accepted input type has a nonnegative exact alignment exponent;
    signed/unsigned adaptation does not assume an implementation output. -/
theorem input_alignment_domain (c : Config) (f : InputFormat)
    (h : CompatibleInput c f) :
    0 ≤ (c.muxBinaryPoint : Int) - f.binaryPoint ∧
    ((((c.muxBinaryPoint : Int) - f.binaryPoint).toNat : Nat) : Int) =
      (c.muxBinaryPoint : Int) - f.binaryPoint := by
  have hb := h.2.1
  constructor
  · omega
  · exact Int.toNat_of_nonneg (by omega)

theorem fixed_input_contract (c : Config) (f : InputFormat) (bits : Nat) :
    evalFixedInput c f bits = publicSpec c
      (inputInteger f bits *
        (pow2 ((c.muxBinaryPoint : Int) - f.binaryPoint).toNat : Int)) := by
  exact scalar_correct c (alignInput c f bits)

theorem signed_input_adapter (c : Config) (width bits : Nat) (bp : Int) :
    evalFixedInput c ⟨width, bp, true⟩ bits =
      publicSpec c (signedInteger width bits *
        (pow2 ((c.muxBinaryPoint : Int) - bp).toNat : Int)) := by
  simpa [inputInteger, alignInput] using
    fixed_input_contract c ⟨width, bp, true⟩ bits

theorem unsigned_input_adapter (c : Config) (width bits : Nat) (bp : Int) :
    evalFixedInput c ⟨width, bp, false⟩ bits =
      publicSpec c ((bits % pow2 width : Nat) *
        (pow2 ((c.muxBinaryPoint : Int) - bp).toNat : Int)) := by
  simpa [inputInteger, alignInput] using
    fixed_input_contract c ⟨width, bp, false⟩ bits

theorem compatible_signed_type (c : Config) (h : Admissible c) :
    CompatibleInput c ⟨c.muxWidth, (c.muxBinaryPoint : Int), true⟩ := by
  rcases h with ⟨ht, hf, hp, hw, htw⟩
  dsimp [CompatibleInput]
  omega

theorem compatible_unsigned_type (c : Config) (h : Admissible c) :
    CompatibleInput c ⟨c.muxWidth - 1, (c.muxBinaryPoint : Int), false⟩ := by
  rcases h with ⟨ht, hf, hp, hw, htw⟩
  dsimp [CompatibleInput]
  omega

theorem input_format_witnesses :
    CompatibleInput nominalConfig ⟨20,17,true⟩ ∧
    CompatibleInput nominalConfig ⟨19,17,false⟩ ∧
    CompatibleInput nominalConfig ⟨1,-1,false⟩ ∧
    (evalFixedInput nominalConfig ⟨20,17,true⟩ 983040).integer = -65536 ∧
    (evalFixedInput nominalConfig ⟨19,17,false⟩ 65536).integer = 65536 ∧
    (evalFixedInput nominalConfig ⟨1,-1,false⟩ 1).integer = 131071 := by
  unfold CompatibleInput
  decide

theorem zero_scalar (c : Config) :
    evalScalar c 0 = ⟨0, c.fftBits, c.fftBits - 1, true⟩ := by
  rw [scalar_correct]
  have hs := scale_nonnegative c
  have hcl : clippedSpec c 0 = 0 := by
    change maxInteger (-scale c) (minInteger 0 (scale c)) = 0
    have hn : -scale c ≤ 0 := by omega
    simp [minInteger, maxInteger, hs, hn]
  simp [publicSpec, packedSpec, rawSpec, hcl]

theorem pow2_greater_one (n : Nat) (hn : 0 < n) : 1 < pow2 n := by
  have hp := pow2_monotone 1 n (by omega)
  change 2 ≤ pow2 n at hp
  omega

theorem unit_scalar (c : Config) (h : Admissible c) :
    evalScalar c 1 = ⟨1, c.fftBits, c.fftBits - 1, true⟩ := by
  rcases h with ⟨ht, hf, hp, hw, htw⟩
  have hs := scale_positive c
  have hclip : clippedSpec c 1 = 1 := by
    change maxInteger (-scale c) (minInteger 1 (scale c)) = 1
    have hlow : -scale c ≤ 1 := by omega
    have hhigh : 1 ≤ scale c := by omega
    simp [minInteger, maxInteger, hlow, hhigh]
  have hmod : (1 : Int) % (pow2 c.muxWidth : Int) = 1 := by
    apply Int.emod_eq_of_lt
    · decide
    · have hm := pow2_greater_one c.muxWidth (by omega)
      omega
  have hr : rawSpec c 1 = 1 := by simp [rawSpec, hclip, hmod]
  have hsign : 1 / pow2 (c.muxWidth - 1) = 0 :=
    Nat.div_eq_of_lt (pow2_greater_one _ (by omega))
  have htop : 1 / pow2 (c.muxWidth - 3) = 0 :=
    Nat.div_eq_of_lt (pow2_greater_one _ (by omega))
  have hlow : 1 % pow2 c.thetaBits = 1 :=
    Nat.mod_eq_of_lt (pow2_greater_one _ ht)
  have hout : 1 % pow2 c.fftBits = 1 :=
    Nat.mod_eq_of_lt (pow2_greater_one _ hf)
  rw [scalar_correct]
  simp [publicSpec, packedSpec, hr, hsign, htop, hlow, hout]

theorem productive_family (theta fft : Nat) (ht : 0 < theta) (hf : 0 < fft) :
    Admissible (productiveConfig theta fft) ∧
    ∀ t, run (productiveConfig theta fft) (fun _ => some 0) (t + 1) =
      some ⟨t, ⟨0, fft, fft - 1, true⟩⟩ := by
  constructor
  · exact productive_config_admissible theta fft ht hf
  · intro t
    rw [run_contract]
    simp only [Option.map_some, ← scalar_correct, zero_scalar, productiveConfig]

theorem productive_nonzero_family (theta fft : Nat) (ht : 0 < theta) (hf : 0 < fft) :
    Admissible (productiveConfig theta fft) ∧
    ∀ t, run (productiveConfig theta fft) (fun _ => some 1) (t + 1) =
      some ⟨t, ⟨1, fft, fft - 1, true⟩⟩ := by
  have hc := productive_config_admissible theta fft ht hf
  constructor
  · exact hc
  · intro t
    rw [run_contract]
    change some (⟨t, publicSpec (productiveConfig theta fft) 1⟩ : TaggedOutput) = _
    rw [← scalar_correct, unit_scalar _ hc]
    rfl

theorem nominal_boundary_witnesses :
    (evalScalar nominalConfig (-262144)).integer = -131072 ∧
    (evalScalar nominalConfig (-131072)).integer = -131072 ∧
    (evalScalar nominalConfig (-65536)).integer = -65536 ∧
    (evalScalar nominalConfig 0).integer = 0 ∧
    (evalScalar nominalConfig 65536).integer = 65536 ∧
    (evalScalar nominalConfig 131071).integer = 131071 ∧
    (evalScalar nominalConfig 131072).integer = 131071 ∧
    (evalScalar nominalConfig 262144).integer = 131071 := by decide

/-- 18-bit two's-complement decoding of an in-range code, with numerals exposed. -/
theorem signed_integer_eighteen (n : Nat) (h : n < 262144) :
    signedInteger 18 n = if n < 131072 then (n : Int) else (n : Int) - 262144 := by
  have hm : n % pow2 18 = n := Nat.mod_eq_of_lt h
  show (if n % pow2 18 < pow2 (18 - 1) then ((n % pow2 18 : Nat) : Int)
      else ((n % pow2 18 : Nat) : Int) - ((pow2 18 : Nat) : Int)) = _
  rw [hm]
  rfl

/-- The nominal Mux9 clamp is the closed `[-2^17, 2^17]` saturation. -/
theorem nominal_clipped (x : Int) :
    clippedSpec nominalConfig x = max (-131072) (min x 131072) := by
  show maxInteger (-131072) (minInteger x 131072) = _
  unfold maxInteger minInteger
  by_cases h1 : x ≤ 131072
  · rw [if_pos h1]
    by_cases h2 : (-131072 : Int) ≤ x
    · rw [if_pos h2]
      omega
    · rw [if_neg h2]
      omega
  · rw [if_neg h1, if_pos (show (-131072 : Int) ≤ 131072 by decide)]
    omega

/-- The nominal 20-bit Mux9 code of a clipped value. -/
theorem nominal_raw (x v : Int) (hv : clippedSpec nominalConfig x = v) :
    rawSpec nominalConfig x = (v % 1048576).toNat := by
  show (clippedSpec nominalConfig x % 1048576).toNat = _
  rw [hv]

/-- Nominal slice, endpoint-correction, concatenation and 18-bit decoding. -/
theorem nominal_public_integer (x : Int) :
    (publicSpec nominalConfig x).integer =
      signedInteger 18 ((rawSpec nominalConfig x / 524288 % 2 * 131072 +
        (if rawSpec nominalConfig x / 131072 % 8 = 1 then 131071
         else rawSpec nominalConfig x % 131072)) % 262144) := by
  first
  | rfl
  | (show signedInteger nominalConfig.fftBits
        (packedSpec nominalConfig x % pow2 nominalConfig.fftBits) = _
     rfl)

/-- Principal nominal semantics: for every integer input code, the default
    configuration is the saturating `Fix_18_17` clamp to `[-2^17, 2^17 - 1]`. -/
theorem nominal_saturating_clamp (x : Int) :
    (evalScalar nominalConfig x).integer = max (-131072) (min x 131071) := by
  rw [scalar_correct, nominal_public_integer]
  have hclip := nominal_clipped x
  by_cases hA : x < -131072
  · -- Saturated at -1: code 0xE0000, sign 1, top bits 111, low bits 0.
    have hv : clippedSpec nominalConfig x = -131072 := by
      rw [hclip]
      omega
    rw [nominal_raw x (-131072) hv,
      show max (-131072) (min x 131071) = (-131072 : Int) by omega]
    decide
  · by_cases hB : x < 0
    · -- Negative in range: the low 17 bits and the sign bit reconstruct x.
      have hv : clippedSpec nominalConfig x = x := by
        rw [hclip]
        omega
      have hnv : ((rawSpec nominalConfig x : Nat) : Int) = x + 1048576 := by
        rw [nominal_raw x x hv, show x % 1048576 = x + 1048576 by omega]
        exact Int.toNat_of_nonneg (by omega)
      generalize rawSpec nominalConfig x = n at hnv ⊢
      rw [if_neg (show ¬(n / 131072 % 8 = 1) by omega),
        show (n / 524288 % 2 * 131072 + n % 131072) % 262144 = n - 786432 by omega,
        signed_integer_eighteen (n - 786432) (by omega),
        if_neg (show ¬(n - 786432 < 131072) by omega)]
      omega
    · by_cases hC : x < 131072
      · -- Nonnegative in range: every stage is the identity on x.
        have hv : clippedSpec nominalConfig x = x := by
          rw [hclip]
          omega
        have hnv : ((rawSpec nominalConfig x : Nat) : Int) = x := by
          rw [nominal_raw x x hv, show x % 1048576 = x by omega]
          exact Int.toNat_of_nonneg (by omega)
        generalize rawSpec nominalConfig x = n at hnv ⊢
        rw [if_neg (show ¬(n / 131072 % 8 = 1) by omega),
          show (n / 524288 % 2 * 131072 + n % 131072) % 262144 = n by omega,
          signed_integer_eighteen n (by omega),
          if_pos (show n < 131072 by omega)]
        omega
      · -- Saturated at +1: top bits 001 select the 2^17 - 1 endpoint code.
        have hv : clippedSpec nominalConfig x = 131072 := by
          rw [hclip]
          omega
        rw [nominal_raw x 131072 hv,
          show max (-131072) (min x 131071) = (131071 : Int) by omega]
        decide

/-- Increasing fft_bits does not sign-extend the unsigned concatenation. -/
theorem widened_fft_sign_counterexample :
    Admissible ⟨17,19,20,17⟩ ∧
    (evalScalar ⟨17,19,20,17⟩ (-65536)).bits = 196608 ∧
    (evalScalar ⟨17,19,20,17⟩ (-65536)).integer = 196608 ∧
    (evalScalar ⟨17,19,20,17⟩ (-65536)).binaryPoint = 18 := by decide

/-- With a wider inherited Mux9 type, +1 need not have top bits 001. -/
theorem widened_mux_endpoint_counterexample :
    Admissible ⟨17,18,21,17⟩ ∧
    (evalScalar ⟨17,18,21,17⟩ 131072).integer = 0 ∧
    (evalScalar nominalConfig 131072).integer = 131071 := by decide

theorem changed_binary_point_counterexample :
    Admissible ⟨17,18,21,18⟩ ∧
    (evalScalar ⟨17,18,21,18⟩ 131072).integer = 0 ∧
    (evalScalar nominalConfig 65536).integer = 65536 := by decide

theorem changed_theta_counterexample :
    Admissible ⟨16,18,20,17⟩ ∧
    (evalScalar ⟨16,18,20,17⟩ (-65536)).integer = 65536 ∧
    (evalScalar ⟨16,18,20,17⟩ (-65536)).binaryPoint = 17 := by decide

theorem narrowed_fft_wrap_witness :
    Admissible ⟨17,17,20,17⟩ ∧
    (evalScalar ⟨17,17,20,17⟩ 65536).integer = -65536 := by decide

theorem minimum_width_witness :
    Admissible ⟨1,1,20,17⟩ ∧
    (evalScalar ⟨1,1,20,17⟩ 1).integer = -1 ∧
    (evalScalar ⟨1,1,20,17⟩ 0).integer = 0 := by decide

theorem maximum_slice_width_witness :
    Admissible ⟨20,21,20,17⟩ ∧
    (evalScalar ⟨20,21,20,17⟩ (-65536)).integer = -65536 := by decide

theorem raw_boundary_witnesses :
    resolveModel ⟨0,18,20,17⟩ = none ∧
    resolveModel ⟨-1,18,20,17⟩ = none ∧
    resolveModel ⟨17,0,20,17⟩ = none ∧
    resolveModel ⟨17,-1,20,17⟩ = none ∧
    resolveModel ⟨21,18,20,17⟩ = none ∧
    resolveModel ⟨17,18,19,17⟩ = none ∧
    resolveModel ⟨17,18,20,16⟩ = none ∧
    resolveModel ⟨17,18,20,17⟩ = some nominalConfig := by decide

end Casper.DatatypeConvSine

namespace Casper.DatatypeConvSine
namespace Simulink
open Casper.Simulink

def inputs (f : InputFormat) : Ports :=
  single (if f.signed then signedTy f.width f.binaryPoint else unsignedTy f.width f.binaryPoint)

def outputs (c : Config) : Ports := single (signedTy c.fftBits (c.fftBits - 1 : Nat))

variable (c : Config) (f : InputFormat)

def encode (x : Stream (inputs f)) (t : Nat) : Option Int :=
  some (alignInput c f ((x t).data ()).toNat)

/-- Use the observed event identity to align sync and silence the empty register. -/
def decode (x : Stream (inputs f)) (y : Option TaggedOutput) : PortFrame (outputs c) :=
  ⟨fun _ => BitVec.ofNat c.fftBits ((y.map (·.word.bits)).getD 0),
    (y.map (fun v => (x v.origin).sync)).getD false⟩

def block : SimulinkBlock (inputs f) (outputs c) :=
  ⟨fun x t => decode c f x (run c (encode c f x) t)⟩

theorem spec : Spec (block c f) (fun x t =>
    decode c f x (match t with
      | 0 => none
      | k + 1 => (encode c f x k).map fun v => ⟨k, publicSpec c v⟩)) := by
  intro x
  funext t
  cases t with
  | zero => exact congrArg (decode c f x) (run_startup c (encode c f x))
  | succ k => exact congrArg (decode c f x) (run_contract c (encode c f x) k)

theorem sync : SyncContract (block c f) 1 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c f x]
  funext t
  cases t <;> rfl

end Simulink
end Casper.DatatypeConvSine
