import CasperLean.Core.Ports
import CasperLean.Blocks.FineDelSubBlkHistory

namespace Casper.Blocks.FineDelSubBlk

structure InputFormat where
  bits : Nat
  signed : Bool
  binaryBits : Int
  deriving DecidableEq

/- A model-domain adapter for integer raw mask parameters. It does not
evaluate MATLAB strings, pi, or vendor defaults. Resolved constants and the
inherited input format are supplied explicitly. fftLen = 1 returns the
zero-counter-width mathematical extension, not a vendor-validity claim. -/
def resolveMask (r : RawMask) (f : InputFormat) (low upper : Nat) : Option Config :=
  if 0 < r.fftLen ∧ 0 < r.thetaBits then
    some ⟨counterBitsForLength r.fftLen.toNat, r.thetaBits.toNat, r.thetaBinaryBits,
      f.bits, f.signed, f.binaryBits, low, upper⟩
  else none

theorem resolveMask_positive (r : RawMask) (f : InputFormat) (low upper : Nat)
    (hf : 0 < r.fftLen) (hb : 0 < r.thetaBits) :
    resolveMask r f low upper =
      some ⟨counterBitsForLength r.fftLen.toNat, r.thetaBits.toNat, r.thetaBinaryBits,
        f.bits, f.signed, f.binaryBits, low, upper⟩ := by
  simp [resolveMask, hf, hb]

theorem resolveMask_none_iff (r : RawMask) (f : InputFormat) (low upper : Nat) :
    resolveMask r f low upper = none ↔ r.fftLen ≤ 0 ∨ r.thetaBits ≤ 0 := by
  unfold resolveMask
  split <;> simp_all <;> omega

theorem resolved_configuration_parameters (r : RawMask) (f : InputFormat) (low upper : Nat)
    (c : Config) (h : resolveMask r f low upper = some c) :
    0 < r.fftLen ∧ 0 < r.thetaBits ∧
    c.counterBits = counterBitsForLength r.fftLen.toNat ∧
    c.thetaBits = r.thetaBits.toNat ∧ c.thetaBinaryBits = r.thetaBinaryBits ∧
    c.inputBits = f.bits ∧ c.inputSigned = f.signed ∧ c.inputBinaryBits = f.binaryBits ∧
    c.lowConstant = low ∧ c.upperConstant = upper := by
  unfold resolveMask at h
  split at h
  next hp =>
    have hc := Option.some.inj h
    subst c
    exact ⟨hp.1, hp.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  next hp => simp at h

theorem configurations_exhaustive (r : RawMask) :
    (r.fftLen ≤ 0 ∧ classify r = .nonpositiveFft) ∨
    (0 < r.fftLen ∧ r.thetaBits ≤ 0 ∧ classify r = .nonpositiveTheta) ∨
    (r.fftLen = 1 ∧ 0 < r.thetaBits ∧ classify r = .unitFft) ∨
    (1 < r.fftLen ∧ 0 < r.thetaBits ∧ classify r = .general) := by
  by_cases hf : r.fftLen ≤ 0
  · exact Or.inl ⟨hf, by simp [classify, hf]⟩
  · by_cases hb : r.thetaBits ≤ 0
    · exact Or.inr (Or.inl ⟨by omega, hb, by simp [classify, hf, hb]⟩)
    · by_cases hu : r.fftLen = 1
      · exact Or.inr (Or.inr (Or.inl ⟨hu, by omega, by simp [classify, hb, hu]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by simp [classify, hf, hb, hu]⟩))

theorem integer_boundaries_visible :
    classify ⟨-1, 12, 9⟩ = .nonpositiveFft ∧
    classify ⟨0, 12, 9⟩ = .nonpositiveFft ∧
    classify ⟨1024, -1, 9⟩ = .nonpositiveTheta ∧
    classify ⟨1024, 0, 9⟩ = .nonpositiveTheta ∧
    classify ⟨1, 1, -4⟩ = .unitFft ∧
    classify ⟨2, 1, 27⟩ = .general ∧
    counterBitsForLength 1 = 0 ∧ counterBitsForLength 1024 = 10 := by decide

theorem lag_bound (z : Nat) (f : Nat → Nat) (d t bound : Nat)
    (hz : z < bound) (hf : ∀ k, f k < bound) : lag z f d t < bound := by
  rw [lag_formula]
  split
  · exact hf _
  · exact hz

theorem publicCode_bound (c : Config) (i : Nat → Input) (t : Nat) :
    publicCode c i t < modulus c.thetaBits := by
  unfold publicCode
  split
  · exact wrap_lt _ _
  · exact lag_bound 0 (product1Spec c i) 6 t (modulus c.thetaBits)
      (modulus_pos _) (fun k => quantize_lt c _ _)

theorem values_state_contract (c : Config) (i : Nat → Input) (t : Nat) :
    run c i t = historyState c i t ∧ traceAt c i t = publicSpec c i t :=
  ⟨run_refines_history c i t, output_refines_spec c i t⟩

theorem numerical_contract (c : Config) (i : Nat → Input) (t : Nat) :
    (traceAt c i t).code < modulus c.thetaBits ∧
    (traceAt c i t).width = c.thetaBits ∧
    (traceAt c i t).signed = true ∧
    (traceAt c i t).binaryPoint = c.thetaBinaryBits ∧
    (traceAt c i t).value = ⟨signedInteger c.thetaBits (publicCode c i t), c.thetaBinaryBits⟩ := by
  rw [output_refines_spec]
  exact ⟨publicCode_bound c i t, rfl, rfl, rfl, rfl⟩

theorem identity_order_contract (c : Config) (i : Nat → Input) (n : Nat) :
    (runTrace c i n).map Delivery.clock = List.range n ∧
    ((runTrace c i n).map Delivery.clock).Nodup ∧
    (run c i n).counter1 = wrap c.counterBits
      (2 * (eventsSince (fun k => (i k).sync) (fun _ => true) n).length) ∧
    (run c i n).counter2 = wrap c.counterBits
      (2 * (eventsSince (reset2Spec c i) (enable2Spec c i) n).length) :=
  ⟨delivery_clocks c i n, delivery_no_duplicate_clocks c i n,
   counter1_count_identity c i n, counter2_count_identity c i n⟩

theorem timing_contract (c : Config) (i : Nat → Input) (t : Nat) :
    (run c i t).mult1.third = lag 0 (product1Spec c i) 3 t ∧
    (run c i t).mult2.third = lag 0 (product2Spec c i) 3 t ∧
    (run c i t).selectDelay.third = lag false (enable2Spec c i) 3 t ∧
    (run c i t).productDelay.third = lag 0 (product1Spec c i) 6 t ∧
    (run c i t).counterDelay.third = lag 0 (counter1Spec c i) 3 t := by
  rw [run_refines_history]
  simp [historyState, pipeSpec, lag_compose]

theorem controls_restart_contract (c : Config) (i : Nat → Input) (t : Nat) :
    (run c i (t + 1)).held =
      (if (i t).sync then wrap c.inputBits (i t).theta else (run c i t).held) ∧
    (run c i (t + 1)).counter1 =
      (if (i t).sync then 0 else bump c.counterBits (run c i t).counter1) ∧
    (run c i (t + 1)).counter2 =
      (if (run c i t).counterDelay.third = 0 then 0
       else if lowValue c ≤ (run c i t).mult1.third then bump c.counterBits (run c i t).counter2
       else (run c i t).counter2) ∧
    (run c i (t + 1)).mult1 = (run c i t).mult1.push (quantize c (run c i t).held (run c i t).counter1) ∧
    (run c i (t + 1)).mult2 = (run c i t).mult2.push (quantize c (run c i t).held (run c i t).counter2) := by
  simp [run, step, combinational]

theorem progress_contract (c : Config) (i : Nat → Input) (n : Nat) :
    (runTrace c i n).length = n ∧ (runTrace c i (n + 1)).length = (runTrace c i n).length + 1 := by
  simp [delivery_length]

structure FullContract (c : Config) (i : Nat → Input) : Prop where
  valuesState : ∀ t, run c i t = historyState c i t ∧ traceAt c i t = publicSpec c i t
  numerical : ∀ t, (traceAt c i t).code < modulus c.thetaBits ∧
    (traceAt c i t).width = c.thetaBits ∧ (traceAt c i t).signed = true ∧
    (traceAt c i t).binaryPoint = c.thetaBinaryBits ∧
    (traceAt c i t).value = ⟨signedInteger c.thetaBits (publicCode c i t), c.thetaBinaryBits⟩
  identityOrder : ∀ n, (runTrace c i n).map Delivery.clock = List.range n ∧
    ((runTrace c i n).map Delivery.clock).Nodup ∧
    (run c i n).counter1 = wrap c.counterBits
      (2 * (eventsSince (fun k => (i k).sync) (fun _ => true) n).length) ∧
    (run c i n).counter2 = wrap c.counterBits
      (2 * (eventsSince (reset2Spec c i) (enable2Spec c i) n).length)
  timing : (∀ t, (run c i t).mult1.third = lag 0 (product1Spec c i) 3 t ∧
    (run c i t).mult2.third = lag 0 (product2Spec c i) 3 t ∧
    (run c i t).selectDelay.third = lag false (enable2Spec c i) 3 t ∧
    (run c i t).productDelay.third = lag 0 (product1Spec c i) 6 t ∧
    (run c i t).counterDelay.third = lag 0 (counter1Spec c i) 3 t) ∧
    (∀ k, (traceAt c i (k + 6)).code =
    (if lowValue c ≤ product1Spec c i k then
      wrap c.thetaBits (upperValue c + product2Spec c i (k + 3)) else product1Spec c i k))
  controlsRestart : ∀ t, (run c i (t + 1)).held =
    (if (i t).sync then wrap c.inputBits (i t).theta else (run c i t).held) ∧
    (run c i (t + 1)).counter1 =
    (if (i t).sync then 0 else bump c.counterBits (run c i t).counter1) ∧
    (run c i (t + 1)).counter2 =
    (if (run c i t).counterDelay.third = 0 then 0
     else if lowValue c ≤ (run c i t).mult1.third then bump c.counterBits (run c i t).counter2
     else (run c i t).counter2) ∧
    (run c i (t + 1)).mult1 = (run c i t).mult1.push (quantize c (run c i t).held (run c i t).counter1) ∧
    (run c i (t + 1)).mult2 = (run c i t).mult2.push (quantize c (run c i t).held (run c i t).counter2)
  progress : ∀ n, (runTrace c i n).length = n ∧
    (runTrace c i (n + 1)).length = (runTrace c i n).length + 1

/- No StepContract, refinement hypothesis, external solver, oracle, or
productive-input assumption is hidden here: all Config values and histories
are quantified. Source correspondence to the chosen primitives is separate. -/
theorem full_contract (c : Config) (i : Nat → Input) : FullContract c i := by
  exact ⟨values_state_contract c i, numerical_contract c i, identity_order_contract c i,
    ⟨timing_contract c i, settled_timing c i⟩, controls_restart_contract c i, progress_contract c i⟩

theorem reset_dominates_enable (c : Config) (s : State) (i : Input)
    (h : s.counterDelay.third = 0) : (step c s i).counter2 = 0 := by
  simp [step, combinational, h]

theorem disabled_counter_holds (c : Config) (s : State) (i : Input)
    (hr : s.counterDelay.third ≠ 0) (he : s.mult1.third < lowValue c) :
    (step c s i).counter2 = s.counter2 := by
  simp [step, combinational, hr, Nat.not_le.mpr he]

theorem sync_does_not_flush_pipelines (c : Config) (s : State) (i j : Input) :
    (step c s i).counterDelay = (step c s j).counterDelay ∧
    (step c s i).mult1 = (step c s j).mult1 ∧
    (step c s i).mult2 = (step c s j).mult2 ∧
    (step c s i).selectDelay = (step c s j).selectDelay ∧
    (step c s i).productDelay = (step c s j).productDelay := by
  simp [step]

theorem non_sync_ignores_theta (c : Config) (s : State) (a b : Nat) :
    step c s ⟨a, false⟩ = step c s ⟨b, false⟩ := by simp [step]

theorem consecutive_sync_captures_last (c : Config) (s : State) (a b : Nat) :
    (step c (step c s ⟨a, true⟩) ⟨b, true⟩).held = wrap c.inputBits b ∧
    (step c (step c s ⟨a, true⟩) ⟨b, true⟩).counter1 = 0 := by simp [step]

theorem width_one_counter_degeneracy (c : Config) (i : Nat → Input)
    (h : c.counterBits = 1) (t : Nat) : (run c i t).counter1 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, step, ih, bump, h, wrap, modulus, counterStep]

theorem width_zero_output_extension (c : Config) (i : Nat → Input)
    (h : c.thetaBits = 0) (t : Nat) : (traceAt c i t).code = 0 := by
  have hb := (numerical_contract c i t).1
  simp [h, modulus] at hb
  exact hb

theorem binary_point_step_invariant (c : Config) (bp : Int) (s : State) (i : Input) :
    step { c with thetaBinaryBits := bp } s i = step c s i := rfl

theorem binary_point_run_invariant (c : Config) (bp : Int) (i : Nat → Input) (t : Nat) :
    run { c with thetaBinaryBits := bp } i t = run c i t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, binary_point_step_invariant, ih]

theorem binary_point_preserves_bits (c : Config) (bp : Int) (i : Nat → Input) (t : Nat) :
    (traceAt { c with thetaBinaryBits := bp } i t).code = (traceAt c i t).code ∧
    (traceAt { c with thetaBinaryBits := bp } i t).binaryPoint = bp := by
  simp only [traceAt, binary_point_run_invariant]
  exact ⟨rfl, rfl⟩

def quietInput : Nat → Input := fun _ => ⟨0, false⟩

theorem every_configuration_productive (c : Config) (n : Nat) :
    FullContract c quietInput ∧ (runTrace c quietInput (n + 1)).length = n + 1 ∧
    ∀ t, (traceAt c quietInput t).code < modulus c.thetaBits :=
  ⟨full_contract c quietInput, delivery_length c quietInput (n + 1),
   fun t => (numerical_contract c quietInput t).1⟩

def witnessConfig : Config := ⟨4, 4, 0, 4, false, 0, 6, 10⟩
def capturedOne (t : Nat) : Input := ⟨1, decide (t = 0)⟩
def resyncTwo (t : Nat) : Input := ⟨if t = 8 then 2 else 1, decide (t = 0 ∨ t = 8)⟩

def productiveConfig (counterExtra thetaExtra inputExtra : Nat) (bp : Int) (upper : Nat) : Config :=
  ⟨counterExtra + 2, thetaExtra + 2, bp, inputExtra + 1, false, 0, 3, upper⟩

theorem modulus_succ_bound (n : Nat) : 1 < modulus (n + 1) := by
  have h := modulus_pos n
  simp only [modulus, Nat.pow_succ] at *
  omega

theorem modulus_two_bound (n : Nat) : 3 < modulus (n + 2) := by
  have h := modulus_pos n
  simp only [modulus, Nat.pow_succ] at *
  omega

/- A captured nonzero sample for every counter/phase width at least two,
every unsigned input width at least one, any output binary point, and any
resolved upper constant. This supplements the universal productive trace. -/
theorem parameterized_useful_operation (cb tb ib : Nat) (bp : Int) (upper : Nat) :
    (traceAt (productiveConfig cb tb ib bp upper) capturedOne 8).code = 2 := by
  let c := productiveConfig cb tb ib bp upper
  have hi : 1 < modulus c.inputBits := modulus_succ_bound ib
  have hc : 2 < modulus c.counterBits := by have h := modulus_two_bound cb; exact Nat.lt_trans (by decide) h
  have ht : 3 < modulus c.thetaBits := modulus_two_bound tb
  have hh : heldSpec c capturedOne 2 = 1 := by
    simp [heldSpec, lastCapture, capturedOne, wrap, Nat.mod_eq_of_lt hi]
  have hcount : counter1Spec c capturedOne 2 = 2 := by
    simp [counter1Spec, countCode, eventsSince, capturedOne, counterStep, wrap, Nat.mod_eq_of_lt hc]
  have hinput : inputInteger c 1 = 1 := by
    change (wrap c.inputBits 1 : Int) = 1
    rw [show wrap c.inputBits 1 = 1 from Nat.mod_eq_of_lt hi]
    rfl
  have hq : quantize c 1 2 = 2 := by
    unfold quantize
    rw [hinput]
    change (2 % (modulus c.thetaBits : Int)).toNat = 2
    have hti : (2 : Int) < (modulus c.thetaBits : Int) := by omega
    rw [Int.emod_eq_of_lt (by decide) hti]
    rfl
  have hp : product1Spec c capturedOne 2 = 2 := by simp [product1Spec, hh, hcount, hq]
  have hl : lowValue c = 3 := by
    simpa only [lowValue, productiveConfig, c, wrap] using Nat.mod_eq_of_lt ht
  have hs := settled_timing c capturedOne 2
  simpa [hl, hp, c] using hs

theorem nonzero_useful_operation :
    (traceAt witnessConfig capturedOne 8).code = 2 ∧
    (traceAt witnessConfig capturedOne 9).code = 4 ∧
    (traceAt witnessConfig capturedOne 12).code = 14 := by decide

/- A public counterexample to any claimed common theta epoch for both mux
branches. This preserves the actual current-register Mult2 connection. -/
theorem resync_epoch_counterexample :
    product1Spec witnessConfig capturedOne 6 = product1Spec witnessConfig resyncTwo 6 ∧
    lastCapture capturedOne 6 = some 0 ∧ lastCapture resyncTwo 6 = some 0 ∧
    lastCapture capturedOne 9 = some 0 ∧ lastCapture resyncTwo 9 = some 8 ∧
    (traceAt witnessConfig capturedOne 12).code = 14 ∧
    (traceAt witnessConfig resyncTwo 12).code = 2 := by decide

theorem threshold_equality_selects_upper :
    (combinational witnessConfig { initial with mult1 := ⟨0, 0, 6⟩ }).threshold = true := by decide

theorem signed_floor_and_wrap_witness :
    truncateToInteger (-1) 1 = -1 ∧
    quantize { witnessConfig with inputSigned := true, inputBinaryBits := 1 } 15 1 = 15 ∧
    signedInteger 4 14 = -2 ∧
    truncateToInteger 3 (-2) = 12 := by decide

theorem addition_wrap_witness :
    (output witnessConfig { initial with mult2 := ⟨0, 0, 10⟩, selectDelay := ⟨false, false, true⟩ }).code = 4 := by decide

theorem reset_enable_priority_witness :
    (step witnessConfig { initial with counter2 := 6, mult1 := ⟨0, 0, 7⟩ } ⟨0, false⟩).counter2 = 0 ∧
    (step witnessConfig { initial with counter2 := 6, counterDelay := ⟨0, 0, 2⟩, mult1 := ⟨0, 0, 7⟩ } ⟨0, false⟩).counter2 = 8 ∧
    (step witnessConfig { initial with counter2 := 6, counterDelay := ⟨0, 0, 2⟩, mult1 := ⟨0, 0, 5⟩ } ⟨0, false⟩).counter2 = 6 := by decide

/- These control states are reached from initial; the preceding unit-level
priority witness therefore is not the only evidence for reset/hold cases. -/
theorem reachable_reset_enable_witness :
    let c := { witnessConfig with lowConstant := 0 }
    let i := fun t => (⟨1, decide (t = 0 ∨ t = 5)⟩ : Input)
    (run c i 9).counter2 = 8 ∧
    (combinational c (run c i 9)).reset2 = true ∧
    (combinational c (run c i 9)).threshold = true ∧
    (run c i 10).counter2 = 0 ∧ bump c.counterBits (run c i 9).counter2 = 10 := by decide

theorem reachable_hold_witness :
    let i := fun t => (⟨2, decide (t = 0)⟩ : Input)
    (run witnessConfig i 8).counter2 = 4 ∧
    (combinational witnessConfig (run witnessConfig i 8)).reset2 = false ∧
    (combinational witnessConfig (run witnessConfig i 8)).threshold = false ∧
    (run witnessConfig i 9).counter2 = 4 := by decide

theorem reachable_counter_wrap_witness :
    (capturedOne 8).sync = false ∧ (capturedOne 9).sync = false ∧
    (run witnessConfig capturedOne 8).counter1 = 14 ∧
    (run witnessConfig capturedOne 9).counter1 = 0 ∧
    (run witnessConfig capturedOne 10).counter1 = 2 := by decide

theorem one_bit_phase_nonzero_witness :
    (traceAt ⟨3, 1, 0, 2, false, 1, 1, 0⟩ capturedOne 10).code = 1 ∧
    (traceAt ⟨3, 1, 0, 2, false, 1, 1, 0⟩ capturedOne 10).value.mantissa = -1 := by decide

theorem reachable_negative_fraction_witness :
    let c := { witnessConfig with inputSigned := true, inputBinaryBits := 2 }
    let i := fun t => (⟨15, decide (t = 0)⟩ : Input)
    (run c i 2).held = 15 ∧ (run c i 2).counter1 = 2 ∧
    (combinational c (run c i 2)).mul1Input = 15 ∧
    (run c i 5).mult1.third = 15 ∧ (traceAt c i 9).code = 9 := by decide

theorem startup_initial_three (c : Config) (i : Nat → Input) (t : Nat) (h : t < 3) :
    (traceAt c i t).code = 0 := by
  rw [output_refines_spec]
  have hs := lag_before false (enable2Spec c i) 3 t h
  have hp := lag_before 0 (product1Spec c i) 6 t (by omega)
  simp [publicSpec, publicCode, hs, hp]

/- CASPER-345. The shared MATLAB guard acts on the two callers, never
on SID 53 itself. Model its integer projection after type, shape, reality,
finiteness and integrality resolution (logical false/true give 0/1).
For positive integers through flintmax, a normalized binary fraction
of one half means exactly one set bit. -/
def halfFraction (n : Int) : Bool :=
  decide (2 ^ n.toNat.log2 = n.toNat)

def geometrySizes (lanes fft cycles : Int) : Bool :=
  decide (0 < lanes ∧ lanes ≤ 2 ^ 53 ∧ 0 < fft ∧ fft ≤ 2 ^ 53 ∧ 0 < cycles)

def cordicGeometry (lanes fft cycles stages : Int) : Bool :=
  geometrySizes lanes fft cycles && decide (0 < stages) &&
    decide (lanes = 2) && decide (4 ≤ fft) && halfFraction fft

def lutGeometry (lanes fft cycles : Int) : Bool :=
  geometrySizes lanes fft cycles && halfFraction fft && halfFraction lanes && decide (lanes < fft)

theorem halfFraction_iff (n : Int) :
    halfFraction n = true ↔ ∃ k : Nat, n.toNat = 2 ^ k := by
  simp only [halfFraction, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, h.symm⟩
  · rintro ⟨k, h⟩
    rw [h, Nat.log2_two_pow]

/- Keep the shared attribute bounds explicit even where a later guard
would independently rule out a lane count equal to flintmax. -/
theorem geometry_sizes_iff (lanes fft cycles : Int) :
    geometrySizes lanes fft cycles = true ↔
      0 < lanes ∧ lanes ≤ 9007199254740992 ∧ 0 < fft ∧ fft ≤ 9007199254740992 ∧ 0 < cycles := by
  simp only [geometrySizes, decide_eq_true_eq]
  rfl

theorem cordic_geometry_iff (lanes fft cycles stages : Int) :
    cordicGeometry lanes fft cycles stages = true ↔
      lanes = 2 ∧ 4 ≤ fft ∧ fft ≤ 2 ^ 53 ∧ 0 < cycles ∧ 0 < stages ∧
      ∃ k : Nat, fft.toNat = 2 ^ k := by
  simp only [cordicGeometry, geometrySizes, Bool.and_eq_true, decide_eq_true_eq, halfFraction_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨_, _, _, hm, hc⟩, hs⟩, hl⟩, hf⟩, hp⟩
    exact ⟨hl, hf, hm, hc, hs, hp⟩
  · rintro ⟨hl, hf, hm, hc, hs, hp⟩
    exact ⟨⟨⟨⟨⟨by omega, by omega, by omega, hm, hc⟩, hs⟩, hl⟩, hf⟩, hp⟩

/- The LUT caller builds its own counters. It does not instantiate SID 53. -/
theorem lut_geometry_iff (lanes fft cycles : Int) :
    lutGeometry lanes fft cycles = true ↔
      0 < lanes ∧ lanes < fft ∧ fft ≤ 2 ^ 53 ∧ 0 < cycles ∧
      (∃ j : Nat, lanes.toNat = 2 ^ j) ∧ (∃ k : Nat, fft.toNat = 2 ^ k) := by
  simp only [lutGeometry, geometrySizes, Bool.and_eq_true, decide_eq_true_eq, halfFraction_iff]
  constructor
  · rintro ⟨⟨⟨⟨hl, _, _, hm, hc⟩, hp⟩, hq⟩, hf⟩
    exact ⟨hl, hf, hm, hc, hq, hp⟩
  · rintro ⟨hl, hf, hm, hc, hq, hp⟩
    exact ⟨⟨⟨⟨hl, by omega, by omega, hm, hc⟩, hp⟩, hq⟩, hf⟩

theorem lut_samples_per_lane (lanes fft cycles : Int)
    (h : lutGeometry lanes fft cycles = true) :
    ∃ k : Nat, fft.toNat = lanes.toNat * 2 ^ (k + 1) := by
  obtain ⟨hl, hf, _, _, ⟨j, hj⟩, k, hk⟩ := (lut_geometry_iff _ _ _).mp h
  have hlt : 2 ^ j < (2 : Nat) ^ k := by omega
  have hpow : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp hlt
  refine ⟨k - j - 1, ?_⟩
  rw [hk, hj, ← Nat.pow_add, show j + (k - j - 1 + 1) = k by omega]

/- Project only the three fields passed to each CORDIC fine-delay child.
This assumes their num2str/edit round trip preserves the supplied integers. -/
def resolveCordicChild (lanes cycles stages : Int) (r : RawMask)
    (f : InputFormat) (low upper : Nat) : Option Config :=
  if cordicGeometry lanes r.fftLen cycles stages then resolveMask r f low upper else none

theorem cordic_child_iff (lanes cycles stages : Int) (r : RawMask)
    (f : InputFormat) (low upper : Nat) (c : Config) :
    resolveCordicChild lanes cycles stages r f low upper = some c ↔
      cordicGeometry lanes r.fftLen cycles stages = true ∧ resolveMask r f low upper = some c := by
  unfold resolveCordicChild
  split <;> simp_all

theorem nonpower_rejected (lanes cycles stages : Int) (r : RawMask)
    (f : InputFormat) (low upper : Nat) (h : ¬ ∃ k : Nat, r.fftLen.toNat = 2 ^ k) :
    cordicGeometry lanes r.fftLen cycles stages = false ∧
    lutGeometry lanes r.fftLen cycles = false ∧
    resolveCordicChild lanes cycles stages r f low upper = none := by
  have hc : cordicGeometry lanes r.fftLen cycles stages = false := by
    simp [← Bool.not_eq_true, cordic_geometry_iff, h]
  have hl : lutGeometry lanes r.fftLen cycles = false := by
    simp [← Bool.not_eq_true, lut_geometry_iff, h]
  exact ⟨hc, hl, by simp [resolveCordicChild, hc]⟩

theorem counter_bits_power (k : Nat) : counterBitsForLength (2 ^ k) = k := by
  cases k with
  | zero => decide
  | succ n =>
    have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hs : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ _ _
    have he : (2 ^ (n + 1) - 1).log2 = n :=
      (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
    rw [counterBitsForLength, ite_eq_right (by omega), he]

theorem cordic_counter_contract (lanes cycles stages : Int) (r : RawMask)
    (f : InputFormat) (low upper : Nat) (c : Config)
    (h : resolveCordicChild lanes cycles stages r f low upper = some c)
    (i : Nat → Input) (t : Nat) :
    lanes = 2 ∧ 2 ≤ c.counterBits ∧ modulus c.counterBits = r.fftLen.toNat ∧
    (run c i t).counter1 = (2 * (eventsSince (fun k => (i k).sync) (fun _ => true) t).length)
      % r.fftLen.toNat ∧
    (run c i t).counter2 = (2 * (eventsSince (reset2Spec c i) (enable2Spec c i) t).length)
      % r.fftLen.toNat ∧
    (run c i t).counter1 < r.fftLen.toNat ∧ (run c i t).counter2 < r.fftLen.toNat ∧
    FullContract c i := by
  obtain ⟨hg, hr⟩ := (cordic_child_iff _ _ _ _ _ _ _ _).mp h
  obtain ⟨hl, hf, _, _, _, k, hk⟩ := (cordic_geometry_iff _ _ _ _).mp hg
  have hb := (resolved_configuration_parameters _ _ _ _ _ hr).2.2.1
  rw [hk, counter_bits_power] at hb
  have hm : modulus c.counterBits = r.fftLen.toNat := by rw [modulus, hb, hk]
  have hmin : 2 ≤ c.counterBits := by
    by_cases h0 : k = 0
    · rw [h0] at hk
      omega
    by_cases h1 : k = 1
    · rw [h1] at hk
      omega
    omega
  refine ⟨hl, hmin, hm, ?_, ?_, ?_, ?_, full_contract c i⟩
  · rw [counter1_count_identity, wrap, hm]
  · rw [counter2_count_identity, wrap, hm]
  · rw [counter1_count_identity, ← hm]
    exact wrap_lt _ _
  · rw [counter2_count_identity, ← hm]
    exact wrap_lt _ _

/- A residual boundary of the unchanged standalone mask. The counter
modulus cannot equal a positive non-power-of-two length. -/
theorem standalone_geometry_gap (r : RawMask) (f : InputFormat) (low upper : Nat)
    (hf : 0 < r.fftLen) (ht : 0 < r.thetaBits)
    (hn : ¬ ∃ k : Nat, r.fftLen.toNat = 2 ^ k) :
    ∃ c, resolveMask r f low upper = some c ∧ modulus c.counterBits ≠ r.fftLen.toNat :=
  ⟨_, resolveMask_positive r f low upper hf ht, fun h => hn ⟨_, h.symm⟩⟩

theorem geometry_boundaries :
    cordicGeometry 2 1024 17 9 = true ∧ lutGeometry 2 512 12 = true ∧
    cordicGeometry 2 4 1 1 = true ∧ lutGeometry 1 2 1 = true ∧
    cordicGeometry 2 (2 ^ 53) 1 1 = true ∧ cordicGeometry 2 (2 ^ 54) 1 1 = false ∧
    cordicGeometry 2 5 17 9 = false ∧ lutGeometry 2 5 17 = false ∧
    cordicGeometry 4 8 1 1 = false ∧ lutGeometry 4 8 1 = true ∧
    cordicGeometry 2 2 1 1 = false ∧ lutGeometry 4 4 1 = false ∧ lutGeometry 3 8 1 = false ∧
    cordicGeometry 2 4 1 0 = false ∧ lutGeometry 2 4 0 = false ∧
    resolveCordicChild 2 17 9 ⟨1024, 20, 17⟩ ⟨8, false, 0⟩ 0 0 =
      some ⟨10, 20, 17, 8, false, 0, 0, 0⟩ := by decide

theorem startup_zero_fill :
    (traceAt witnessConfig capturedOne 0).code = 0 ∧
    (traceAt witnessConfig capturedOne 1).code = 0 ∧
    (traceAt witnessConfig capturedOne 2).code = 0 ∧
    (traceAt witnessConfig capturedOne 3).code = 0 ∧
    (traceAt witnessConfig capturedOne 4).code = 0 ∧
    (traceAt witnessConfig capturedOne 5).code = 0 := by decide

end Casper.Blocks.FineDelSubBlk

namespace Casper.Blocks.FineDelSubBlk
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  single (if c.inputSigned then signedTy c.inputBits c.inputBinaryBits
    else unsignedTy c.inputBits c.inputBinaryBits)

/-- Sync resets the counter. The phase output has no sync pin. -/
def outputs (c : Config) : Ports := noSync (single (signedTy c.thetaBits c.thetaBinaryBits))

variable (c : Config)

def encode (x : Stream (inputs c)) (t : Nat) : Input :=
  ⟨((x t).data ()).toNat, (x t).sync⟩

def decode (y : Output) : PortFrame (outputs c) :=
  ⟨fun _ => BitVec.ofNat c.thetaBits y.code, false⟩

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (traceAt c (encode c x) t)⟩

theorem spec : Spec (block c) (fun x t => decode c (publicSpec c (encode c x) t)) := by
  intro x
  funext t
  exact congrArg (decode c) ((full_contract c (encode c x)).valuesState t).2

end Simulink
end Casper.Blocks.FineDelSubBlk
