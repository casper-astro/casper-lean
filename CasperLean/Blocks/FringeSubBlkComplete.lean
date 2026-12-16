import CasperLean.Core.Ports
import CasperLean.Blocks.FringeSubBlkSource

namespace Casper.FringeSubBlk

theorem default_supported : Supported defaultConfig := by
  unfold Supported defaultConfig modulus
  decide

theorem configuration_coverage (c : Config) : c.thetaBits = 0 ∨ 0 < c.thetaBits := by omega

theorem modulus_positive (bits : Nat) : 0 < modulus bits := by
  induction bits with
  | zero => decide
  | succ bits ih =>
      simp only [modulus, Int.pow_succ] at *
      omega

@[simp] theorem word_zero (bits : Nat) : word bits 0 = 0 := by simp [word]

@[simp] theorem word_word (bits : Nat) (value : Int) :
    word bits (word bits value) = word bits value := by simp [word]

theorem word_increment (bits : Nat) (value : Int) :
    word bits (word bits value + 1) = word bits (value + 1) := by
  simp [word, Int.add_emod]

@[simp] theorem signed_zero (bits : Nat) : signed bits 0 = 0 := by
  simp [signed, modulus_positive]

@[simp] theorem signed_word (bits : Nat) (value : Int) :
    signed bits (word bits value) = signed bits value := by simp [signed]

theorem resetCounter_account (priority : Priority) (bits count : Nat) (reset enable : Bool) :
    resetCounter priority bits (word bits count) reset enable =
      word bits (countEvents priority count reset enable) := by
  cases priority <;> cases reset <;> cases enable <;>
    simp [resetCounter, countEvents, controlFires, word_increment, Int.natCast_add]

theorem loadCounter_account (priority : Priority) (bits clock : Nat) (ledger : Ledger)
    (payload : Int) (load enable : Bool) :
    loadCounter priority bits (word bits ledger.total) payload load enable =
      word bits (account ledger
        (if controlFires priority load enable then .load clock payload
         else if enable then .increment else .hold)).total := by
  cases priority <;> cases load <;> cases enable <;>
    simp [loadCounter, controlFires, account, Ledger.total, word_increment,
      Int.natCast_add, Int.add_assoc]

theorem initial_corresponds (c : Config) : Corresponds c initial emptyHistory := by
  constructor <;> simp [initial, emptyHistory, expectedPhase, emptyLedger, Ledger.total]

theorem equality_corresponds {c : Config} {state : State} {h : History}
    (rel : Corresponds c state h) : equality state = historyEquality c h := by
  simp [equality, historyEquality, rel.rate, rel.cycle]

theorem edge_corresponds {c : Config} {state : State} {h : History}
    (rel : Corresponds c state h) : rateEdge state = historyEdge c h := by
  simp [rateEdge, rising, historyEdge, equality_corresponds rel, rel.equalMemory]

theorem channelEnd_corresponds {c : Config} {state : State} {h : History}
    (rel : Corresponds c state h) : channelEnd c state = historyChannelEnd c h := by
  simp [channelEnd, historyChannelEnd, rel.channel]

theorem pulseActive_corresponds {c : Config} {state : State} {h : History}
    (rel : Corresponds c state h) : pulseActive c state = historyPulseActive c h := by
  simp [pulseActive, historyPulseActive, rel.pulse]

theorem phaseEnable_corresponds {c : Config} {state : State} {h : History}
    (rel : Corresponds c state h) (input : Input) :
    phaseEnable state input = historyPhaseEnable c h input := by
  simp [phaseEnable, historyPhaseEnable, rel.syncMemory, rel.qualifiedSync,
    edge_corresponds rel]

theorem step_corresponds {c : Config} (policies : Policies) (clock : Nat)
    {state : State} {h : History} (rel : Corresponds c state h) (input : Input) :
    Corresponds c (step c policies state input) (historyStep c policies clock h input) := by
  constructor
  · cases hs : input.sync <;>
      simp [step, historyStep, resetCounter, hs, rel.channel, word_increment, Int.natCast_add]
  · simpa [step, historyStep, rel.cycle, edge_corresponds rel, channelEnd_corresponds rel]
      using resetCounter_account policies.cycleReset c.cycleBits h.cycleEvents
        (input.sync || historyEdge c h) (historyChannelEnd c h)
  · simpa [step, historyStep, rel.pulse, rising, rel.enableMemory,
      pulseActive_corresponds rel]
      using resetCounter_account policies.pulseReset c.pulseBits h.pulseEvents
        (input.enTheta && !h.previousEnable) (historyPulseActive c h)
  · simp [step, historyStep, rel.rate]
  · exact equality_corresponds rel
  · rfl
  · simp [step, historyStep, pulseActive_corresponds rel]
  · rfl
  · change loadCounter policies.phaseLoad c.thetaBits state.phase input.theta
      state.loadDelay (phaseEnable state input) =
        word c.thetaBits (account h.ledger (historyAction c policies clock h input)).total
    rw [rel.phase, rel.qualifiedSync, phaseEnable_corresponds rel]
    exact loadCounter_account policies.phaseLoad c.thetaBits clock h.ledger input.theta
      h.previousQualifiedSync (historyPhaseEnable c h input)

/-- Every finite prefix, with no fairness, service, or desired-output premise. -/
theorem run_corresponds (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    Corresponds c (run c policies inputs t) (history c policies inputs t) := by
  induction t with
  | zero => exact initial_corresponds c
  | succ t ih => exact step_corresponds policies t ih (inputs t)

/-- The phase register is a last-load code plus the number of subsequent
increment events, reduced once modulo its width. -/
theorem phase_accounting (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    (run c policies inputs t).phase =
      word c.thetaBits (history c policies inputs t).ledger.total :=
  (run_corresponds c policies inputs t).phase

theorem output_latency (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    execute c policies inputs (t + 2) =
      ⟨signed c.thetaBits (run c policies inputs t).phase, c.thetaBits, c.thetaBinaryBits⟩ := rfl

theorem startup (c : Config) (policies : Policies) (inputs : Nat → Input) :
    execute c policies inputs 0 = ⟨0, c.thetaBits, c.thetaBinaryBits⟩ ∧
    execute c policies inputs 1 = ⟨0, c.thetaBits, c.thetaBinaryBits⟩ := by
  simp [execute, output, run, initial, step]

/-- Complete public-output refinement of the finite-register implementation
against unbounded event accounting and an independent clock-indexed delay. -/
theorem complete_contract (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    execute c policies inputs t = specification c policies inputs t := by
  cases t with
  | zero => simpa [specification] using (startup c policies inputs).1
  | succ t =>
    cases t with
    | zero => simpa [specification] using (startup c policies inputs).2
    | succ t =>
      rw [show t + 1 + 1 = t + 2 by omega, output_latency, phase_accounting]
      simp [specification, show ¬t + 2 < 2 by omega]

theorem public_metadata (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    (execute c policies inputs t).width = c.thetaBits ∧
    (execute c policies inputs t).binaryPoint = c.thetaBinaryBits := ⟨rfl, rfl⟩

/-- One phase sample is delivered every clock after exactly two clocks. -/
theorem delivery (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    ∃ delivered, delivered = t + 2 ∧
      (execute c policies inputs delivered).code =
        signed c.thetaBits (history c policies inputs t).ledger.total := by
  refine ⟨t + 2, rfl, ?_⟩
  rw [output_latency, phase_accounting]
  simp

/-- Sample-clock identities cannot be lost, duplicated, or reordered even when
distinct samples have equal payloads. This is index identity, not a valid port. -/
theorem sample_identity (t u : Nat) :
    (t + 2 = u + 2 ↔ t = u) ∧ (t + 2 < u + 2 ↔ t < u) := by omega

theorem prefix_consistency (c : Config) (policies : Policies) (a b : Nat → Input)
    (t : Nat) (same : ∀ k, k < t → a k = b k) :
    run c policies a t = run c policies b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [run]
      rw [ih (fun k hk => same k (by omega)), same t (by omega)]


theorem word_bounds (bits : Nat) (value : Int) :
    0 ≤ word bits value ∧ word bits value < modulus bits := by
  exact ⟨Int.emod_nonneg _ (by have := modulus_positive bits; omega),
    Int.emod_lt_of_pos _ (modulus_positive bits)⟩

theorem state_word_bounds (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    (0 ≤ (run c policies inputs t).channel ∧
      (run c policies inputs t).channel < modulus c.channelBits) ∧
    (0 ≤ (run c policies inputs t).cycle ∧
      (run c policies inputs t).cycle < modulus c.cycleBits) ∧
    (0 ≤ (run c policies inputs t).pulse ∧
      (run c policies inputs t).pulse < modulus c.pulseBits) ∧
    (0 ≤ (run c policies inputs t).phase ∧
      (run c policies inputs t).phase < modulus c.thetaBits) := by
  have rel := run_corresponds c policies inputs t
  rw [rel.channel, rel.cycle, rel.pulse, rel.phase]
  exact ⟨word_bounds _ _, word_bounds _ _, word_bounds _ _, word_bounds _ _⟩

theorem signed_preserves_word (bits : Nat) (value : Int) :
    word bits (signed bits value) = word bits value := by
  unfold signed
  split
  · simp
  · simp [word]

theorem signed_bounds (bits : Nat) (value : Int) :
    -modulus bits ≤ signed (bits + 1) value ∧
      signed (bits + 1) value < modulus bits := by
  have hw := word_bounds (bits + 1) value
  have hm := modulus_positive bits
  have hs : modulus (bits + 1) = 2 * modulus bits := by
    simp [modulus, Int.pow_succ, Int.mul_comm]
  unfold signed
  split <;> omega

theorem zero_width_word (value : Int) : word 0 value = 0 ∧ signed 0 value = 0 := by
  simp [word, modulus, signed]

theorem loadCounter_load (priority : Priority) (bits : Nat) (old payload : Int)
    (load enable : Bool) (h : controlFires priority load enable = true) :
    loadCounter priority bits old payload load enable = word bits payload := by
  cases priority <;> cases load <;> cases enable <;>
    simp_all [controlFires, loadCounter]

theorem loadCounter_increment (priority : Priority) (bits : Nat) (old payload : Int)
    (load enable : Bool) (hload : controlFires priority load enable = false)
    (henable : enable = true) :
    loadCounter priority bits old payload load enable = word bits (old + 1) := by
  cases priority <;> cases load <;> cases enable <;>
    simp_all [controlFires, loadCounter]

theorem loadCounter_hold (priority : Priority) (bits : Nat) (old payload : Int)
    (load enable : Bool) (hload : controlFires priority load enable = false)
    (henable : enable = false) :
    loadCounter priority bits old payload load enable = old := by
  cases priority <;> cases load <;> cases enable <;>
    simp_all [controlFires, loadCounter]

theorem load_delivery (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat)
    (hload : effectiveLoad policies (run c policies inputs t) (inputs t) = true) :
    (execute c policies inputs (t + 3)).code = signed c.thetaBits (inputs t).theta := by
  rw [show t + 3 = (t + 1) + 2 by omega, output_latency]
  change signed c.thetaBits (loadCounter policies.phaseLoad c.thetaBits
    (run c policies inputs t).phase (inputs t).theta
    (run c policies inputs t).loadDelay (phaseEnable (run c policies inputs t) (inputs t))) = _
  rw [loadCounter_load _ _ _ _ _ _ hload, signed_word]

theorem increment_delivery (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat)
    (hload : effectiveLoad policies (run c policies inputs t) (inputs t) = false)
    (henable : phaseEnable (run c policies inputs t) (inputs t) = true) :
    (execute c policies inputs (t + 3)).code =
      signed c.thetaBits ((run c policies inputs t).phase + 1) := by
  rw [show t + 3 = (t + 1) + 2 by omega, output_latency]
  change signed c.thetaBits (loadCounter policies.phaseLoad c.thetaBits
    (run c policies inputs t).phase (inputs t).theta
    (run c policies inputs t).loadDelay (phaseEnable (run c policies inputs t) (inputs t))) = _
  rw [loadCounter_increment _ _ _ _ _ _ hload henable, signed_word]

theorem phase_wrap (priority : Priority) (bits : Nat) (payload : Int) :
    loadCounter priority bits (modulus bits - 1) payload false true = 0 := by
  cases priority <;> simp [loadCounter, word]

theorem rate_latch (c : Config) (policies : Policies) (state : State) (input : Input) :
    (step c policies state input).rate = (if input.sync then input.rate else state.rate) := rfl

theorem sync_channel_reset (c : Config) (policies : Policies) (state : State) (input : Input)
    (hs : input.sync = true) : (step c policies state input).channel = 0 := by
  simp [step, resetCounter, hs]

theorem delay_no_flush (c : Config) (policies : Policies) (state : State) (input : Input) :
    (step c policies state input).delayOne = state.phase ∧
    (step c policies state input).delayTwo = state.delayOne := ⟨rfl, rfl⟩

theorem fractional_rate_never_matches (count : Int) :
    Rate.matches ⟨1, 1⟩ count = false := by
  simp [Rate.matches, Rate.denominator]
  omega

theorem large_rate_never_matches (bits : Nat) (count : Int)
    (bound : count < modulus bits) :
    Rate.matches ⟨modulus bits, 0⟩ count = false := by
  simp [Rate.matches, Rate.denominator]
  omega

theorem initial_edge : rateEdge initial = true := by decide

theorem pulse_initially_active (c : Config) (hp : pulseTargetWord c ≠ 0) :
    pulseActive c initial = true := by
  simp [pulseActive, initial]
  omega

theorem pulse_enable_first_locks (c : Config) (policies : Policies) (state : State)
    (input : Input) (policy : policies.pulseReset = .enableFirst)
    (stopped : state.pulse = pulseTargetWord c) :
    (step c policies state input).pulse = pulseTargetWord c := by
  simp [step, policy, pulseActive, stopped, resetCounter]

theorem pulse_control_first_restarts (c : Config) (policies : Policies) (state : State)
    (input : Input) (policy : policies.pulseReset = .controlFirst)
    (edge : rising input.enTheta state.previousEn = true) :
    (step c policies state input).pulse = 0 := by
  simp [step, policy, edge, resetCounter]

def nonzeroLiveInput : Nat → Input := fun _ => ⟨false, 0, false, ⟨1, 0⟩⟩

/-- A productive witness for every width, both pulse cases and all policies.
The initial equality edge can increment before any sync or rate capture. -/
theorem parameterized_progress_witness (c : Config) (policies : Policies) :
    (run c policies nonzeroLiveInput 1).phase = word c.thetaBits 1 ∧
    (execute c policies nonzeroLiveInput 3).code = signed c.thetaBits 1 := by
  cases hp : policies.phaseLoad <;>
    simp [run, step, nonzeroLiveInput, initial, phaseEnable, rateEdge, equality,
      rising, Rate.matches, Rate.denominator, Rate.nonzero, zeroRate, loadCounter,
      hp, execute, output]

def oneSyncInputs (payload : Int) : Nat → Input := fun t =>
  ⟨t == 0, if t == 1 then payload else 0, false, zeroRate⟩

/-- The load at clock1 uses clock1's payload, and appears at clock4. -/
theorem current_payload_witness (c : Config) (policies : Policies) (payload : Int)
    (hp : pulseTargetWord c ≠ 0) :
    (execute c policies (oneSyncInputs payload) 4).code = signed c.thetaBits payload := by
  apply load_delivery c policies (oneSyncInputs payload) 1
  cases hpolicy : policies.phaseLoad <;>
    simp [effectiveLoad, controlFires, run, step, initial, oneSyncInputs,
      phaseEnable, Rate.nonzero, zeroRate, pulseActive, hpolicy]
  all_goals omega

def smallConfig : Config := ⟨1, 1, 3, 0, 1, 2, 2⟩

def pulseRestartInputs : Nat → Input := fun t => ⟨false, 0, t == 2, zeroRate⟩

theorem reset_priority_witness :
    pulseActive smallConfig (run smallConfig ⟨.controlFirst, .controlFirst, .enableFirst⟩
      pulseRestartInputs 3) = true ∧
    pulseActive smallConfig (run smallConfig ⟨.controlFirst, .enableFirst, .enableFirst⟩
      pulseRestartInputs 3) = false := by decide

theorem held_high_is_not_retriggered :
    pulseActive smallConfig (run smallConfig defaultPolicies
      (fun _ => ⟨false, 0, true, zeroRate⟩) 3) = false := by decide

/-- SID 73 has no initializer. The separate pulse_ext library mask supplies
5 only when its caller does not bind pulse_len. -/
def parentInitialization : Option String := none

def pulseMaskDefault : SourceMaskParameter := ⟨"pulse_len", "5"⟩

def pulseInitialization : String := "bits = ceil(log2(pulse_len+1));"

def pulseLengthBinding (period : Option String) : String :=
  period.getD pulseMaskDefault.defaultValue

theorem parent_and_pulse_masks :
    parentInitialization = none ∧
    pulseMaskDefault = ⟨"pulse_len", "5"⟩ ∧
    pulseInitialization = "bits = ceil(log2(pulse_len+1));" ∧
    pulseLengthBinding none = "5" ∧
    sourceParameter "242" "pulse_len" = some "sync_period" ∧
    pulseLengthBinding ((sourceMaskParameters.find? (fun p => p.name == "sync_period")).map
      SourceMaskParameter.defaultValue) = "27" ∧
    defaultConfig.pulseTarget = 27 ∧ defaultConfig.pulseBits = 5 := by decide

theorem pulse_child_binding (period : String) :
    pulseLengthBinding (some period) = period := rfl

/-! CASPER-345. On the argument domain of the shared guard, zero represents
a failed positive-scalar test. Logical true and false enter as one and zero.
The two-output log2 test is exact on the bounded positive integers. -/

def binaryMantissaHalf (n : Nat) : Bool := 2 ^ n.log2 == n

/-- Some stages selects the CORDIC call. The other call has no stages argument. -/
def validateGeometry (lanes fft cycles : Nat) (stages : Option Nat) : Bool :=
  0 < lanes && lanes ≤ 2^53 && 0 < fft && fft ≤ 2^53 && 0 < cycles &&
  match stages with
  | some s => 0 < s && lanes == 2 && 4 ≤ fft && binaryMantissaHalf fft
  | none => binaryMantissaHalf fft && binaryMantissaHalf lanes && lanes < fft

/-- Class and shape checks before double conversion. The acceptance test
only uses positivity of cycles and stages after attribute validation. -/
def geometryScalar : MaskValue → Nat
  | .matrix cls 1 1 [.finite x] =>
    if ["logical", "double", "single", "int8", "uint8", "int16", "uint16",
        "int32", "uint32", "int64", "uint64"].contains cls && x.den == 1
    then x.num.toNat else 0
  | _ => 0

def validateMaskGeometry (lanes fft cycles : MaskValue) (stages : Option MaskValue) : Bool :=
  validateGeometry (geometryScalar lanes) (geometryScalar fft) (geometryScalar cycles)
    (stages.map geometryScalar)

theorem geometry_scalar_exact (cls : String) (x : Rat) :
    0 < geometryScalar (.matrix cls 1 1 [.finite x]) ↔
      cls ∈ ["logical", "double", "single", "int8", "uint8", "int16", "uint16",
        "int32", "uint32", "int64", "uint64"] ∧ x.den = 1 ∧ 0 < x.num := by
  simp only [geometryScalar, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq]
  split
  · rename_i h
    simp only [h.1, h.2, true_and]
    omega
  · rename_i h
    simp only [Nat.lt_irrefl, false_iff]
    exact fun g => h ⟨g.1, g.2.1⟩

theorem mask_geometry_examples :
    let two := maskScalar "uint8" 2
    let one := maskScalar "logical" 1
    let guard := fun f => validateMaskGeometry two f one (some one)
    guard (maskScalar "uint16" 6) = false ∧ guard (maskScalar "uint16" 8) = true ∧
    guard (.matrix "double" 1 1 [.finite ⟨9, 2, by decide, by decide⟩]) = false ∧
    validateMaskGeometry two (maskScalar "double" 8)
      (.matrix "double" 1 1 [.finite ⟨9, 2, by decide, by decide⟩]) (some one) = false ∧
    guard (.matrix "single" 1 1 [.finite (-8)]) = false ∧
    guard (.matrix "double" 1 1 [.nan]) = false ∧
    guard (.matrix "double" 1 1 [.posInf]) = false ∧
    guard (.matrix "uint8" 1 2 [.finite 4, .finite 4]) = false ∧
    guard (maskText "@") = false ∧
    validateMaskGeometry one (maskScalar "double" 2) one none = true := by decide

theorem mantissa_half_iff (n : Nat) :
    binaryMantissaHalf n = true ↔ ∃ k : Nat, n = 2^k := by
  simp only [binaryMantissaHalf, beq_iff_eq]
  constructor
  · intro h
    exact ⟨_, h.symm⟩
  · rintro ⟨k, rfl⟩
    rw [Nat.log2_two_pow]

/-- A specification in terms of powers and bounds, independent of log2. -/
theorem cordic_geometry_iff (lanes fft cycles stages : Nat) :
    validateGeometry lanes fft cycles (some stages) = true ↔
      lanes = 2 ∧ 0 < cycles ∧ 0 < stages ∧ 4 ≤ fft ∧ fft ≤ 9007199254740992 ∧
      ∃ k : Nat, fft = 2^k := by
  simp only [validateGeometry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    mantissa_half_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨_, _⟩, _⟩, hi⟩, hc⟩, ⟨⟨hs, hl⟩, lo⟩, hk⟩
    exact ⟨hl, hc, hs, lo, hi, hk⟩
  · rintro ⟨rfl, hc, hs, lo, hi, hk⟩
    exact ⟨⟨⟨⟨⟨by decide, by decide⟩, by omega⟩, hi⟩, hc⟩, ⟨⟨hs, rfl⟩, lo⟩, hk⟩

theorem positive_geometry_scalar_iff (v : MaskValue) :
    0 < geometryScalar v ↔
      ∃ (cls : String) (x : Rat), v = .matrix cls 1 1 [.finite x] ∧
        cls ∈ ["logical", "double", "single", "int8", "uint8", "int16", "uint16",
          "int32", "uint32", "int64", "uint64"] ∧ x.den = 1 ∧ 0 < x.num := by
  constructor
  · intro pos
    have h := pos
    unfold geometryScalar at h
    split at h
    · exact ⟨_, _, rfl, (geometry_scalar_exact _ _).mp pos⟩
    · exact (Nat.lt_irrefl _ h).elim
  · rintro ⟨cls, x, rfl, ok⟩
    exact (geometry_scalar_exact cls x).mpr ok

/-- At the mask interface all four inputs pass through scalar validation.
In particular a present stages argument must itself be admissible. -/
theorem mask_cordic_geometry_iff (lanes fft cycles stages : MaskValue) :
    validateMaskGeometry lanes fft cycles (some stages) = true ↔
      geometryScalar lanes = 2 ∧ 0 < geometryScalar cycles ∧ 0 < geometryScalar stages ∧
      4 ≤ geometryScalar fft ∧ geometryScalar fft ≤ 9007199254740992 ∧
      ∃ k : Nat, geometryScalar fft = 2^k := by
  exact cordic_geometry_iff _ _ _ (geometryScalar stages)

theorem invalid_cordic_stages (lanes fft cycles : MaskValue) (cls : String)
    (r c : Nat) (data : List MaskNumber) :
    validateMaskGeometry lanes fft cycles (some (maskScalar cls 0)) = false ∧
    validateMaskGeometry lanes fft cycles (some (.matrix cls 1 1 [.nan])) = false ∧
    validateMaskGeometry lanes fft cycles (some (.matrix "char" r c data)) = false := by
  have zero : geometryScalar (maskScalar cls 0) = 0 := by
    simp only [maskScalar, geometryScalar]
    split <;> rfl
  have char : geometryScalar (.matrix "char" r c data) = 0 := by
    unfold geometryScalar
    split
    · rename_i heq
      cases heq
      rfl
    · rfl
  have nan : geometryScalar (.matrix cls 1 1 [.nan]) = 0 := rfl
  have reject (s : MaskValue) (bad : geometryScalar s = 0) :
      validateMaskGeometry lanes fft cycles (some s) = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have pos := ((mask_cordic_geometry_iff _ _ _ _).mp ok).2.2.1
    omega
  exact ⟨reject _ zero, reject _ nan, reject _ char⟩

theorem programmable_geometry_iff (lanes fft cycles : Nat) :
    validateGeometry lanes fft cycles none = true ↔
      0 < cycles ∧ lanes < fft ∧ fft ≤ 9007199254740992 ∧
      (∃ j : Nat, lanes = 2^j) ∧ (∃ k : Nat, fft = 2^k) := by
  simp only [validateGeometry, Bool.and_eq_true, decide_eq_true_eq, mantissa_half_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨_, _⟩, _⟩, hi⟩, hc⟩, ⟨hk, hj⟩, lo⟩
    exact ⟨hc, lo, hi, hj, hk⟩
  · rintro ⟨hc, lo, hi, ⟨j, rfl⟩, ⟨k, rfl⟩⟩
    exact ⟨⟨⟨⟨⟨Nat.two_pow_pos _, Nat.le_trans (Nat.le_of_lt lo) hi⟩, Nat.two_pow_pos _⟩, hi⟩, hc⟩,
      ⟨⟨k, rfl⟩, ⟨j, rfl⟩⟩, lo⟩

/-- The guard precedes cache lookup. The standalone mask has no such call. -/
inductive GeometryAction where
  | reject | cached | instantiate | standalone
  deriving DecidableEq

def fringeAction (args : Option (Nat × Nat)) (fft cycles : Nat) (hit : Bool) : GeometryAction :=
  match args with
  | none => .standalone
  | some (lanes, stages) =>
    if !validateGeometry lanes fft cycles (some stages) then .reject
    else if hit then .cached else .instantiate

theorem geometry_before_cache (lanes fft cycles stages : Nat) (hit : Bool) :
    fringeAction (some (lanes, stages)) fft cycles hit =
      (if lanes = 2 ∧ 0 < cycles ∧ 0 < stages ∧ 4 ≤ fft ∧ fft ≤ 9007199254740992 ∧
          2 ^ fft.log2 = fft then
        if hit then .cached else .instantiate
       else .reject) := by
  unfold fringeAction
  have h := cordic_geometry_iff lanes fft cycles stages
  rw [← mantissa_half_iff, binaryMantissaHalf, beq_iff_eq] at h
  simp only [← h]
  cases validateGeometry lanes fft cycles (some stages) <;> rfl

theorem fft_six_guard (hit : Bool) :
    fringeAction (some (2, 9)) 6 17 hit = .reject ∧
    validateGeometry 2 6 17 none = false ∧
    fringeAction none 6 17 hit = .standalone := by cases hit <;> decide

theorem geometry_boundaries :
    fringeAction (some (2, 9)) 1024 17 false = .instantiate ∧
    fringeAction (some (2, 9)) 1024 17 true = .cached ∧
    validateGeometry 2 4 1 (some 1) = true ∧
    validateGeometry 2 (2^53) (2^54) (some (2^54)) = true ∧
    validateGeometry 2 (2^54) 1 (some 1) = false ∧
    validateGeometry 2 2 1 (some 1) = false ∧
    validateGeometry 4 8 1 (some 1) = false ∧
    validateGeometry 4 8 1 none = true ∧
    validateGeometry 3 8 1 none = false ∧
    validateGeometry 2 8 0 (some 9) = false ∧
    validateGeometry 2 8 1 (some 0) = false := by decide

/-- The actual child expressions now place the target at the last count
whenever the generating caller admits the resolved FFT. -/
theorem admitted_channel_geometry {raw : RawSignedFields} {c : Config}
    (resolution : ExactEvenMaskResolution raw c) (lanes stages : Nat)
    (ok : validateGeometry lanes raw.fftLen.toNat c.cycleBits (some stages) = true) :
    raw.fftLen.toNat / 2 = 2^c.channelBits ∧ c.channelTarget + 1 = 2^c.channelBits := by
  obtain ⟨_, _, _, _, _, k, hk⟩ :=
    (cordic_geometry_iff lanes raw.fftLen.toNat c.cycleBits stages).mp ok
  rw [resolution.fftLength, Int.toNat_natCast] at hk ⊢
  obtain ⟨_, hi, lo⟩ := resolution.channelLog
  rw [hk] at hi lo
  have upper := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hi
  have lower := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lo.resolve_left (by omega))
  have he : k = c.channelBits + 1 := by omega
  rw [he, Nat.pow_succ] at hk
  omega

/-- Exact event times for any input trace, measured since the most recent
sync. This uses the executable source graph, with no bounded clock horizon. -/
theorem admitted_fft_cadence {raw : RawSignedFields} {c : Config}
    (resolution : ExactEvenMaskResolution raw c) (lanes stages : Nat)
    (ok : validateGeometry lanes raw.fftLen.toNat c.cycleBits (some stages) = true)
    (p : Policies) (inputs : Nat → Input) (t : Nat) :
    channelEnd c (graphRun c p inputs t) = true ↔
      (history c p inputs t).channelClocks % (raw.fftLen.toNat / 2) + 1 =
        raw.fftLen.toNat / 2 := by
  obtain ⟨period, target⟩ := admitted_channel_geometry resolution lanes stages ok
  rw [graph_run_eq_run, channelEnd_corresponds (run_corresponds c p inputs t), period]
  unfold historyChannelEnd channelTargetWord word modulus
  have pow : (2 : Int) ^ c.channelBits = ↑((2 : Nat) ^ c.channelBits) :=
    (Int.natCast_pow 2 c.channelBits).symm
  rw [beq_iff_eq, pow, ← Int.natCast_emod, ← Int.natCast_emod,
    Nat.mod_eq_of_lt (exact_resolution_targets_fit resolution).1]
  omega

/-- Ghost pipeline used solely to prove origin identity. It is not an added
physical port or validity signal and does not affect any register or output. -/
structure TaggedDelay where
  one : Option (Nat × Int)
  two : Option (Nat × Int)
  deriving DecidableEq, Repr

def taggedRun (c : Config) (policies : Policies) (inputs : Nat → Input) : Nat → TaggedDelay
  | 0 => ⟨none, none⟩
  | t + 1 => ⟨some (t, (run c policies inputs t).phase), (taggedRun c policies inputs t).one⟩

def eraseTag (sample : Option (Nat × Int)) : Int := sample.map Prod.snd |>.getD 0

theorem tag_erasure (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    eraseTag (taggedRun c policies inputs t).one = (run c policies inputs t).delayOne ∧
    eraseTag (taggedRun c policies inputs t).two = (run c policies inputs t).delayTwo := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih => exact ⟨rfl, ih.1⟩

theorem tagged_delivery (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    (taggedRun c policies inputs (t + 2)).two =
      some (t, word c.thetaBits (history c policies inputs t).ledger.total) := by
  change some (t, (run c policies inputs t).phase) = _
  rw [phase_accounting]

theorem exact_sample_origin (c : Config) (policies : Policies) (inputs : Nat → Input)
    (delivered origin : Nat) (code : Int)
    (tag : (taggedRun c policies inputs delivered).two = some (origin, code)) :
    delivered = origin + 2 ∧
    (execute c policies inputs delivered).code = signed c.thetaBits code := by
  cases delivered with
  | zero => simp [taggedRun] at tag
  | succ n => cases n with
    | zero => simp [taggedRun] at tag
    | succ n =>
      have ht : some (n, (run c policies inputs n).phase) = some (origin, code) := tag
      have he : n = origin ∧ (run c policies inputs n).phase = code := by simpa using ht
      constructor
      · omega
      · rw [output_latency, he.2]

/-! Event identities derived from the independent history, with no additions
to the physical State. -/

def loadAt (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) : Bool :=
  historyLoad c policies (history c policies inputs t) (inputs t)

def actionAt (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) : Action :=
  historyAction c policies t (history c policies inputs t) (inputs t)

def NoLoadsAfter (loads : Nat → Bool) (k t : Nat) : Prop :=
  ∀ j, k < j → j < t → loads j = false

def LastLoadBefore (c : Config) (policies : Policies) (inputs : Nat → Input)
    (t k : Nat) : Prop :=
  k < t ∧ loadAt c policies inputs k = true ∧ NoLoadsAfter (loadAt c policies inputs) k t

def LoadOrigin (c : Config) (policies : Policies) (inputs : Nat → Input)
    (t : Nat) (ledger : Ledger) : Prop :=
  match ledger.loadClock with
  | none => ledger.seed = 0 ∧ ∀ k, k < t → loadAt c policies inputs k = false
  | some k => ledger.seed = (inputs k).theta ∧ LastLoadBefore c policies inputs t k

theorem noLoadsAfter_succ (loads : Nat → Bool) (k t : Nat) :
    NoLoadsAfter loads k (t + 1) ↔
      NoLoadsAfter loads k t ∧ (k < t → loads t = false) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hkj hjt
      exact h j hkj (by omega)
    · intro hkt
      exact h t hkt (by omega)
  · rintro ⟨before, atClock⟩ j hkj hjt
    by_cases hj : j < t
    · exact before j hkj hj
    · have heq : j = t := by omega
      subst j
      exact atClock hkj

theorem loadOrigin_advance {c : Config} {policies : Policies} {inputs : Nat → Input}
    {t : Nat} {ledger : Ledger} (h : LoadOrigin c policies inputs t ledger)
    (noLoad : loadAt c policies inputs t = false) :
    LoadOrigin c policies inputs (t + 1) ledger := by
  cases hclock : ledger.loadClock with
  | none =>
      simp only [LoadOrigin, hclock] at h ⊢
      refine ⟨h.1, ?_⟩
      intro k hkt
      by_cases hk : k < t
      · exact h.2 k hk
      · have heq : k = t := by omega
        subst k
        exact noLoad
  | some k =>
      simp only [LoadOrigin, hclock] at h ⊢
      refine ⟨h.1, ?_⟩
      rcases h.2 with ⟨hkt, occurred, later⟩
      refine ⟨by omega, occurred, ?_⟩
      exact (noLoadsAfter_succ _ k t).mpr ⟨later, fun _ => noLoad⟩

theorem history_ledger_succ (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    (history c policies inputs (t + 1)).ledger =
      account (history c policies inputs t).ledger (actionAt c policies inputs t) := rfl

theorem history_load_origin (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    LoadOrigin c policies inputs t (history c policies inputs t).ledger := by
  induction t with
  | zero => simp [LoadOrigin, history, emptyHistory, emptyLedger]
  | succ t ih =>
      cases hl : loadAt c policies inputs t with
      | true =>
          have hl' : historyLoad c policies (history c policies inputs t) (inputs t) = true := hl
          have ha : actionAt c policies inputs t = .load t (inputs t).theta := by
            simp [actionAt, historyAction, hl']
          rw [history_ledger_succ, ha]
          change (inputs t).theta = (inputs t).theta ∧ LastLoadBefore c policies inputs (t + 1) t
          refine ⟨rfl, by omega, hl, ?_⟩
          intro j htj hjt
          omega
      | false =>
          have hl' : historyLoad c policies (history c policies inputs t) (inputs t) = false := hl
          have advanced := loadOrigin_advance ih hl
          cases he : historyPhaseEnable c (history c policies inputs t) (inputs t) <;>
            simpa [history_ledger_succ, actionAt, historyAction, hl', he, account, LoadOrigin]
              using advanced

/-- The stored source clock is exactly the last effective load, not merely
some earlier event with an equal payload. -/
theorem last_load_exact (c : Config) (policies : Policies) (inputs : Nat → Input) (t k : Nat) :
    (history c policies inputs t).ledger.loadClock = some k ↔
      LastLoadBefore c policies inputs t k := by
  have origin := history_load_origin c policies inputs t
  cases hclock : (history c policies inputs t).ledger.loadClock with
  | none =>
      simp only [LoadOrigin, hclock] at origin
      constructor
      · intro impossible
        simp at impossible
      · rintro ⟨hkt, occurred, _⟩
        have absent := origin.2 k hkt
        rw [occurred] at absent
        contradiction
  | some j =>
      simp only [LoadOrigin, hclock] at origin
      constructor
      · intro equal
        have hjk : j = k := by simpa [hclock] using equal
        simpa [hjk] using origin.2
      · rintro ⟨hkt, occurred, later⟩
        rcases origin.2 with ⟨hjt, originOccurs, originLater⟩
        have hjk : j = k := by
          by_cases hjk : j < k
          · have absent := originLater k hjk hkt
            rw [occurred] at absent
            contradiction
          · by_cases hkj : k < j
            · have absent := later j hkj hjt
              rw [originOccurs] at absent
              contradiction
            · omega
        simp [hjk]

theorem last_load_payload (c : Config) (policies : Policies) (inputs : Nat → Input)
    (t k : Nat) (source : (history c policies inputs t).ledger.loadClock = some k) :
    (history c policies inputs t).ledger.seed = (inputs k).theta := by
  have origin := history_load_origin c policies inputs t
  simp only [LoadOrigin, source] at origin
  exact origin.1

/-- All effective increment clocks since the last load, in chronological order.
A load starts a new accounting segment; it does not masquerade as an increment. -/
def contributingClocks (c : Config) (policies : Policies) (inputs : Nat → Input) : Nat → List Nat
  | 0 => []
  | t + 1 =>
      match actionAt c policies inputs t with
      | .load _ _ => []
      | .increment => contributingClocks c policies inputs t ++ [t]
      | .hold => contributingClocks c policies inputs t

theorem contributingClocks_length (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    (contributingClocks c policies inputs t).length = (history c policies inputs t).ledger.increments := by
  induction t with
  | zero => rfl
  | succ t ih =>
      cases ha : actionAt c policies inputs t <;>
        simp [contributingClocks, history_ledger_succ, ha, account, ih]

theorem increasing_snoc {clocks : List Nat} {t : Nat}
    (ordered : clocks.Pairwise (fun a b => a < b))
    (bounded : ∀ k, k ∈ clocks → k < t) :
    (clocks ++ [t]).Pairwise (fun a b => a < b) := by
  induction clocks with
  | nil => simp
  | cons k clocks ih =>
      simp only [List.cons_append, List.pairwise_cons] at ordered ⊢
      refine ⟨?_, ih ordered.2 ?_⟩
      · intro j member
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with old | fresh
        · exact ordered.1 j old
        · subst j
          exact bounded k (by simp)
      · intro j member
        exact bounded j (by simp [member])

theorem contributingClocks_bounded_ordered (c : Config) (policies : Policies)
    (inputs : Nat → Input) (t : Nat) :
    (∀ k, k ∈ contributingClocks c policies inputs t → k < t) ∧
    (contributingClocks c policies inputs t).Pairwise (fun a b => a < b) := by
  induction t with
  | zero => simp [contributingClocks]
  | succ t ih =>
      cases ha : actionAt c policies inputs t with
      | load clock payload => simp [contributingClocks, ha]
      | increment =>
          simp only [contributingClocks, ha]
          refine ⟨?_, increasing_snoc ih.2 ih.1⟩
          intro k member
          simp only [List.mem_append, List.mem_singleton] at member
          rcases member with old | fresh
          · have bound := ih.1 k old
            omega
          · omega
      | hold =>
          simp only [contributingClocks, ha]
          refine ⟨?_, ih.2⟩
          intro k member
          have bound := ih.1 k member
          omega

theorem increasing_nodup {clocks : List Nat}
    (ordered : clocks.Pairwise (fun a b => a < b)) : clocks.Nodup := by
  induction clocks with
  | nil => simp
  | cons k clocks ih =>
      simp only [List.pairwise_cons] at ordered
      apply List.nodup_cons.mpr
      refine ⟨?_, ih ordered.2⟩
      intro member
      have absurd := ordered.1 k member
      omega

theorem contributingClocks_nodup (c : Config) (policies : Policies)
    (inputs : Nat → Input) (t : Nat) :
    (contributingClocks c policies inputs t).Nodup :=
  increasing_nodup (contributingClocks_bounded_ordered c policies inputs t).2

theorem contributingClocks_action (c : Config) (policies : Policies) (inputs : Nat → Input)
    (t k : Nat) (member : k ∈ contributingClocks c policies inputs t) :
    actionAt c policies inputs k = .increment := by
  induction t with
  | zero => simp [contributingClocks] at member
  | succ t ih =>
      cases ha : actionAt c policies inputs t with
      | load clock payload => simp [contributingClocks, ha] at member
      | increment =>
          simp only [contributingClocks, ha, List.mem_append, List.mem_singleton] at member
          rcases member with old | fresh
          · exact ih old
          · simpa [fresh] using ha
      | hold =>
          simp only [contributingClocks, ha] at member
          exact ih member

theorem phase_clock_accounting (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    (run c policies inputs t).phase = word c.thetaBits
      ((history c policies inputs t).ledger.seed + (contributingClocks c policies inputs t).length) := by
  rw [phase_accounting, contributingClocks_length]
  rfl

theorem loadDelay_implies_syncDelay (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat)
    (loaded : (run c policies inputs t).loadDelay = true) :
    (run c policies inputs t).syncDelay = true := by
  cases t with
  | zero => simp [run, initial] at loaded
  | succ t =>
      change (inputs t).sync && pulseActive c (run c policies inputs t) = true at loaded
      change (inputs t).sync = true
      cases hs : (inputs t).sync <;> simp_all

theorem effectiveLoad_corresponds {c : Config} (policies : Policies) {state : State} {h : History}
    (rel : Corresponds c state h) (input : Input) :
    effectiveLoad policies state input = historyLoad c policies h input := by
  simp [effectiveLoad, historyLoad, rel.qualifiedSync, phaseEnable_corresponds rel]

/-- The parent wiring guarantees enable whenever load is asserted, making
the phase-load priority choice observationally redundant on reachable states. -/
theorem effectiveLoad_reachable (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    effectiveLoad policies (run c policies inputs t) (inputs t) =
      (run c policies inputs t).loadDelay := by
  cases hd : (run c policies inputs t).loadDelay with
  | false =>
      cases hp : policies.phaseLoad <;> simp [effectiveLoad, controlFires, hp, hd]
  | true =>
      have hs := loadDelay_implies_syncDelay c policies inputs t hd
      have he : phaseEnable (run c policies inputs t) (inputs t) = true := by
        simp [phaseEnable, hd, hs]
      cases hp : policies.phaseLoad <;> simp [effectiveLoad, controlFires, hp, hd, he]

theorem loadAt_reachable (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    loadAt c policies inputs t = (run c policies inputs t).loadDelay := by
  rw [loadAt, ← effectiveLoad_corresponds policies (run_corresponds c policies inputs t)]
  exact effectiveLoad_reachable c policies inputs t

theorem loadAt_clock (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    loadAt c policies inputs (t + 1) =
      ((inputs t).sync && pulseActive c (run c policies inputs t)) := by
  rw [loadAt_reachable]
  rfl

/-- Executing the source node/port/wire interpreter satisfies the independent
public contract. Vendor execution and Netlist.run are not premises or claims. -/
theorem source_graph_contract (c : Config) (policies : Policies)
    (inputs : Nat → Input) (t : Nat) :
    graphOutput c (graphRun c policies inputs t) (inputs t) =
      specification c policies inputs t := by
  rw [graph_run_eq_run, graph_output_eq_output]
  exact complete_contract c policies inputs t



def countingInputs (c : Config) : Nat → Input := fun t =>
  ⟨true, word c.thetaBits (t + 1), false, ⟨1, 0⟩⟩

theorem counting_input_enable (c : Config) (policies : Policies) (t : Nat) :
    phaseEnable (run c policies (countingInputs c) t) (countingInputs c t) = true := by
  cases t with
  | zero =>
      simp [phaseEnable, run, initial, countingInputs, Rate.nonzero, rateEdge,
        rising, equality, Rate.matches, Rate.denominator, zeroRate]
  | succ t =>
      simp [phaseEnable, run, step, countingInputs, Rate.nonzero]

/-- Constructive productive histories for every resolved configuration and
priority combination, including zero pulse length and every positive width. -/
theorem unbounded_progress_phase (c : Config) (policies : Policies) (t : Nat) :
    (run c policies (countingInputs c) t).phase = word c.thetaBits t := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
      change loadCounter policies.phaseLoad c.thetaBits
        (run c policies (countingInputs c) t).phase (countingInputs c t).theta
        (run c policies (countingInputs c) t).loadDelay
        (phaseEnable (run c policies (countingInputs c) t) (countingInputs c t)) = _
      rw [counting_input_enable, ih]
      cases policies.phaseLoad <;>
        cases (run c policies (countingInputs c) t).loadDelay <;>
        simp [countingInputs, loadCounter, word_increment, Int.natCast_add]

theorem unbounded_progress_output (c : Config) (policies : Policies) (t : Nat) :
    (execute c policies (countingInputs c) (t + 2)).code = signed c.thetaBits t := by
  rw [output_latency, unbounded_progress_phase]
  simp

theorem counting_inputs_legal_codes (c : Config) (t : Nat) :
    0 ≤ (countingInputs c t).theta ∧ (countingInputs c t).theta < modulus c.thetaBits :=
  word_bounds _ _

theorem load_priority_independent (p q : Priority) (bits : Nat) (old payload : Int)
    (load enable : Bool) (serviced : load = true → enable = true) :
    loadCounter p bits old payload load enable = loadCounter q bits old payload load enable := by
  cases p <;> cases q <;> cases load <;> cases enable <;> simp_all [loadCounter]

theorem phase_policy_independent (c : Config) (p q : Policies) (inputs : Nat → Input)
    (cycle : p.cycleReset = q.cycleReset) (pulse : p.pulseReset = q.pulseReset) (t : Nat) :
    run c p inputs t = run c q inputs t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [run]
      rw [← ih]
      have serviced : (run c p inputs t).loadDelay = true →
          phaseEnable (run c p inputs t) (inputs t) = true := by
        intro loaded
        have sync := loadDelay_implies_syncDelay c p inputs t loaded
        simp [phaseEnable, loaded, sync]
      simp only [step, cycle, pulse]
      rw [load_priority_independent p.phaseLoad q.phaseLoad _ _ _ _ _ serviced]

/-- Exact fixed-point decoding as an integer numerator and positive power-of-two
denominator; negative binary points are preserved rather than truncated. -/
def numericValue (out : Output) : Int × Int :=
  if out.binaryPoint < 0 then (out.code * modulus out.binaryPoint.natAbs, 1)
  else (out.code, modulus out.binaryPoint.toNat)

theorem exact_fixedpoint_value (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) :
    numericValue (execute c policies inputs (t + 2)) =
      if c.thetaBinaryBits < 0 then
        (signed c.thetaBits (history c policies inputs t).ledger.total *
          modulus c.thetaBinaryBits.natAbs, 1)
      else (signed c.thetaBits (history c policies inputs t).ledger.total,
        modulus c.thetaBinaryBits.toNat) := by
  rw [output_latency, phase_accounting]
  simp [numericValue]

theorem numeric_denominator_positive (out : Output) : 0 < (numericValue out).2 := by
  unfold numericValue
  split
  · simp
  · exact modulus_positive _



/-- Input/history-side service: a sync while the independent pulse qualifier
is active causes the next clock's current theta payload to reach the output.
The premise contains neither an implementation output nor an output oracle. -/
theorem qualified_sync_delivery (c : Config) (policies : Policies)
    (inputs : Nat → Input) (t : Nat)
    (sync : (inputs t).sync = true)
    (active : historyPulseActive c (history c policies inputs t) = true) :
    (execute c policies inputs (t + 4)).code =
      signed c.thetaBits (inputs (t + 1)).theta := by
  have served : effectiveLoad policies (run c policies inputs (t + 1))
      (inputs (t + 1)) = true := by
    rw [effectiveLoad_reachable]
    change (inputs t).sync && pulseActive c (run c policies inputs t) = true
    rw [sync, pulseActive_corresponds (run_corresponds c policies inputs t), active]
    rfl
  simpa [Nat.add_assoc] using load_delivery c policies inputs (t + 1) served


/-! Degenerate-service boundary.
These hypotheses constrain only the resolved configuration and live inputs.
The input history may otherwise assert sync/enTheta arbitrarily and change
theta at every clock. No correctness or implementation-state premise occurs.
-/

/-- A pulse target congruent to zero starts stopped and can only reset to zero.
With a zero live rate the mux selects that never-asserted load control, so no
phase increment or load is possible, independently of all three priorities. -/
theorem zero_live_zero_pulse_invariant (c : Config) (policies : Policies)
    (inputs : Nat → Input) (targetZero : pulseTargetWord c = 0)
    (liveZero : ∀ k, (inputs k).rate.nonzero = false) (t : Nat) :
    (run c policies inputs t).pulse = 0 ∧
    (run c policies inputs t).loadDelay = false ∧
    (run c policies inputs t).phase = 0 := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
      rcases ih with ⟨pulseZero, loadFalse, phaseZero⟩
      have inactive : pulseActive c (run c policies inputs t) = false := by
        simp [pulseActive, pulseZero, targetZero]
      have disabled : phaseEnable (run c policies inputs t) (inputs t) = false := by
        simp [phaseEnable, liveZero t, loadFalse]
      refine ⟨?_, ?_, ?_⟩
      · change resetCounter policies.pulseReset c.pulseBits
          (run c policies inputs t).pulse
          (rising (inputs t).enTheta (run c policies inputs t).previousEn)
          (pulseActive c (run c policies inputs t)) = 0
        rw [pulseZero, inactive]
        cases policies.pulseReset <;> simp [resetCounter]
      · change ((inputs t).sync && pulseActive c (run c policies inputs t)) = false
        simp [inactive]
      · change loadCounter policies.phaseLoad c.thetaBits
          (run c policies inputs t).phase (inputs t).theta
          (run c policies inputs t).loadDelay
          (phaseEnable (run c policies inputs t) (inputs t)) = 0
        rw [phaseZero, loadFalse, disabled]
        cases policies.phaseLoad <;> simp [loadCounter]

/-- The zero-live-rate/zero-pulse-target class is a nonproductive phase class.
The always-present public output still delivers its specified zero value at
every clock, including startup. This is not an assumed output relation. -/
theorem zero_live_zero_pulse_output (c : Config) (policies : Policies)
    (inputs : Nat → Input) (targetZero : pulseTargetWord c = 0)
    (liveZero : ∀ k, (inputs k).rate.nonzero = false) (t : Nat) :
    execute c policies inputs t = ⟨0, c.thetaBits, c.thetaBinaryBits⟩ := by
  cases t with
  | zero => exact (startup c policies inputs).1
  | succ t =>
      cases t with
      | zero => exact (startup c policies inputs).2
      | succ t =>
          rw [show t + 1 + 1 = t + 2 by omega, output_latency]
          rw [(zero_live_zero_pulse_invariant c policies inputs targetZero liveZero t).2.2]
          simp



theorem actionAt_load_flag (c : Config) (policies : Policies)
    (inputs : Nat → Input) (t : Nat) :
    loadAt c policies inputs t =
      match actionAt c policies inputs t with
      | .load _ _ => true
      | .increment => false
      | .hold => false := by
  unfold loadAt actionAt historyAction
  cases historyLoad c policies (history c policies inputs t) (inputs t) <;>
    cases historyPhaseEnable c (history c policies inputs t) (inputs t) <;>
    simp

/-- Exact membership, including the converse: no increment since the last
load is omitted from the contributing sequence. This is independent of any
equality or distinctness assumption on numerical payloads. -/
theorem contributingClocks_exact (c : Config) (policies : Policies)
    (inputs : Nat → Input) (t k : Nat) :
    k ∈ contributingClocks c policies inputs t ↔
      k < t ∧ actionAt c policies inputs k = .increment ∧
        NoLoadsAfter (loadAt c policies inputs) k t := by
  induction t generalizing k with
  | zero => simp [contributingClocks]
  | succ t ih =>
      have flag := actionAt_load_flag c policies inputs t
      cases ha : actionAt c policies inputs t with
      | load clock payload =>
          have hl : loadAt c policies inputs t = true := by simpa [ha] using flag
          constructor
          · intro member
            simp [contributingClocks, ha] at member
          · rintro ⟨hkt, increment, later⟩
            by_cases hk : k < t
            · have absent := later t hk (by omega)
              rw [hl] at absent
              contradiction
            · have heq : k = t := by omega
              subst k
              rw [ha] at increment
              contradiction
      | increment =>
          have hl : loadAt c policies inputs t = false := by simpa [ha] using flag
          simp only [contributingClocks, ha, List.mem_append, List.mem_singleton]
          constructor
          · intro member
            rcases member with old | fresh
            · rcases (ih k).mp old with ⟨hkt, increment, later⟩
              exact ⟨by omega, increment,
                (noLoadsAfter_succ _ k t).mpr ⟨later, fun _ => hl⟩⟩
            · subst k
              refine ⟨by omega, ha, ?_⟩
              intro j htj hjt
              omega
          · rintro ⟨hkt, increment, later⟩
            by_cases hk : k < t
            · exact Or.inl ((ih k).mpr
                ⟨hk, increment, ((noLoadsAfter_succ _ k t).mp later).1⟩)
            · exact Or.inr (by omega)
      | hold =>
          have hl : loadAt c policies inputs t = false := by simpa [ha] using flag
          simp only [contributingClocks, ha]
          constructor
          · intro member
            rcases (ih k).mp member with ⟨hkt, increment, later⟩
            exact ⟨by omega, increment,
              (noLoadsAfter_succ _ k t).mpr ⟨later, fun _ => hl⟩⟩
          · rintro ⟨hkt, increment, later⟩
            have hk : k < t := by
              by_cases before : k < t
              · exact before
              · have heq : k = t := by omega
                subst k
                rw [ha] at increment
                contradiction
            exact (ih k).mpr
              ⟨hk, increment, ((noLoadsAfter_succ _ k t).mp later).1⟩


/-- Sync at clock two distinguishes the cycle reset priorities on a reachable
nonzero cycle count while the channel enable is low. -/
def cycleResetInputs : Nat → Input := fun t => ⟨t == 2, 0, false, zeroRate⟩

theorem cycle_reset_priority_witness :
    (run smallConfig ⟨.controlFirst, .controlFirst, .enableFirst⟩ cycleResetInputs 3).cycle = 0 ∧
    (run smallConfig ⟨.enableFirst, .controlFirst, .enableFirst⟩ cycleResetInputs 3).cycle = 1 := by
  decide


/-- Every positive resolved phase width admits distinct delivered values
under a canonical, input-only productive history. -/
theorem positive_width_productive (c : Config) (policies : Policies)
    (positive : 0 < c.thetaBits) :
    (execute c policies (countingInputs c) 3).code ≠
      (execute c policies (countingInputs c) 2).code := by
  have hm : 1 < modulus c.thetaBits := by
    cases hw : c.thetaBits with
    | zero => omega
    | succ n =>
        have hp := modulus_positive n
        simp only [modulus, Int.pow_succ] at *
        omega
  have one : word c.thetaBits 1 = 1 := Int.emod_eq_of_lt (by decide) hm
  rw [show 3 = 1 + 2 by omega, unbounded_progress_output,
    show 2 = 0 + 2 by omega, unbounded_progress_output]
  simp only [Int.natCast_zero, Int.natCast_one, signed_zero]
  intro impossible
  have congruent := congrArg (word c.thetaBits) impossible
  rw [signed_preserves_word, one, word_zero] at congruent
  omega

end Casper.FringeSubBlk

namespace Casper.FringeSubBlk
namespace Simulink
open Casper.Simulink

/-- Phase, load enable and fixed-point rate accompany the sync input. -/
def inputs (c : Config) (rateBits rateBP : Nat) : Ports :=
  join (single (signedTy c.thetaBits c.thetaBinaryBits))
    (join (single flagTy) (single (signedTy rateBits rateBP)))

def outputs (c : Config) : Ports := noSync (single (signedTy c.thetaBits c.thetaBinaryBits))

variable (c : Config) (rateBits rateBP : Nat)

def encode (x : Stream (inputs c rateBits rateBP)) (t : Nat) : Input :=
  { sync := (x t).sync
    theta := ((x t).data (.inl ())).toInt
    enTheta := ((x t).data (.inr (.inl ()))).getLsbD 0
    rate := ⟨((x t).data (.inr (.inr ()))).toInt, 2 ^ rateBP - 1⟩ }

def decode (y : Output) : PortFrame (outputs c) :=
  ⟨fun _ => BitVec.ofInt c.thetaBits y.code, false⟩

def block (pol : Policies) : SimulinkBlock (inputs c rateBits rateBP) (outputs c) :=
  ⟨fun x t => decode c (execute c pol (encode c rateBits rateBP x) t)⟩

theorem spec (pol : Policies) : Spec (block c rateBits rateBP pol) (fun x t =>
    decode c (specification c pol (encode c rateBits rateBP x) t)) := by
  intro x
  funext t
  exact congrArg (decode c) (complete_contract c pol (encode c rateBits rateBP x) t)

end Simulink
end Casper.FringeSubBlk
