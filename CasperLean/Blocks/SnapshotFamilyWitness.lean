import CasperLean.Blocks.SnapshotFamilyContract

namespace Casper.Blocks.SnapshotFamily

/-- A legal arm pulse, subsequently asserted trigger, and continuously serviced data. -/
def productiveInput (t : Nat) : Inputs where
  data := t+7
  value := t+100
  write := true
  trigger := decide (2 ≤ t)
  control := if t = 0 then 1 else 0

/-- A nonempty capture writes the intended input event, with exact latency and address. -/
theorem first_write_witness :
    let c : CircuitConfig := {raw := {nsamples := 4,offset := false,circap := false}}
    (outputTrace c productiveInput 5).write = true ∧
    (outputTrace c productiveInput 5).address = 0 ∧
    (outputTrace c productiveInput 5).data = ⟨10,[3]⟩ ∧
    (machineRun c productiveInput 6).memory 0 = ⟨10,[3]⟩ := by decide

/-- DRAM controller commands do not depend on the device's ready input. -/
theorem dram_ready_independent (c : CircuitConfig) (t : Nat) (i : Inputs)
    (s : MachineState) (r0 r1 : Bool) :
    machineStep c t {i with dramReady := r0} s =
      machineStep c t {i with dramReady := r1} s := by
  unfold machineStep
  congr 1
  funext r
  rw [expr_refinement,expr_refinement]
  cases r <;> rfl

/-- The phase register holds during a stall, but its selected data register does not. -/
theorem dram_stall_overwrites_slot (t : Nat) :
    let c : CircuitConfig := {raw := {storage := "dram",nsamples := 3}}
    let b : Bank := fun r => if r = .dramPhase then scalar 1 else scalar 0
    let s : MachineState := ⟨b,fun _ => scalar 0⟩
    let i : Inputs := {data := 9,dataWidth := 128,write := false}
    (machineStep c t i s).bank .dramR1 = ⟨9,[t]⟩ ∧
    (machineStep c t i s).bank .dramPhase = scalar 1 := by
  simp [machineStep,nextExpr,eval,castInput,dataBits,dimensions,effectiveWidth,isDram,
    controllerInput,inputSignal,registerRE,initSignal,selectedWrite,compareValue,scalar,truth,flag,narrow]

/-- The productive history with the first DRAM word of the first pair (input clock 2)
raised by `2^8`: `265` instead of `9`. Every control, write and trigger input is unchanged. -/
def dramHighInput (t : Nat) : Inputs :=
  {productiveInput t with data := if t = 2 then t+7+256 else t+7}

/-- A concrete non-offset, non-circular DRAM configuration (first command at clock 9). -/
def dramWitnessConfig : CircuitConfig :=
  {raw := {storage := "dram",nsamples := 4,dataWidth := 64,offset := false,circap := false}}

/-- The previously colliding first samples now survive the full latent controller trace.
This exercises the repaired 64-bit sample cast and 72-bit slot placement; it does
not assert public DRAM availability, which is rejected by the initializer guard. -/
theorem dram_packing_preserves_high_bits :
    (dramHighInput 2).data ≠ (productiveInput 2).data ∧
    (dramHighInput 2).data % 2^8 = (productiveInput 2).data % 2^8 ∧
    (machineRun dramWitnessConfig productiveInput 7).bank .dramPair = ⟨9*2^72+10,[2,3]⟩ ∧
    (machineRun dramWitnessConfig dramHighInput 7).bank .dramPair = ⟨265*2^72+10,[2,3]⟩ ∧
    (outputTrace dramWitnessConfig productiveInput 9).write = true ∧
    (outputTrace dramWitnessConfig dramHighInput 9).write = true ∧
    (outputTrace dramWitnessConfig productiveInput 9).address =
      (outputTrace dramWitnessConfig dramHighInput 9).address ∧
    (outputTrace dramWitnessConfig productiveInput 9).data = ⟨9*2^72+10,[2,3]⟩ ∧
    (outputTrace dramWitnessConfig dramHighInput 9).data = ⟨265*2^72+10,[2,3]⟩ := by
  decide +kernel

/-- Every legal pair fits in 144 bits, preserving both complete 64-bit samples. -/
theorem dram_packing_preserves_full_samples (hi lo : Nat)
    (hh : hi < 2^64) (hl : lo < 2^64) :
    (narrow 144 ⟨hi*2^72+lo,[]⟩).bits = hi*2^72+lo ∧
    (narrow 144 ⟨hi*2^72+lo,[]⟩).bits / 2^72 = hi ∧
    (narrow 144 ⟨hi*2^72+lo,[]⟩).bits % 2^64 = lo := by
  simp only [narrow]
  omega

/-- The added conversion produces a bounded sample for every represented input. -/
theorem dram_sample_width (c : CircuitConfig) (hd : isDram c.raw = true)
    (t : Nat) (i : Inputs) : (sourceControllerData c t i).bits < 2^64 := by
  simp only [sourceControllerData, hd, ↓reduceIte]
  exact Nat.mod_lt _ (by decide)

/-- The source-wired pair mux uses 72-bit slots for every DRAM configuration.
Bounds on stored samples are discharged separately by dram_sample_width. -/
theorem dram_pair_register_contract (c : CircuitConfig) (hd : isDram c.raw = true)
    (t : Nat) (i : Inputs) (s : MachineState) :
    (machineStep c t i s).bank .dramPair =
      if truth (s.bank .dramSelect) then
        ⟨(s.bank .dramR2).bits * 2^72 + (s.bank .dramR3).bits,
          (s.bank .dramR2).origins ++ (s.bank .dramR3).origins⟩
      else
        ⟨(s.bank .dramR0).bits * 2^72 + (s.bank .dramR1).bits,
          (s.bank .dramR0).origins ++ (s.bank .dramR1).origins⟩ := by
  simp only [machineStep, expr_refinement, equationNext, hd, ↓reduceIte]

/-- All four holding registers contain full-width bounded samples at every clock. -/
theorem dram_slots_bounded (c : CircuitConfig) (hd : isDram c.raw = true)
    (u : Nat → Inputs) (t : Nat) :
    ((machineRun c u t).bank .dramR0).bits < 2^64 ∧
    ((machineRun c u t).bank .dramR1).bits < 2^64 ∧
    ((machineRun c u t).bank .dramR2).bits < 2^64 ∧
    ((machineRun c u t).bank .dramR3).bits < 2^64 := by
  induction t with
  | zero => simp [machineRun, initialState, initialBank, scalar]
  | succ t ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [machineRun, machineStep, expr_refinement, equationNext]
      split
    all_goals first
      | exact dram_sample_width c hd t (u t)
      | exact ih.1
      | exact ih.2.1
      | exact ih.2.2.1
      | exact ih.2.2.2

/-- Every clocked pair, for arbitrary input history, retains both selected samples
through the 144-bit basic-controller conversion. This includes stalled histories;
the separate deferred stall witness still describes which events occupy the slots. -/
theorem dram_clocked_pair_decodes (c : CircuitConfig) (hd : isDram c.raw = true)
    (u : Nat → Inputs) (t : Nat) :
    let b := (machineRun c u t).bank
    let hi := if truth (b .dramSelect) then (b .dramR2).bits else (b .dramR0).bits
    let lo := if truth (b .dramSelect) then (b .dramR3).bits else (b .dramR1).bits
    let packed := (narrow 144 ((machineRun c u (t+1)).bank .dramPair)).bits
    packed / 2^72 = hi ∧ packed % 2^64 = lo := by
  have bounds := dram_slots_bounded c hd u t
  simp only [machineRun, dram_pair_register_contract c hd]
  cases hs : truth ((machineRun c u t).bank .dramSelect)
  · simpa only [hs, Bool.false_eq_true, ↓reduceIte, narrow] using
      (dram_packing_preserves_full_samples
        ((machineRun c u t).bank .dramR0).bits ((machineRun c u t).bank .dramR1).bits
        bounds.1 bounds.2.1).2
  · simpa only [hs, ↓reduceIte, narrow] using
      (dram_packing_preserves_full_samples
        ((machineRun c u t).bank .dramR2).bits ((machineRun c u t).bank .dramR3).bits
        bounds.2.2.1 bounds.2.2.2).2

theorem simultaneous_init_write_priority (c : CircuitConfig) (t : Nat)
    (i : Inputs) (s : MachineState)
    (hi : truth (s.bank .initD1) = true) (hw : sourceRequest c s.bank = true) :
    (machineStep c t i s).bank .count = scalar 0 ∧
    (machineStep c t i s).bank .firstWrite = scalar 0 := by
  constructor <;> simp only [machineStep,expr_refinement] <;>
    simp [equationNext,hi,hw]

theorem offset_strict_threshold (c : CircuitConfig) (t : Nat) (i : Inputs)
    (s : MachineState) (h : (s.bank .offsetCountD1).bits = (s.bank .offsetParamD1).bits) :
    truth ((machineStep c t i s).bank .offsetCompare) = false := by
  simp only [machineStep,expr_refinement]
  simp [equationNext,h,truth_flag]

/-- Resetting address control does not flush an in-flight data register. -/
theorem rearm_does_not_flush_payload (c : CircuitConfig) (t : Nat) (i : Inputs)
    (s : MachineState) :
    (machineStep c t i s).bank .storageData = s.bank .addressData := rfl

theorem initial_status_and_memory (c : CircuitConfig) (u : Nat → Inputs) (a : Nat) :
    (outputTrace c u 0).status = 0 ∧
    (machineRun c u 0).memory a = scalar ((a%2^sampleBits c)%2^dataBits c) := by
  exact ⟨rfl,rfl⟩

/-- A productive input-side service history for every BRAM configuration whose byte
increment is positive and fits the offset counter. The first command carries the
event from input clock 3, independently of payload equality and every other mode.
The hypothesis constrains inputs/configuration only, not a desired output or a
child-correctness predicate. -/
theorem productive_parameterized (c : CircuitConfig)
    (hd : isDram c.raw = false) (hstep : 0 < byteStep c)
    (hstep32 : byteStep c < 2^32) :
    (outputTrace c productiveInput
      (5 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw))).write = true ∧
    (outputTrace c productiveInput
      (5 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw))).data.origins =
        [3] := by
  constructor
  · change truth ((machineRun c productiveInput
      (5 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw))).bank
        .storageWrite) = true
    rw [bank_contract]
    have hm : byteStep c % 2^32 = byteStep c := Nat.mod_eq_of_lt hstep32
    have hn : byteStep c ≠ 0 := Nat.ne_of_gt hstep
    cases ho : c.raw.offset <;> cases hc : effectiveCircular c.raw <;>
      simp [boolNat, ho, hc, equationRun, equationNext, productiveInput,
        sourceAddressInput, sourceOffset, sourceBasic, sourceWrite, sourceTrigger,
        sourceInit, sourceArm, sourceCirc, sourceStopCirc, controlBit, sourceRequest, sourceWrap,
        truth, flag, scalar, hd, hm, hn, hstep]
  · have ht : 5 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw) =
        3 + (plan c.raw).delayToStorage := by
      simp [plan]
      omega
    rw [ht]
    exact storage_identity c productiveInput 3 hd

/-- Arbitrary histories sharing the finite arm/trigger/service prefix produce the
same first BRAM event. The next clock commits that event to logical memory;
the rest of the input history and the inputs at the commit clock are unrestricted. -/
theorem productive_prefix (c : CircuitConfig) (u : Nat → Inputs)
    (hd : isDram c.raw = false) (hstep : 0 < byteStep c)
    (hstep32 : byteStep c < 2^32)
    (hprefix : ∀ k,
      k < 5 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw) →
      u k = productiveInput k) :
    let t := 5 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw)
    (outputTrace c u t).write = true ∧
    (outputTrace c u t).data.origins = [3] ∧
    (machineRun c u (t+1)).memory ((outputTrace c u t).address % 2^sampleBits c) =
      narrow (dataBits c) (outputTrace c u t).data := by
  let t := 5 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw)
  change (outputTrace c u t).write = true ∧
    (outputTrace c u t).data.origins = [3] ∧
    (machineRun c u (t+1)).memory ((outputTrace c u t).address % 2^sampleBits c) =
      narrow (dataBits c) (outputTrace c u t).data
  have hs : machineRun c u t = machineRun c productiveInput t :=
    run_prefix c u productiveInput t hprefix
  have hp := productive_parameterized c hd hstep hstep32
  have hw : (outputTrace c u t).write = true := by
    change truth ((machineRun c u t).bank .storageWrite) = true
    rw [hs]
    exact hp.1
  have hi : (outputTrace c u t).data.origins = [3] := by
    change ((machineRun c u t).bank .storageData).origins = [3]
    rw [hs]
    exact hp.2
  refine ⟨hw,hi,?_⟩
  change (machineStep c t (u t) (machineRun c u t)).memory
      (((machineRun c u t).bank .storageAddress).bits % 2^sampleBits c) =
    narrow (dataBits c) ((machineRun c u t).bank .storageData)
  exact memory_write_delivery c t (u t) (machineRun c u t) hd hw

/-- Every Boolean mode of the BRAM controller has an actual productive history. -/
theorem productive_modes (o cc v a ec po dsp : Bool) :
    (outputTrace
      {raw := {nsamples := 4,offset := o,circap := cc,value := v,extArm := a,extCirc := ec,provideOutputs := po,useDsp48 := dsp}}
      productiveInput (5+5*boolNat o+2*boolNat (cc || ec))).write = true := by
  exact (productive_parameterized
    {raw := {nsamples := 4,offset := o,circap := cc,value := v,extArm := a,extCirc := ec,provideOutputs := po,useDsp48 := dsp}}
    (by rfl) (by change 0 < 4; decide) (by change 4 < 2^32; decide)).1

/-- The latent DRAM controller still has productive internal command semantics.
The public initializer rejects DRAM; this preserved deferred-bug witness does not
assert public generation or external memory delivery. -/
theorem dram_productive_parameterized (c : CircuitConfig)
    (hd : isDram c.raw = true) :
    (outputTrace c productiveInput
      (9 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw))).write = true ∧
    (outputTrace c productiveInput
      (9 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw))).data.origins =
        [2,3] := by
  have hb : byteStep c = 16 := by simp [byteStep,dimensions,effectiveWidth,hd]
  constructor
  · change truth ((machineRun c productiveInput
      (9 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw))).bank
        .storageWrite) = true
    rw [bank_contract]
    cases ho : c.raw.offset <;> cases hc : effectiveCircular c.raw <;>
      simp [boolNat,ho,hc,equationRun,equationNext,productiveInput,
        sourceAddressInput,sourceOffset,sourceBasic,sourceWrite,sourceTrigger,
        sourceInit,sourceArm,sourceCirc,sourceStopCirc,controlBit,sourceRequest,sourceWrap,
        truth,flag,scalar,hd,hb]
  · change ((machineRun c productiveInput
      (9 + 5 * boolNat c.raw.offset + 2 * boolNat (effectiveCircular c.raw))).bank
        .storageData).origins = [2,3]
    rw [bank_contract]
    cases ho : c.raw.offset <;> cases hc : effectiveCircular c.raw <;>
      simp [boolNat,ho,hc,equationRun,equationNext,productiveInput,
        sourceAddressInput,sourceOffset,sourceBasic,sourceWrite,sourceTrigger,
        sourceInit,sourceArm,sourceCirc,sourceStopCirc,controlBit,sourceData,sourceControllerData,narrow,
        truth,flag,scalar,hd]


/-- The mode bit sampled on a rising arm edge reaches the stop register with
the corresponding init, even if the next cycle's controls change. -/
theorem arm_circ_latch (c : CircuitConfig) (u : Nat → Inputs) (t : Nat)
    (rise : sourceArm c (u t) = true)
    (prev : truth ((machineRun c u t).bank .armD1) = false) :
    truth ((machineRun c u (t + (if c.raw.offset then 7 else 2))).bank .stopMode) =
      sourceCirc c (u t) := by
  rw [bank_contract] at prev ⊢
  have hi : sourceInit (equationRun c u (t+1)) = true := by
    change (truth (flag (sourceArm c (u t))) && !truth (equationRun c u t .armD1)) = true
    rw [truth_flag, rise, prev]; rfl
  cases ho : c.raw.offset <;>
    simp only [ho, Bool.false_eq_true, ↓reduceIte, equationRun, equationNext,
      sourceOffset, sourceBasic, sourceStopCirc, truth_flag] at hi ⊢ <;>
    simp [hi, truth_flag]

theorem simultaneous_ext_arm_circ_latches_circular_mode (c : CircuitConfig)
    (u : Nat → Inputs) (t : Nat) (ha : c.raw.extArm = true) (hc : c.raw.extCirc = true)
    (a : (u t).arm = true) (b : (u t).circular = true)
    (prev : truth ((machineRun c u t).bank .armD1) = false) :
    truth ((machineRun c u (t + (if c.raw.offset then 7 else 2))).bank .stopMode) = true := by
  rw [arm_circ_latch c u t (by simp [sourceArm, ha, a]) prev]
  simp [sourceCirc, hc, b]

theorem dc_held_cpu_circ_latches_circular_mode (c : CircuitConfig)
    (u : Nat → Inputs) (t : Nat) (held : ∀ k, controlBit (u k) 3 = 1)
    (a : controlBit (u t) 0 = 1)
    (prev : truth ((machineRun c u t).bank .armD1) = false) :
    truth ((machineRun c u (t + (if c.raw.offset then 7 else 2))).bank .stopMode) = true := by
  rw [arm_circ_latch c u t (by simp [sourceArm, a]) prev]
  simp [sourceCirc, held]

end Casper.Blocks.SnapshotFamily
