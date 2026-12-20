import CasperLean.Blocks.DelayWidebandProgProofs

namespace Casper.DelayWidebandProg

/-- Satisfiable explicit startup state for the zero-command productive class.
The top SP adder starts at its stable offset; this is a chosen witness seed,
not a claim that the source specifies that physical power-up value. -/
def productiveControl (c : RuntimeConfig) : ControlState where
  delayReg := 0
  adder := offset c
  selectorPipe := fun _ => 0
  syncPipe := fun _ => false
  enablePipe := fun _ => false

def productiveSeed (c : RuntimeConfig) : Seed α where
  control := productiveControl c
  sp := fun _ => ⟨0, 0⟩
  barrel := Casper.Blocks.BarrelSwitcher.zeroState none

def productiveInputs (data : Nat → Nat → α) (sync enable : Nat → Bool)
    (t : Nat) : Input α := ⟨0, false, sync t, enable t, data t⟩

def dualWitness : RuntimeConfig := ⟨1, 2, 1, false, false⟩
def asyncWitness : RuntimeConfig := ⟨2, 3, 1, false, true⟩
def singleWitness : RuntimeConfig := ⟨1, 3, 1, true, false⟩

theorem witness_configurations_legal : SourceLegal dualWitness ∧
    SourceLegal asyncWitness ∧ SourceLegal singleWitness := by
  unfold SourceLegal
  decide

theorem carry_aligned_witness :
    laneAddress dualWitness
      (controlStep dualWitness
        { (productiveControl dualWitness) with delayReg := 1 }
        (⟨4, true, false, true, fun _ => 0⟩ : Input Nat)) 1 = 2 ∧
    laneAddress dualWitness { (productiveControl dualWitness) with delayReg := 1 } 1 = 1 := by decide

theorem clip_aligned_witness :
    (controlStep singleWitness
      { (productiveControl singleWitness) with delayReg := 100 }
      (⟨0, false, false, true, fun _ => 0⟩ : Input Nat)).adder = 15 ∧
    cap singleWitness = 11 := by decide

theorem productive_last_load (data : Nat → Nat → α) (sync enable : Nat → Bool) (t : Nat) :
    lastLoad (productiveInputs data sync enable) t = none ∧
    (productiveInputs data sync enable t).load = false := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih => simp [lastLoad, productiveInputs, ih.1]

theorem productive_register (c : RuntimeConfig) (data : Nat → Nat → α)
    (sync enable : Nat → Bool) (t : Nat) :
    registerSpec (productiveControl c) (productiveInputs data sync enable) t = 0 := by
  simp [registerSpec, (productive_last_load data sync enable t).1, productiveControl]

theorem productive_adder (c : RuntimeConfig) (data : Nat → Nat → α)
    (sync enable : Nat → Bool) (t : Nat) :
    adderSpec c (productiveControl c) (productiveInputs data sync enable) t = offset c := by
  simp only [adderSpec, productive_register]
  simp [productiveControl]

theorem productive_effective (c : RuntimeConfig) (data : Nat → Nat → α)
    (sync enable : Nat → Bool) (t : Nat) :
    effectiveSpec c (productiveControl c) (productiveInputs data sync enable) t =
      if c.singlePort then offset c else 0 := by
  simp [effectiveSpec, productive_adder, productive_register]

theorem productive_remainder (c : RuntimeConfig) (data : Nat → Nat → α)
    (sync enable : Nat → Bool) (t : Nat) :
    remainderSpec c (productiveControl c) (productiveInputs data sync enable) t = 0 := by
  simp only [remainderSpec, productive_effective]
  cases c.singlePort <;> simp [offset]

theorem productive_carry (c : RuntimeConfig) (data : Nat → Nat → α)
    (sync enable : Nat → Bool) (t lane : Nat) :
    carrySpec c (productiveControl c) (productiveInputs data sync enable) t lane = false := by
  simp [carrySpec, productive_remainder]

theorem productive_address (c : RuntimeConfig) (data : Nat → Nat → α)
    (sync enable : Nat → Bool) (t lane : Nat) :
    addressSpec c (productiveControl c) (productiveInputs data sync enable) t lane =
      if c.singlePort then (c.bramLatency + 1) % depth c else 0 := by
  have hn : 0 < lanes c := Nat.pow_pos (by decide)
  simp only [addressSpec, quotientSpec, productive_effective, productive_carry]
  cases hm : c.singlePort <;>
    simp [offset, hn, addressDepth, addressBits, depth, hm]

theorem productive_selector (c : RuntimeConfig) (zero : α) (data : Nat → Nat → α)
    (sync enable : Nat → Bool) (t : Nat) :
    (barrelInputSpec c zero (productiveSeed c) (productiveInputs data sync enable) t).sel = 0 := by
  simp only [barrelInputSpec, productiveSeed]
  generalize selectorLatency c - 1 = i
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp [enabledHistory, ih, productive_remainder]

theorem productive_selected_lane (c : RuntimeConfig) (zero : α) (data : Nat → Nat → α)
    (sync enable : Nat → Bool) (t lane : Nat) (hl : lane < lanes c) :
    selectedLane c zero (productiveSeed c) (productiveInputs data sync enable) t lane = lane := by
  simp only [selectedLane, productive_selector]
  simp [Casper.Blocks.BarrelSwitcher.selectorField, Casper.Blocks.BarrelSwitcher.topField,
    Casper.Blocks.BarrelSwitcher.rotateIndex, Nat.mod_eq_of_lt (reverseLane_bound c lane),
    reverseLane_involution c lane hl]

theorem single_port_offset_fits (c : RuntimeConfig) (hc : SourceLegal c)
    (hm : c.singlePort = true) :
    c.bramLatency + 1 < depth c ∧ cap c + offset c + 1 = depth c * lanes c ∧
    ∀ cmd, min cmd (cap c) + offset c < depth c * lanes c := by
  have h := (hc.2.2.2.2.2 hm).2
  have hmul : offset c < depth c * lanes c :=
    Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))
  unfold cap
  exact ⟨h, by omega, fun cmd => by omega⟩

theorem productive_sp_command (c : RuntimeConfig) (hc : SourceLegal c)
    (hm : c.singlePort = true) (data : Nat → Nat → α) (sync enable : Nat → Bool)
    (lane : Nat) :
    spControlSpec c (productiveSeed c) (productiveInputs data sync enable) lane =
      fun _ => Casper.DelayBramProg.Control.ofInt (Casper.DelayBramProg.constantValue (spConfig c)) := by
  funext t
  have hfit := (single_port_offset_fits c hc hm).1
  have he := Casper.DelayBramProg.constantValue_exact (spConfig c) hfit
  simp [spControlSpec, productiveSeed, productive_address, hm, Nat.mod_eq_of_lt hfit, he]
  rfl

/-- Constructive productive operation for every source-shaped configuration,
every data stream with continuous service and arbitrary sync. -/
theorem productive_bank (c : RuntimeConfig) (hc : SourceLegal c) (zero : α)
    (data : Nat → Nat → α) (sync enable : Nat → Bool) (t lane : Nat)
    (ha : Continuous c (productiveInputs data sync enable)) :
    bankSpec c zero (productiveSeed c) (productiveInputs data sync enable)
      (t + 1 + c.bramLatency) lane =
      some (inputSample (productiveInputs data sync enable) t lane) := by
  cases hm : c.singlePort with
  | true =>
    have h := Casper.DelayBramProg.productive_witness (spConfig c) (initialSample zero)
      (fun k => inputSample (productiveInputs data sync enable) k lane) t
    rw [Casper.DelayBramProg.model_contract] at h
    simp only [bankSpec, hm, ↓reduceIte, productive_sp_command c hc hm]
    exact congrArg some h
  | false =>
    have hd : (dpInputSpec c (productiveSeed c) (productiveInputs data sync enable) lane t).delay %
        (dpConfig c).depth = 0 := by
      simp [dpInputSpec, productiveSeed, productive_address, hm]
    have h := CasperLean.DelayBramProgDp.zero_delay_delivery (dpConfig c) (initialSample zero)
      (dpInputSpec c (productiveSeed c) (productiveInputs data sync enable) lane) t hd ha
    have hmapped := congrArg (fun x => x.map CasperLean.DelayBramProgDp.Cell.data) h
    change CasperLean.DelayBramProgDp.dout (dpConfig c) (initialSample zero)
      (dpInputSpec c (productiveSeed c) (productiveInputs data sync enable) lane)
      (t + 1 + c.bramLatency) = some (inputSample (productiveInputs data sync enable) t lane) at hmapped
    rw [CasperLean.DelayBramProgDp.dout_eq_publicContract] at hmapped
    simpa [bankSpec, hm] using hmapped

/-- Every input event is delivered at its own lane exactly 1+L+n clocks later in
the stable zero-command class, for all parameter sizes in SourceLegal. Physical latency assumes continuous service. -/
theorem productive_public (c : RuntimeConfig) (hc : SourceLegal c) (zero : α)
    (data : Nat → Nat → α) (sync enable : Nat → Bool) (t lane : Nat) (hl : lane < lanes c)
    (ha : Continuous c (productiveInputs data sync enable)) :
    let y := outputAt c zero (productiveSeed c) (productiveInputs data sync enable)
      (t + 1 + c.bramLatency + c.n)
    y.data lane = some (inputSample (productiveInputs data sync enable) t lane) ∧
    y.sync = sync t ∧ y.valid = (if c.async then some (enable t) else none) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [data_after_barrel c zero (productiveSeed c) (productiveInputs data sync enable)
      _ lane (by omega) hl]
    simp only [Nat.add_sub_cancel]
    change bankSpec c zero (productiveSeed c) (productiveInputs data sync enable)
      (t + 1 + c.bramLatency)
        (selectedLane c zero (productiveSeed c) (productiveInputs data sync enable)
          (t + 1 + c.bramLatency) lane) = _
    rw [productive_selected_lane c zero data sync enable _ lane hl]
    exact productive_bank c hc zero data sync enable t lane ha
  · rw [sync_after_fill _ _ _ _ _ (by unfold syncLatency; omega),
        show t + 1 + c.bramLatency + c.n - (syncLatency c + c.n) = t by unfold syncLatency; omega]
    rfl
  · rw [validity_after_fill _ _ _ _ _ (by unfold syncLatency; omega) ha,
        show t + 1 + c.bramLatency + c.n - (syncLatency c + c.n) = t by unfold syncLatency; omega]
    rfl

theorem productive_delivery_order (c : RuntimeConfig) (earlier later : Nat)
    (h : earlier < later) :
    earlier + 1 + c.bramLatency + c.n < later + 1 + c.bramLatency + c.n := by omega

def retuneInputs (command : Nat) (t : Nat) : Input Nat :=
  ⟨if t = 3 then command else 0, true, false, true, fun _ => 0⟩

def observedOrigin (c : RuntimeConfig) (seed : Seed α) (zero : α)
    (xs : Nat → Input α) (t lane : Nat) : Option (Nat × Nat) :=
  ((outputAt c zero seed xs t).data lane).bind Sample.origin

theorem retuning_duplicates_event :
    observedOrigin dualWitness (productiveSeed dualWitness) 0 (retuneInputs 2) 6 0 = some (3, 0) ∧
    observedOrigin dualWitness (productiveSeed dualWitness) 0 (retuneInputs 2) 7 0 = some (3, 0) := by decide

theorem retuning_reorders_events :
    observedOrigin dualWitness (productiveSeed dualWitness) 0 (retuneInputs 4) 6 0 = some (3, 0) ∧
    observedOrigin dualWitness (productiveSeed dualWitness) 0 (retuneInputs 4) 7 0 = some (2, 0) := by decide

/-- Neither RAM implementation can expose an actual input identity before the
RAM latency plus its read-before-write clock; initialized payloads stay untagged. -/
theorem bank_origin_startup (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t lane : Nat) (ht : t ≤ c.bramLatency) :
    (bankSpec c zero seed xs t lane).bind Sample.origin = none := by
  cases hm : c.singlePort with
  | true =>
    by_cases hb : t < c.bramLatency
    · simp [bankSpec, hm, Casper.DelayBramProg.contractOutput,
        Casper.DelayBramProg.outputOrigin, spConfig, hb,
        Casper.DelayBramProg.valueOf, initialSample]
    · have he : t = c.bramLatency := by omega
      simp [bankSpec, hm, Casper.DelayBramProg.contractOutput,
        Casper.DelayBramProg.outputOrigin, spConfig, he,
        Casper.DelayBramProg.origin, Casper.DelayBramProg.lastVisit,
        Casper.DelayBramProg.valueOf, initialSample]
  | false =>
    simp only [bankSpec, hm, Bool.false_eq_true, ↓reduceIte,
      CasperLean.DelayBramProgDp.publicContract, CasperLean.DelayBramProgDp.contract]
    cases h : CasperLean.DelayBramProgDp.sampleClock (dpConfig c) (dpInputSpec c seed xs lane)
        t (dpConfig c).latency with
    | none => rfl
    | some r =>
      have hb := CasperLean.DelayBramProgDp.sampleClock_bound _ _ _ _ _ h
      change r + c.bramLatency ≤ t at hb
      have : r = 0 := by omega
      subst r
      rfl

theorem productive_origin_startup (c : RuntimeConfig) (_hc : SourceLegal c) (zero : α)
    (data : Nat → Nat → α) (sync enable : Nat → Bool) (clock lane : Nat)
    (hl : lane < lanes c) (ht : clock < 1 + c.bramLatency + c.n) :
    observedOrigin c (productiveSeed c) zero (productiveInputs data sync enable) clock lane = none := by
  unfold observedOrigin
  rw [(public_refinement c zero (productiveSeed c)
    (productiveInputs data sync enable) clock).2.2 lane hl]
  simp only [contract, Casper.Blocks.BarrelSwitcher.spec,
    Casper.Blocks.BarrelSwitcher.specData, barrelConfig]
  by_cases hb : c.n ≤ clock
  · simp only [ite_eq_left hb, barrelInputSpec]
    exact bank_origin_startup c zero (productiveSeed c) (productiveInputs data sync enable)
      (clock - c.n) _ (by omega)
  · simp [hb, productiveSeed, Casper.Blocks.BarrelSwitcher.zeroState]

/-- Closed event identity for the entire productive trace, including startup. -/
theorem productive_origin_exact (c : RuntimeConfig) (hc : SourceLegal c) (zero : α)
    (data : Nat → Nat → α) (sync enable : Nat → Bool) (clock lane : Nat)
    (hl : lane < lanes c)
    (ha : Continuous c (productiveInputs data sync enable)) :
    observedOrigin c (productiveSeed c) zero (productiveInputs data sync enable) clock lane =
      if 1 + c.bramLatency + c.n ≤ clock then
        some (clock - (1 + c.bramLatency + c.n), lane) else none := by
  by_cases ht : 1 + c.bramLatency + c.n ≤ clock
  · rw [ite_eq_left ht]
    have he : (clock - (1 + c.bramLatency + c.n)) + 1 + c.bramLatency + c.n = clock := by omega
    have hp := (productive_public c hc zero data sync enable (clock - (1 + c.bramLatency + c.n)) lane hl ha).1
    rw [he] at hp
    unfold observedOrigin
    rw [hp]
    rfl
  · rw [ite_eq_right ht]
    exact productive_origin_startup c hc zero data sync enable clock lane hl (by omega)

/-- Exactly one public clock and lane deliver each event in this productive
class. This excludes duplicates before fill as well as among steady outputs. -/
theorem productive_unique_delivery (c : RuntimeConfig) (hc : SourceLegal c) (zero : α)
    (data : Nat → Nat → α) (sync enable : Nat → Bool) (clock lane event eventLane : Nat)
    (hl : lane < lanes c)
    (ha : Continuous c (productiveInputs data sync enable)) :
    observedOrigin c (productiveSeed c) zero (productiveInputs data sync enable) clock lane =
        some (event, eventLane) ↔
      clock = event + 1 + c.bramLatency + c.n ∧ eventLane = lane := by
  rw [productive_origin_exact c hc zero data sync enable clock lane hl ha]
  by_cases ht : 1 + c.bramLatency + c.n ≤ clock
  · rw [ite_eq_left ht]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨he, hlane⟩
      exact ⟨by omega, hlane.symm⟩
    · rintro ⟨he, hlane⟩
      exact ⟨by omega, hlane.symm⟩
  · rw [ite_eq_right ht]
    simp only [reduceCtorEq, false_iff]
    intro h
    omega

/-- Payloads, including their chosen signed/complex/bit-vector representation,
are copied exactly; the quantified theorem performs no numeric coercion. -/
theorem productive_payload_exact (c : RuntimeConfig) (hc : SourceLegal c) (zero : α)
    (data : Nat → Nat → α) (sync enable : Nat → Bool) (t lane : Nat) (hl : lane < lanes c)
    (ha : Continuous c (productiveInputs data sync enable)) :
    ((outputAt c zero (productiveSeed c) (productiveInputs data sync enable)
      (t + 1 + c.bramLatency + c.n)).data lane).map Sample.value = some (data t lane) := by
  rw [(productive_public c hc zero data sync enable t lane hl ha).1]
  rfl

theorem sync_and_data_latency_witness :
    (outputAt singleWitness 0 (productiveSeed singleWitness)
      (productiveInputs (fun _ _ => 0) (fun t => decide (t = 0)) (fun _ => true)) 3).sync = true ∧
    observedOrigin singleWitness (productiveSeed singleWitness) 0
      (productiveInputs (fun _ _ => 0) (fun t => decide (t = 0)) (fun _ => true)) 3 0 = some (0, 0) := by decide

end Casper.DelayWidebandProg
