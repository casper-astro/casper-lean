import Std.Tactic

/-!
The RED_PITAYA two-state digital fragments. Each clock domain has the source's
asynchronously asserted, two-stage synchronously released reset. Vendor clock
primitives remain external; each event supplies the actual domain edge flags.
The CDC reset slice is retained as an external resolved reset image.
-/
namespace CasperLean.XpsRedPitaya.Digital

structure LockInput where
  adcLock : Bool
  dspLock : Bool

/-- Bit zero and bit one of the source's initialized `sync[1:0]` register. -/
structure ResetState where
  stage0 : Bool
  stage1 : Bool
  deriving DecidableEq

def resetInitial : ResetState := ⟨true, true⟩

/-- The asynchronous reset branch has priority even if the domain has no edge. -/
def resetStep (old : ResetState) (asyncReset rising : Bool) : ResetState :=
  if asyncReset then resetInitial
  else if rising then ⟨false, old.stage0⟩ else old

def ResetTransitionSpec (old : ResetState) (asyncReset rising : Bool)
    (next : ResetState) : Prop :=
  (asyncReset = true → next.stage0 = true ∧ next.stage1 = true) ∧
  (asyncReset = false → rising = true → next.stage0 = false ∧ next.stage1 = old.stage0) ∧
  (asyncReset = false → rising = false → next = old)

theorem reset_transition_contract (old : ResetState) (asyncReset rising : Bool) :
    ResetTransitionSpec old asyncReset rising (resetStep old asyncReset rising) := by
  cases asyncReset <;> cases rising <;> simp [ResetTransitionSpec, resetStep, resetInitial]

theorem reset_asserts_without_clock (old : ResetState) (rising : Bool) :
    resetStep old true rising = resetInitial := by
  simp [resetStep]

theorem reset_holds_without_clock (old : ResetState) :
    resetStep old false false = old := rfl

theorem reset_releases_after_two_edges (old : ResetState) :
    resetStep (resetStep old false true) false true = ⟨false, false⟩ := rfl

theorem reset_first_edge_remains_asserted :
    (resetStep resetInitial false true).stage1 = true := rfl

structure InfrastructureState where
  adc : ResetState
  dsp : ResetState

def infrastructureInitial : InfrastructureState := ⟨resetInitial, resetInitial⟩

structure InfrastructureInput where
  locks : LockInput
  adcRising : Bool
  dspRising : Bool

def clocksUnlocked (locks : LockInput) : Bool := !(locks.adcLock && locks.dspLock)

def infrastructureStep (old : InfrastructureState) (i : InfrastructureInput) :
    InfrastructureState :=
  ⟨resetStep old.adc (clocksUnlocked i.locks) i.adcRising,
   resetStep old.dsp (clocksUnlocked i.locks) i.dspRising⟩

structure InfrastructureOutput where
  adcReset : Bool
  dacReset : Bool
  clocksUnlocked : Bool
  dspReset : Option Bool

def infrastructureOutputs (old : InfrastructureState) (i : InfrastructureInput) :
    InfrastructureOutput :=
  let next := infrastructureStep old i
  ⟨next.adc.stage1, next.adc.stage1, clocksUnlocked i.locks, some next.dsp.stage1⟩

/-- Independent event-level output table. The driven DSP output is never absent. -/
def InfrastructureSpec (old : InfrastructureState) (i : InfrastructureInput)
    (o : InfrastructureOutput) : Prop :=
  o.clocksUnlocked = (!i.locks.adcLock || !i.locks.dspLock) ∧
  o.adcReset = (if !i.locks.adcLock || !i.locks.dspLock then true
    else if i.adcRising then old.adc.stage0 else old.adc.stage1) ∧
  o.dacReset = o.adcReset ∧
  o.dspReset = some (if !i.locks.adcLock || !i.locks.dspLock then true
    else if i.dspRising then old.dsp.stage0 else old.dsp.stage1)

theorem infrastructure_step_contract (old : InfrastructureState) (i : InfrastructureInput) :
    ResetTransitionSpec old.adc (clocksUnlocked i.locks) i.adcRising
      (infrastructureStep old i).adc ∧
    ResetTransitionSpec old.dsp (clocksUnlocked i.locks) i.dspRising
      (infrastructureStep old i).dsp := by
  exact ⟨reset_transition_contract _ _ _, reset_transition_contract _ _ _⟩

theorem infrastructure_contract (old : InfrastructureState) (i : InfrastructureInput) :
    InfrastructureSpec old i (infrastructureOutputs old i) := by
  rcases i with ⟨⟨a, d⟩, ae, de⟩
  cases a <;> cases d <;> cases ae <;> cases de <;>
    simp [InfrastructureSpec, infrastructureOutputs, infrastructureStep,
      clocksUnlocked, resetStep, resetInitial]

def infrastructureAt (initial : InfrastructureState) (inputs : Nat → InfrastructureInput) :
    Nat → InfrastructureState
  | 0 => initial
  | t + 1 => infrastructureStep (infrastructureAt initial inputs t) (inputs t)

theorem infrastructure_history_contract (initial : InfrastructureState)
    (inputs : Nat → InfrastructureInput) :
    ∀ t, InfrastructureSpec (infrastructureAt initial inputs t) (inputs t)
      (infrastructureOutputs (infrastructureAt initial inputs t) (inputs t)) := by
  intro t
  exact infrastructure_contract _ _

theorem dsp_reset_is_driven (old : InfrastructureState) (i : InfrastructureInput) :
    ∃ value : Bool, (infrastructureOutputs old i).dspReset = some value := by
  exact ⟨(infrastructureStep old i).dsp.stage1, rfl⟩

theorem loss_of_either_lock_asserts_reset (old : InfrastructureState)
    (i : InfrastructureInput) (h : i.locks.adcLock = false ∨ i.locks.dspLock = false) :
    (infrastructureOutputs old i).adcReset = true ∧
    (infrastructureOutputs old i).dacReset = true ∧
    (infrastructureOutputs old i).dspReset = some true := by
  rcases h with h | h <;>
    simp [infrastructureOutputs, infrastructureStep, clocksUnlocked, resetStep, resetInitial, h]

theorem dac_reset_follows_adc (old : InfrastructureState) (i : InfrastructureInput) :
    (infrastructureOutputs old i).dacReset = (infrastructureOutputs old i).adcReset := rfl

theorem dsp_edge_does_not_release_adc (old : InfrastructureState) (locks : LockInput)
    (adcRising leftDsp rightDsp : Bool) :
    (infrastructureOutputs old ⟨locks, adcRising, leftDsp⟩).adcReset =
      (infrastructureOutputs old ⟨locks, adcRising, rightDsp⟩).adcReset := rfl

theorem adc_edge_does_not_release_dsp (old : InfrastructureState) (locks : LockInput)
    (dspRising leftAdc rightAdc : Bool) :
    (infrastructureOutputs old ⟨locks, leftAdc, dspRising⟩).dspReset =
      (infrastructureOutputs old ⟨locks, rightAdc, dspRising⟩).dspReset := rfl

def wordModulus : Nat := 4294967296
abbrev Word := Fin wordModulus

def wordOfNat (n : Nat) : Word := ⟨n % wordModulus, Nat.mod_lt _ (by decide)⟩
def zeroWord : Word := wordOfNat 0
def incrementWord (w : Word) : Word := wordOfNat (w.val + 1)

inductive ResetPolarity where
  | activeHigh
  | activeLow
  deriving DecidableEq

structure CounterInput where
  reset : Bool
  enable : Bool

def resetAsserted : ResetPolarity → Bool → Bool
  | .activeHigh, level => level
  | .activeLow, level => !level

/- `ACTIVE_LOW_RST` selects activeLow; absence of that define selects activeHigh.
The RED_PITAYA child supplies DATA_WIDTH=32 and en=1. COUNT_FROM=0 and STEP=1
are the HDL defaults. COUNT_TO is declared but unused by the source process. -/
def counterStep (p : ResetPolarity) (old : Word) (i : CounterInput) : Word :=
  if resetAsserted p i.reset then zeroWord
  else if i.enable then incrementWord old else old

def counterWriteEnable (_ : Word) : Bool := true

def CounterTransitionSpec (p : ResetPolarity) (old : Word)
    (i : CounterInput) (next : Word) : Prop :=
  match p with
  | .activeHigh =>
      (i.reset = true → next.val = 0) ∧
      (i.reset = false →
        (i.enable = true → next.val = (old.val + 1) % wordModulus) ∧
        (i.enable = false → next = old))
  | .activeLow =>
      (i.reset = false → next.val = 0) ∧
      (i.reset = true →
        (i.enable = true → next.val = (old.val + 1) % wordModulus) ∧
        (i.enable = false → next = old))

theorem counter_step_contract (p : ResetPolarity) (old : Word) (i : CounterInput) :
    CounterTransitionSpec p old i (counterStep p old i) := by
  rcases i with ⟨r, e⟩
  cases p <;> cases r <;> cases e <;>
    simp [CounterTransitionSpec, counterStep, resetAsserted, incrementWord,
      zeroWord, wordOfNat]

def counterAt (p : ResetPolarity) (initial : Word)
    (inputs : Nat → CounterInput) : Nat → Word
  | 0 => initial
  | n + 1 => counterStep p (counterAt p initial inputs n) (inputs n)

theorem counter_history_contract (p : ResetPolarity) (initial : Word)
    (inputs : Nat → CounterInput) :
    counterAt p initial inputs 0 = initial ∧
    ∀ n, CounterTransitionSpec p (counterAt p initial inputs n) (inputs n)
        (counterAt p initial inputs (n + 1)) ∧
      counterWriteEnable (counterAt p initial inputs n) = true := by
  constructor
  · rfl
  · intro n
    exact ⟨counter_step_contract p _ _, rfl⟩

theorem counter_prefix (p : ResetPolarity) (initial : Word)
    (left right : Nat → CounterInput) (n : Nat) :
    (∀ k, k < n → left k = right k) →
    counterAt p initial left n = counterAt p initial right n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      simp only [counterAt]
      rw [ih (fun k hk => h k (by omega)), h n (by omega)]

def enabledCount (inputs : Nat → CounterInput) : Nat → Nat
  | 0 => 0
  | n + 1 => enabledCount inputs n + if (inputs n).enable then 1 else 0

theorem modulo_increment (n : Nat) :
    (n % wordModulus + 1) % wordModulus = (n + 1) % wordModulus := by
  simp only [wordModulus]
  omega

theorem counter_no_reset (p : ResetPolarity) (initial : Word)
    (inputs : Nat → CounterInput) (n : Nat) :
    (∀ k, k < n → resetAsserted p (inputs k).reset = false) →
    (counterAt p initial inputs n).val =
      (initial.val + enabledCount inputs n) % wordModulus := by
  induction n with
  | zero =>
      intro _
      simp [counterAt, enabledCount, Nat.mod_eq_of_lt initial.isLt]
  | succ n ih =>
      intro h
      have hr := h n (by omega)
      have hi := ih (fun k hk => h k (by omega))
      cases he : (inputs n).enable
      · simpa [counterAt, counterStep, hr, he, enabledCount] using hi
      · have hs : (counterAt p initial inputs (n + 1)).val =
            ((counterAt p initial inputs n).val + 1) % wordModulus := by
          simp [counterAt, counterStep, hr, he, incrementWord, wordOfNat]
        rw [hs, hi, modulo_increment]
        simp [enabledCount, he, Nat.add_assoc]

def runningLevel : ResetPolarity → Bool
  | .activeHigh => false
  | .activeLow => true

theorem running_level_is_deasserted (p : ResetPolarity) :
    resetAsserted p (runningLevel p) = false := by
  cases p <;> rfl

def productiveInputs (p : ResetPolarity) : Nat → CounterInput :=
  fun _ => ⟨runningLevel p, true⟩

theorem productive_enabled_count (p : ResetPolarity) (n : Nat) :
    enabledCount (productiveInputs p) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [enabledCount, productiveInputs, ih]

theorem counter_productive_witness (p : ResetPolarity) (initial : Word) (n : Nat) :
    (counterAt p initial (productiveInputs p) n).val =
      (initial.val + n) % wordModulus := by
  simpa [productive_enabled_count] using
    counter_no_reset p initial (productiveInputs p) n
      (fun _ _ => running_level_is_deasserted p)

theorem reset_has_priority_over_enable (p : ResetPolarity) (old : Word)
    (level : Bool) (h : resetAsserted p level = true) :
    counterStep p old ⟨level, true⟩ = zeroWord := by
  simp [counterStep, h]

theorem disabled_counter_holds (p : ResetPolarity) (old : Word)
    (level : Bool) (h : resetAsserted p level = false) :
    counterStep p old ⟨level, false⟩ = old := by
  simp [counterStep, h]

theorem counter_wraps_at_32_bits :
    counterStep .activeHigh (wordOfNat 4294967295) ⟨false, true⟩ = zeroWord := by
  decide +kernel

theorem reset_polarities_are_distinguishable :
    (counterStep .activeHigh (wordOfNat 7) ⟨true, true⟩).val = 0 ∧
    (counterStep .activeLow (wordOfNat 7) ⟨true, true⟩).val = 8 := by
  decide +kernel

/- The CDC reset expression is not evaluated here. The caller supplies its
resolved 32-bit image. The input trigger is arbitrary because sys_block.py
does not connect IP_TRIGGER. `origin` is a ghost event index, not an HDL port.
It exposes current-edge sampling even when all payload values coincide. -/
structure CdcInput where
  reset : Bool
  rising : Bool
  trigger : Bool
  valid : Bool
  bus : Word

structure CdcState where
  triggerDelay : Bool
  triggerSynced : Bool
  validDelay : Bool
  validSynced : Bool
  bus : Word
  origin : Option Nat

def clearCdc (resetBus : Word) : CdcState :=
  ⟨false, false, false, false, resetBus, none⟩

def cdcStep (resetBus : Word) (time : Nat) (old : CdcState)
    (i : CdcInput) : CdcState :=
  if i.reset then clearCdc resetBus
  else if i.rising then
    ⟨i.trigger, old.triggerDelay, i.valid, old.validDelay,
      if old.validSynced then i.bus else old.bus,
      if old.validSynced then some time else old.origin⟩
  else old

def CdcTransitionSpec (resetBus : Word) (time : Nat) (old : CdcState)
    (i : CdcInput) (next : CdcState) : Prop :=
  (i.reset = true →
    next.triggerDelay = false ∧ next.triggerSynced = false ∧
    next.validDelay = false ∧ next.validSynced = false ∧
    next.bus = resetBus ∧ next.origin = none) ∧
  (i.reset = false → i.rising = false → next = old) ∧
  (i.reset = false → i.rising = true →
    next.triggerDelay = i.trigger ∧ next.triggerSynced = old.triggerDelay ∧
    next.validDelay = i.valid ∧ next.validSynced = old.validDelay ∧
    (old.validSynced = true → next.bus = i.bus ∧ next.origin = some time) ∧
    (old.validSynced = false → next.bus = old.bus ∧ next.origin = old.origin))

theorem cdc_step_contract (resetBus : Word) (time : Nat)
    (old : CdcState) (i : CdcInput) :
    CdcTransitionSpec resetBus time old i (cdcStep resetBus time old i) := by
  rcases i with ⟨r, e, t, v, b⟩
  cases r <;> cases e <;> cases hv : old.validSynced <;>
    simp [CdcTransitionSpec, cdcStep, clearCdc, hv]

def cdcAt (resetBus : Word) (initial : CdcState)
    (inputs : Nat → CdcInput) : Nat → CdcState
  | 0 => initial
  | n + 1 => cdcStep resetBus n (cdcAt resetBus initial inputs n) (inputs n)

theorem cdc_history_contract (resetBus : Word) (initial : CdcState)
    (inputs : Nat → CdcInput) :
    cdcAt resetBus initial inputs 0 = initial ∧
    ∀ n, CdcTransitionSpec resetBus n (cdcAt resetBus initial inputs n)
      (inputs n) (cdcAt resetBus initial inputs (n + 1)) := by
  constructor
  · rfl
  · intro n
    exact cdc_step_contract resetBus n _ _

theorem cdc_prefix (resetBus : Word) (initial : CdcState)
    (left right : Nat → CdcInput) (n : Nat) :
    (∀ k, k < n → left k = right k) →
    cdcAt resetBus initial left n = cdcAt resetBus initial right n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      simp only [cdcAt]
      rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem asynchronous_reset_priority (resetBus : Word) (time : Nat)
    (old : CdcState) (i : CdcInput) (h : i.reset = true) :
    cdcStep resetBus time old i = clearCdc resetBus := by
  simp [cdcStep, h]

structure CdcSample where
  trigger : Bool
  valid : Bool
  bus : Word

def risingInput (s : CdcSample) : CdcInput :=
  ⟨false, true, s.trigger, s.valid, s.bus⟩

def cdcRisingAt (resetBus : Word) (initial : CdcState)
    (samples : Nat → CdcSample) : Nat → CdcState :=
  cdcAt resetBus initial (fun n => risingInput (samples n))

theorem cdc_two_stage_flags (resetBus : Word) (initial : CdcState)
    (samples : Nat → CdcSample) (n : Nat) :
    (cdcRisingAt resetBus initial samples (n + 2)).triggerSynced =
      (samples n).trigger ∧
    (cdcRisingAt resetBus initial samples (n + 2)).validSynced =
      (samples n).valid := by
  simp [cdcRisingAt, cdcAt, cdcStep, risingInput]

theorem cdc_sample_identity (resetBus : Word) (initial : CdcState)
    (samples : Nat → CdcSample) (n : Nat) :
    ((samples n).valid = true →
      (cdcRisingAt resetBus initial samples (n + 3)).bus = (samples (n + 2)).bus ∧
      (cdcRisingAt resetBus initial samples (n + 3)).origin = some (n + 2)) ∧
    ((samples n).valid = false →
      (cdcRisingAt resetBus initial samples (n + 3)).bus =
        (cdcRisingAt resetBus initial samples (n + 2)).bus ∧
      (cdcRisingAt resetBus initial samples (n + 3)).origin =
        (cdcRisingAt resetBus initial samples (n + 2)).origin) := by
  have hv := (cdc_two_stage_flags resetBus initial samples n).2
  constructor <;> intro h <;>
    simp [cdcRisingAt, cdcAt, cdcStep, risingInput] at hv ⊢ <;>
    simp [h]

theorem cdc_reset_fill (resetBus : Word) (samples : Nat → CdcSample) :
    (cdcRisingAt resetBus (clearCdc resetBus) samples 1).bus = resetBus ∧
    (cdcRisingAt resetBus (clearCdc resetBus) samples 2).bus = resetBus ∧
    (cdcRisingAt resetBus (clearCdc resetBus) samples 1).origin = none ∧
    (cdcRisingAt resetBus (clearCdc resetBus) samples 2).origin = none := by
  simp [cdcRisingAt, cdcAt, cdcStep, risingInput, clearCdc]

theorem cdc_productive_witness (resetBus payload : Word) (n : Nat) :
    (cdcRisingAt resetBus (clearCdc resetBus)
      (fun _ => ⟨false, true, payload⟩) (n + 3)).bus = payload ∧
    (cdcRisingAt resetBus (clearCdc resetBus)
      (fun _ => ⟨false, true, payload⟩) (n + 3)).origin = some (n + 2) := by
  exact (cdc_sample_identity resetBus (clearCdc resetBus)
    (fun _ => ⟨false, true, payload⟩) n).1 rfl

theorem equal_payloads_preserve_distinct_event_identity (resetBus payload : Word) :
    (cdcRisingAt resetBus (clearCdc resetBus)
      (fun _ => ⟨false, true, payload⟩) 3).origin = some 2 ∧
    (cdcRisingAt resetBus (clearCdc resetBus)
      (fun _ => ⟨false, true, payload⟩) 4).origin = some 3 := by
  exact ⟨(cdc_productive_witness resetBus payload 0).2,
    (cdc_productive_witness resetBus payload 1).2⟩

end CasperLean.XpsRedPitaya.Digital
