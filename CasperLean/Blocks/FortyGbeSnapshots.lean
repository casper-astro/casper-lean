import CasperLean.Blocks.FortyGbeDebug
import CasperLean.Blocks.SnapshotFamilyContract

/-! The seven possible bitfield-snapshot banks, including bit packing, the
one-clock wrapper registers, the two-clock bitsnap input pipelines, and the
accepted snapshot controller's actual register and BRAM interpreter. CPU control
words are resolved gateway inputs. The simulation binding sets them to zero. -/
namespace Casper.Blocks.FortyGbe

abbrev SnapCircuit := Casper.Blocks.SnapshotFamily.CircuitConfig
abbrev SnapInputs := Casper.Blocks.SnapshotFamily.Inputs
abbrev SnapState := Casper.Blocks.SnapshotFamily.MachineState
abbrev SnapObservation := Casper.Blocks.SnapshotFamily.Observation

inductive SnapBank where
  | txMeta | txHigh | txLow | rxMeta | rxHigh | rxLow | rxIps
  deriving DecidableEq, Repr

def isTxBank : SnapBank → Bool
  | .txMeta | .txHigh | .txLow => true
  | _ => false

def snapExponent (c : RawConfig) (b : SnapBank) : Option Nat :=
  if isTxBank b then c.txSnap.exponent else c.rxSnap.exponent

def snapEnabled (c : RawConfig) (b : SnapBank) : Bool :=
  (snapExponent c b).isSome && (if b = .rxIps then c.rxSourceIp && c.rxDestIp else true)

def oneRxIp (c : RawConfig) : Bool := c.rxSourceIp != c.rxDestIp

def snapWidth (c : RawConfig) : SnapBank → Nat
  | .txMeta => 64
  | .txHigh | .txLow | .rxHigh | .rxLow => 128
  | .rxMeta => if oneRxIp c then 64 else 8
  | .rxIps => 64

def snapInputWidth (c : RawConfig) : SnapBank → Nat
  | .txMeta => 38
  | .txHigh | .txLow | .rxHigh | .rxLow => 128
  | .rxMeta => if oneRxIp c then 38 else 6
  | .rxIps => 64

def snapMain : SnapBank → SnapBank
  | .txMeta | .txHigh | .txLow => .txMeta
  | _ => .rxMeta

def snapConfig (c : RawConfig) (b : SnapBank) : SnapCircuit where
  raw := {
    storage := "bram", nsamples := (snapExponent c b).getD 8,
    dataWidth := snapWidth c b, dramDimm := 2, dramClock := 250,
    offset := false, circap := false, value := false,
    extArm := b != snapMain b, extCirc := false,
    provideOutputs := false, useDsp48 := true }

structure PackedField where
  width : Nat
  bits : Nat
  deriving DecidableEq, Repr

def bitField (b : Bool) : PackedField := ⟨1, if b then 1 else 0⟩
def wordField (width bits : Nat) : PackedField := ⟨width, bits % 2^width⟩

/-- Gate-level concatenate chain; the earlier field occupies the more significant bits. -/
def concatFields : List PackedField → Nat → Nat
  | [], acc => acc
  | f::fs, acc => concatFields fs (acc * 2^f.width + f.bits % 2^f.width)

def fieldWidth : List PackedField → Nat
  | [] => 0
  | f::fs => f.width + fieldWidth fs

/-- Independent weighted-position formula for the same declared field order. -/
def packedSpec : List PackedField → Nat
  | [] => 0
  | f::fs => (f.bits % 2^f.width) * 2^fieldWidth fs + packedSpec fs

theorem concatenate_contract (fs : List PackedField) (acc : Nat) :
    concatFields fs acc = acc * 2^fieldWidth fs + packedSpec fs := by
  induction fs generalizing acc with
  | nil => simp [concatFields,fieldWidth,packedSpec]
  | cons f fs ih =>
    rw [concatFields,ih]
    simp [fieldWidth,packedSpec,Nat.pow_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

def snapFields (c : RawConfig) (b : SnapBank) (tx : PublicInput) (rx : PublicOutput) :
    List PackedField :=
  match b with
  | .txMeta => [bitField rx.ledUp,bitField rx.ledTx,bitField rx.txAfull,
      bitField rx.txOverflow,bitField tx.txValid,bitField tx.txEof,
      wordField 32 tx.txDestIp.toNat]
  | .txHigh => [wordField 128 (tx.txData.toNat / 2^128)]
  | .txLow => [wordField 128 tx.txData.toNat]
  | .rxMeta =>
      [bitField rx.ledUp,bitField rx.ledRx,bitField rx.rxValid] ++
      (if oneRxIp c then [wordField 32 (if c.rxSourceIp then rx.rxSourceIp.toNat else rx.rxDestIp.toNat)] else []) ++
      [bitField rx.rxEof,bitField rx.rxBadFrame,bitField rx.rxOverrun]
  | .rxHigh => [wordField 128 (rx.rxData.toNat / 2^128)]
  | .rxLow => [wordField 128 rx.rxData.toNat]
  | .rxIps => [wordField 32 rx.rxSourceIp.toNat,wordField 32 rx.rxDestIp.toNat]

theorem snapshot_field_shape (c : RawConfig) (b : SnapBank) (tx : PublicInput) (rx : PublicOutput) :
    fieldWidth (snapFields c b tx rx) = snapInputWidth c b := by
  cases b <;> simp [snapFields,snapInputWidth,fieldWidth,bitField,wordField]
  split <;> simp_all [fieldWidth,wordField,bitField]

def rawSnapData (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) : Nat :=
  concatFields (snapFields c b (u t) (runRx c.pipelineDelay.toNat g t)) 0

def rawSnapSpec (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) : Nat :=
  packedSpec (snapFields c b (u t) (rxSpec c.pipelineDelay.toNat g t))

def rawSnapWrite (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) : Bool :=
  if isTxBank b then (u t).txValid else (runRx c.pipelineDelay.toNat g t).rxValid

def rawSnapTrigger (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) : Bool :=
  if isTxBank b then (u t).txValid && (u t).txEof
    else (runRx c.pipelineDelay.toNat g t).rxValid && (runRx c.pipelineDelay.toNat g t).rxEof

def rawSnapWriteSpec (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) : Bool :=
  if isTxBank b then (u t).txValid else (rxSpec c.pipelineDelay.toNat g t).rxValid

def rawSnapTriggerSpec (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) : Bool :=
  if isTxBank b then (u t).txValid && (u t).txEof
    else (rxSpec c.pipelineDelay.toNat g t).rxValid && (rxSpec c.pipelineDelay.toNat g t).rxEof

abbrev SnapCpu := SnapBank → Nat → Nat
def cpuArm (cpu : SnapCpu) (b : SnapBank) (t : Nat) : Bool :=
  ((cpu b t % 2^32) % 2) != 0

/-- Parent helper registers contribute one clock, bitsnap contributes two.
arm_out fans out combinationally and has no corresponding three-clock delay. -/
def snapshotInput (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) (t : Nat) : SnapInputs where
  data := Casper.SoftwareRegister.delay 2 0
    (Casper.SoftwareRegister.delay 1 0 (rawSnapData c b u g)) t
  dataWidth := snapInputWidth c b
  write := Casper.SoftwareRegister.delay 2 false
    (Casper.SoftwareRegister.delay 1 false (rawSnapWrite c b u g)) t
  trigger := Casper.SoftwareRegister.delay 2 false
    (Casper.SoftwareRegister.delay 1 false (rawSnapTrigger c b u g)) t
  arm := cpuArm cpu (snapMain b) t
  control := cpu b t

def snapshotInputSpec (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) (t : Nat) : SnapInputs where
  data := if 3 ≤ t then rawSnapSpec c b u g (t-3) else 0
  dataWidth := snapInputWidth c b
  write := if 3 ≤ t then rawSnapWriteSpec c b u g (t-3) else false
  trigger := if 3 ≤ t then rawSnapTriggerSpec c b u g (t-3) else false
  arm := (((cpu (snapMain b) t % 2^32) % 2) != 0)
  control := cpu b t

def snapshotRun (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) (t : Nat) : Option SnapState :=
  if snapEnabled c b then some (Casper.Blocks.SnapshotFamily.machineRun
    (snapConfig c b) (snapshotInput c b u g cpu) t) else none

def snapshotObserve (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) (t : Nat) : Option SnapObservation :=
  if snapEnabled c b then some (Casper.Blocks.SnapshotFamily.outputTrace
    (snapConfig c b) (snapshotInput c b u g cpu) t) else none

/-- These equalities characterize every register and every memory location,
not just a trace of an abstract black-box snapshot output. -/
def SnapshotContract (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) : Prop :=
  ∀ b t,
    (snapshotRun c b u g cpu t).map (fun s => s.bank) =
      (if snapEnabled c b then some (Casper.Blocks.SnapshotFamily.equationRun
        (snapConfig c b) (snapshotInputSpec c b u g cpu) t) else none) ∧
    (snapshotRun c b u g cpu t).map (fun s => s.memory) =
      (if snapEnabled c b then some (Casper.Blocks.SnapshotFamily.memorySpec
        (snapConfig c b) (snapshotInputSpec c b u g cpu) t) else none) ∧
    snapshotObserve c b u g cpu t =
      (if snapEnabled c b then some (Casper.Blocks.SnapshotFamily.observationSpec
        (snapConfig c b) t (snapshotInputSpec c b u g cpu t)
        (Casper.Blocks.SnapshotFamily.equationRun
          (snapConfig c b) (snapshotInputSpec c b u g cpu) t)) else none)

theorem raw_snapshot_contract (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (t : Nat) :
    rawSnapData c b u g t = rawSnapSpec c b u g t := by
  simp [rawSnapData,rawSnapSpec,concatenate_contract,runRx_refines]

theorem snapshot_input_contract (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) (t : Nat) :
    snapshotInput c b u g cpu t = snapshotInputSpec c b u g cpu t := by
  by_cases h3 : 3 ≤ t
  · have h2 : 2 ≤ t := by omega
    have h1 : 1 ≤ t - 2 := by omega
    have hs : t - 2 - 1 = t - 3 := by omega
    simp [snapshotInput,snapshotInputSpec,Casper.SoftwareRegister.delay_history,
      raw_snapshot_contract,rawSnapWrite,rawSnapWriteSpec,rawSnapTrigger,
      rawSnapTriggerSpec,runRx_refines,cpuArm,h3,h2,h1,hs]
  · by_cases h2 : 2 ≤ t
    · have h1 : ¬ (1 ≤ t - 2) := by omega
      simp [snapshotInput,snapshotInputSpec,Casper.SoftwareRegister.delay_history,
        raw_snapshot_contract,rawSnapWrite,rawSnapWriteSpec,rawSnapTrigger,
        rawSnapTriggerSpec,runRx_refines,cpuArm,h3,h2,h1]
    · simp [snapshotInput,snapshotInputSpec,Casper.SoftwareRegister.delay_history,
        raw_snapshot_contract,rawSnapWrite,rawSnapWriteSpec,rawSnapTrigger,
        rawSnapTriggerSpec,runRx_refines,cpuArm,h3,h2]

theorem snapshot_contract (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) : SnapshotContract c u g cpu := by
  intro b t
  have hi : snapshotInput c b u g cpu = snapshotInputSpec c b u g cpu := by
    funext k
    exact snapshot_input_contract c b u g cpu k
  simp only [snapshotRun,snapshotObserve,hi]
  cases he : snapEnabled c b
  · simp [he]
  · simp [he,Casper.Blocks.SnapshotFamily.bank_contract,
      Casper.Blocks.SnapshotFamily.public_contract]
    funext a
    exact Casper.Blocks.SnapshotFamily.memory_last_write _ _ t a

theorem snapshot_input_delivery (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) (t : Nat) :
    (snapshotInput c b u g cpu (t+3)).data = rawSnapSpec c b u g t ∧
    (snapshotInput c b u g cpu (t+3)).write = rawSnapWriteSpec c b u g t ∧
    (snapshotInput c b u g cpu (t+3)).trigger = rawSnapTriggerSpec c b u g t := by
  rw [snapshot_input_contract]
  simp [snapshotInputSpec]

/-- All banks have the same delayed data/write/trigger clock. Arm routing remains
undelayed, as explicitly requested by bitsnap_init.m rather than inferred. -/
theorem snapshot_arm_routing (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) (t : Nat) :
    (snapshotInput c b u g cpu t).arm = cpuArm cpu (snapMain b) t ∧
    (snapshotInput c b u g cpu t).control = cpu b t := ⟨rfl,rfl⟩

theorem snapshot_storage_identity (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) (t : Nat) :
    (Casper.Blocks.SnapshotFamily.outputTrace (snapConfig c b)
      (snapshotInput c b u g cpu)
      (t + (Casper.Blocks.SnapshotFamily.plan (snapConfig c b).raw).delayToStorage)).data.origins = [t] := by
  apply Casper.Blocks.SnapshotFamily.storage_identity
  rfl

/-- Translate a child's ghost clock into the external wrapper sample it represents.
Before the three input registers fill there is only zero initialization. -/
def snapshotOrigin (t : Nat) : Option Nat := if 3 ≤ t then some (t-3) else none

theorem snapshot_origin_delivery (t : Nat) : snapshotOrigin (t+3) = some t := by
  simp [snapshotOrigin]

theorem snapshot_origin_unique (t s : Nat)
    (h : snapshotOrigin (t+3) = snapshotOrigin (s+3)) : t = s := by
  simpa [snapshot_origin_delivery] using h

theorem snapshot_origin_order (t s : Nat) (h : t < s) : t+3 < s+3 := by omega

theorem snapshot_disabled (c : RawConfig) (b : SnapBank) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) (t : Nat) (h : snapEnabled c b = false) :
    snapshotRun c b u g cpu t = none ∧ snapshotObserve c b u g cpu t = none := by
  simp [snapshotRun,snapshotObserve,h]

theorem snapshot_bram_only (c : RawConfig) (b : SnapBank) :
    Casper.Blocks.SnapshotFamily.isDram (snapConfig c b).raw = false ∧
    (snapConfig c b).raw.offset = false ∧ (snapConfig c b).raw.circap = false ∧
    (snapConfig c b).raw.value = false ∧ (snapConfig c b).raw.provideOutputs = false := by
  simp [snapConfig,Casper.Blocks.SnapshotFamily.isDram]

/-- Every public snapshot length has exponent 8 to 14; `off` has none. -/
theorem snap_length_exponent_cases (s : SnapLength) :
    s.exponent = none ∨ s.exponent = some 8 ∨ s.exponent = some 9 ∨
    s.exponent = some 10 ∨ s.exponent = some 11 ∨ s.exponent = some 12 ∨
    s.exponent = some 13 ∨ s.exponent = some 14 := by
  cases s <;> decide

theorem snap_exponent_cases (c : RawConfig) (b : SnapBank) :
    snapExponent c b = none ∨ snapExponent c b = some 8 ∨ snapExponent c b = some 9 ∨
    snapExponent c b = some 10 ∨ snapExponent c b = some 11 ∨
    snapExponent c b = some 12 ∨ snapExponent c b = some 13 ∨
    snapExponent c b = some 14 := by
  unfold snapExponent
  split
  · exact snap_length_exponent_cases c.txSnap
  · exact snap_length_exponent_cases c.rxSnap

/-- The three packed bank widths used by the wrapper. -/
theorem snap_width_cases (c : RawConfig) (b : SnapBank) :
    snapWidth c b = 8 ∨ snapWidth c b = 64 ∨ snapWidth c b = 128 := by
  cases b <;> simp only [snapWidth] <;> (try split) <;> simp

/-- Every bank configuration, enabled or not, lies in the accepted snapshot model's
finite-width domain. The tightest case, 16384 samples of width 128, keeps 13 status
bits; the disabled-bank fallback exponent is 8. -/
theorem snapshot_dimension_admissible (c : RawConfig) (b : SnapBank) :
    Casper.Blocks.SnapshotFamily.dimensionIssue (snapConfig c b).raw = none := by
  unfold snapConfig
  rcases snap_exponent_cases c b with h | h | h | h | h | h | h | h <;>
    rcases snap_width_cases c b with hw | hw | hw <;>
    simp only [h, hw] <;> rfl

/-- Processor control for the capture witness: one arm pulse at clock 0, then
neither immediate-trigger nor always-valid mode, on every bank. -/
def snapProductiveCpu : SnapCpu := fun _ t => if t = 0 then 1 else 0

/-- A complete wrapper-level capture on the enabled `tx_snap_low` bank. With an
arm pulse and a TX stream that is valid and end-of-frame from wrapper clock 0,
the composed accepted snapshot controller issues a BRAM write at child clock 6.
The written word carries child label 4, i.e. wrapper sample 1 after the three
input registers, and the next clock commits it to logical memory. -/
theorem snapshot_productive_witness (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (hen : snapEnabled c .txLow = true)
    (hv : ∀ k, (u k).txValid = true) (he : ∀ k, (u k).txEof = true) :
    snapshotObserve c .txLow u g snapProductiveCpu 6 =
      some (Casper.Blocks.SnapshotFamily.outputTrace (snapConfig c .txLow)
        (snapshotInput c .txLow u g snapProductiveCpu) 6) ∧
    (Casper.Blocks.SnapshotFamily.outputTrace (snapConfig c .txLow)
      (snapshotInput c .txLow u g snapProductiveCpu) 6).write = true ∧
    (Casper.Blocks.SnapshotFamily.outputTrace (snapConfig c .txLow)
      (snapshotInput c .txLow u g snapProductiveCpu) 6).data.origins = [4] ∧
    snapshotOrigin 4 = some 1 ∧
    (Casper.Blocks.SnapshotFamily.machineRun (snapConfig c .txLow)
      (snapshotInput c .txLow u g snapProductiveCpu) 7).memory
        ((Casper.Blocks.SnapshotFamily.outputTrace (snapConfig c .txLow)
          (snapshotInput c .txLow u g snapProductiveCpu) 6).address %
            2^Casper.Blocks.SnapshotFamily.sampleBits (snapConfig c .txLow)) =
      Casper.Blocks.SnapshotFamily.narrow
        (Casper.Blocks.SnapshotFamily.dataBits (snapConfig c .txLow))
        (Casper.Blocks.SnapshotFamily.outputTrace (snapConfig c .txLow)
          (snapshotInput c .txLow u g snapProductiveCpu) 6).data := by
  have hd : Casper.Blocks.SnapshotFamily.isDram (snapConfig c .txLow).raw = false :=
    (snapshot_bram_only c .txLow).1
  have ho : (snapConfig c .txLow).raw.offset = false := rfl
  have hcirc :
      Casper.Blocks.SnapshotFamily.effectiveCircular (snapConfig c .txLow).raw = false := rfl
  have hdel :
      (Casper.Blocks.SnapshotFamily.plan (snapConfig c .txLow).raw).delayToStorage = 2 := by
    simp [Casper.Blocks.SnapshotFamily.plan, Casper.Blocks.SnapshotFamily.boolNat, ho, hcirc]
  have htx : isTxBank .txLow = true := rfl
  have hi : snapshotInput c .txLow u g snapProductiveCpu =
      snapshotInputSpec c .txLow u g snapProductiveCpu := by
    funext k
    exact snapshot_input_contract c .txLow u g snapProductiveCpu k
  have hw : (Casper.Blocks.SnapshotFamily.outputTrace (snapConfig c .txLow)
      (snapshotInput c .txLow u g snapProductiveCpu) 6).write = true := by
    rw [hi, Casper.Blocks.SnapshotFamily.public_contract]
    simp [Casper.Blocks.SnapshotFamily.observationSpec,
      Casper.Blocks.SnapshotFamily.equationRun, Casper.Blocks.SnapshotFamily.equationNext,
      snapshotInputSpec, rawSnapWriteSpec, rawSnapTriggerSpec, htx, snapProductiveCpu,
      Casper.Blocks.SnapshotFamily.sourceAddressInput, Casper.Blocks.SnapshotFamily.sourceOffset,
      Casper.Blocks.SnapshotFamily.sourceBasic, Casper.Blocks.SnapshotFamily.sourceWrite,
      Casper.Blocks.SnapshotFamily.sourceTrigger, Casper.Blocks.SnapshotFamily.sourceInit,
      Casper.Blocks.SnapshotFamily.sourceArm, Casper.Blocks.SnapshotFamily.sourceCirc,
      Casper.Blocks.SnapshotFamily.controlBit, Casper.Blocks.SnapshotFamily.sourceRequest,
      Casper.Blocks.SnapshotFamily.sourceWrap, Casper.Blocks.SnapshotFamily.truth,
      Casper.Blocks.SnapshotFamily.flag, Casper.Blocks.SnapshotFamily.scalar,
      hd, ho, hcirc, hv, he]
  have hid := Casper.Blocks.SnapshotFamily.storage_identity (snapConfig c .txLow)
    (snapshotInput c .txLow u g snapProductiveCpu) 4 hd
  rw [hdel] at hid
  have hw' : Casper.Blocks.SnapshotFamily.truth
      ((Casper.Blocks.SnapshotFamily.machineRun (snapConfig c .txLow)
        (snapshotInput c .txLow u g snapProductiveCpu) 6).bank .storageWrite) = true := hw
  refine ⟨by simp [snapshotObserve, hen], hw, hid, by decide, ?_⟩
  exact Casper.Blocks.SnapshotFamily.memory_write_delivery (snapConfig c .txLow) 6
    (snapshotInput c .txLow u g snapProductiveCpu 6)
    (Casper.Blocks.SnapshotFamily.machineRun (snapConfig c .txLow)
      (snapshotInput c .txLow u g snapProductiveCpu) 6) hd hw'

end Casper.Blocks.FortyGbe
