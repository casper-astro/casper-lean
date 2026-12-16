import CasperLean.Core.Ports
import CasperLean.Blocks.FortyGbeSnapshots

namespace Casper.Blocks.FortyGbe

/-- The independent full resolved-wrapper contract. Quantification includes every
clock, every counter, every enabled snapshot register, every BRAM address and all
processor controls. The external Ethernet engine's responses are unrestricted
inputs; no correctness, fairness or delivery condition is assumed of that engine. -/
def FamilyContract (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) : Prop :=
  (∀ t, runTx (u t) = txSpec (u t)) ∧
  (∀ t, runRx c.pipelineDelay.toNat g t = rxSpec c.pipelineDelay.toNat g t) ∧
  (∀ k t, debugCount c u g k t = (debugLog c u g k t).length % 2^c.counterWidth.toNat) ∧
  (∀ k t, debugCpu c u g k t = debugCpuSpec c u g k t) ∧
  (∀ k t, (debugLog c u g k t).Pairwise (· < ·)) ∧
  SnapshotContract c u g cpu

/-- Complete unbounded-prefix refinement. Invalid raw numerical shapes remain
visible through resolveConfig rather than being erased by the natural adapter. -/
theorem family_contract (c : RawConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) : FamilyContract c u g cpu := by
  obtain ⟨hs,hp,ho⟩ := debug_contract c u g
  exact ⟨fun t => runTx_refines (u t),fun t => runRx_refines _ g t,
    hs,hp,ho,snapshot_contract c u g cpu⟩

/-- The supported resolved family, with raw signed parameters and all metadata
retained by the configuration adapter. The only hypothesis is shape validity. -/
theorem resolved_family_contract (c : ResolvedConfig) (u : Nat → PublicInput)
    (g : Nat → GatewayInput) (cpu : SnapCpu) : FamilyContract c.raw u g cpu :=
  family_contract c.raw u g cpu

/-- A productive counter witness for every positive debug word width, independent
of data payloads. Retaining event clock zero exposes dropped first events. -/
theorem positive_counter_witness (w : Nat) (h : 0 < w) :
    counterRun w (fun _ => false) (fun _ => true) 1 = 1 ∧
    eventLog (fun _ => false) (fun _ => true) 1 = [0] := by
  have hp : 1 < 2^w := by
    cases w with
    | zero => omega
    | succ n =>
      have hpos := Nat.two_pow_pos n
      simp only [Nat.pow_succ]
      omega
  simp [counterRun,counterClock,eventLog,Nat.mod_eq_of_lt hp]

end Casper.Blocks.FortyGbe

namespace Casper.Blocks.FortyGbe
namespace Simulink
open Casper.Simulink

inductive InPin where
  | rst | txData | txValid | txDestIp | txDestPort | txEof | rxAck | rxOverrunAck | debugRst

inductive OutPin where
  | ledUp | ledRx | ledTx | txAfull | txOverflow | rxData | rxValid | rxSourceIp | rxSourcePort
  | rxEof | rxBadFrame | rxOverrun | rxDestIp | rxDestPort

def inputs : Ports :=
  ⟨InPin, fun
    | .txData => unsignedTy 256
    | .txDestIp => unsignedTy 32
    | .txDestPort => unsignedTy 16
    | _ => flagTy, true⟩

def outputs : Ports :=
  ⟨OutPin, fun
    | .rxData => unsignedTy 256
    | .rxSourceIp | .rxDestIp => unsignedTy 32
    | .rxSourcePort | .rxDestPort => unsignedTy 16
    | _ => flagTy, true⟩

def readPins (x : PortFrame inputs) : PublicInput :=
  ⟨(x.data .rst).getLsbD 0, x.data .txData, (x.data .txValid).getLsbD 0, x.data .txDestIp,
    x.data .txDestPort, (x.data .txEof).getLsbD 0, (x.data .rxAck).getLsbD 0,
    (x.data .rxOverrunAck).getLsbD 0, (x.data .debugRst).getLsbD 0⟩

def frame (pulse : Bool) (o : PublicOutput) : PortFrame outputs where
  data
    | .ledUp => BitVec.ofBool o.ledUp
    | .ledRx => BitVec.ofBool o.ledRx
    | .ledTx => BitVec.ofBool o.ledTx
    | .txAfull => BitVec.ofBool o.txAfull
    | .txOverflow => BitVec.ofBool o.txOverflow
    | .rxData => o.rxData
    | .rxValid => BitVec.ofBool o.rxValid
    | .rxSourceIp => o.rxSourceIp
    | .rxSourcePort => o.rxSourcePort
    | .rxEof => BitVec.ofBool o.rxEof
    | .rxBadFrame => BitVec.ofBool o.rxBadFrame
    | .rxOverrun => BitVec.ofBool o.rxOverrun
    | .rxDestIp => o.rxDestIp
    | .rxDestPort => o.rxDestPort
  pulse := pulse

/-- The clock marker follows the receive pipeline. TX and RX are independent. -/
def marker (d : Nat) (x : Stream inputs) (t : Nat) : Bool :=
  ((rxOrigin d t).map (pulses x)).getD false

def block (c : RawConfig) (g : Nat → GatewayInput) : SimulinkBlock inputs outputs :=
  ⟨fun x t => frame (marker c.pipelineDelay.toNat x t) (runAt c.pipelineDelay.toNat (readPins ∘ x) g t).2⟩

theorem spec (c : RawConfig) (g : Nat → GatewayInput) (cpu : SnapCpu) (x : Stream inputs) :
    FamilyContract c (readPins ∘ x) g cpu ∧
    ∀ t, (block c g).run x t = frame (marker c.pipelineDelay.toNat x t) (rxSpec c.pipelineDelay.toNat g t) := by
  have h := family_contract c (readPins ∘ x) g cpu
  exact ⟨h, fun t => congrArg (frame (marker c.pipelineDelay.toNat x t)) (h.2.1 t)⟩

theorem sync (c : RawConfig) (g : Nat → GatewayInput) :
    SyncContract (block c g) c.pipelineDelay.toNat := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change marker c.pipelineDelay.toNat x t = _
  rw [marker, origin_history, shift]
  split <;> rfl

end Simulink
end Casper.Blocks.FortyGbe
