import CasperLean.Core.Ports
import CasperLean.Blocks.Ddr4Sim
import CasperLean.Blocks.Ddr4Hardware
import CasperLean.Blocks.Ddr4Interface

/-!
The family theorem joins two separately identified execution boundaries. It does
not equate the zero-valued simulation stub with a functioning DDR4 memory. The
hardware component is the wrapper's binary gate and wiring model, with arbitrary
vendor observations. Source snapshots and the checker establish the separately
reviewed external correspondence; these are not additional logical hypotheses.
-/
namespace Casper.Blocks.Ddr4

/-- Every simulation sample and every local hardware observation meet their
independent public contracts, for arbitrary histories and every finite time. -/
theorem family_contract (cfg : MaskConfig) (history : Nat → Sim.Inputs Payload)
    (users : Nat → Hardware.UserInput) (vendors : Nat → Hardware.VendorObservation)
    (t : Nat) :
    Sim.Contract (Sim.trace cfg history t).outputs ∧
    Hardware.Contract (users t) (vendors t) (Hardware.run users vendors t) := by
  exact ⟨(Sim.trace_contract cfg history t).2.1, Hardware.trace_contract users vendors t⟩

theorem resolved_configuration_contract (cfg : MaskConfig)
    (outs : List (Mask.ResolvedGateway InputPort))
    (ins : List (Mask.ResolvedGateway OutputPort)) (w m : Int) :
    Mask.MaskRelation cfg outs ins (Mask.runMask cfg outs ins) ∧
    (Hardware.resolveConfig (some m) (some w) = .ok (Hardware.plan w m) ↔
      Hardware.WidthAllowed w m) := by
  exact ⟨Mask.runMask_sound cfg outs ins, Hardware.initialize_contract w m⟩

theorem simulation_and_hardware_are_distinct (cfg : MaskConfig) :
    Sim.execute cfg (fun _ => some true) .outVld = some (.boolean false) ∧
    (Hardware.executeControl (Hardware.serviceObservation 1)).appEnable = true := by
  exact ⟨Sim.family_contract cfg _ .outVld, by decide⟩

/-- Width initialization is repaired; receive admission and address aliasing
remain the unchanged source behaviors represented by their original witnesses. -/
theorem remaining_source_counterexamples :
    (Hardware.executeControl {Hardware.serviceObservation 1 with receiveReady := false}).pop = true ∧
    Hardware.shiftedAddress (Hardware.extendUserAddress (BitVec.ofNat 30 (2^29))) =
      Hardware.shiftedAddress (Hardware.extendUserAddress 0) := by
  exact ⟨Hardware.read_with_full_receive_fifo.2, Hardware.generated_address_alias⟩

/-- Exact decoded widths are supplied at the host parser boundary. The mask's
raw width field remains unvalidated by its rename-only callback. -/
def RepairedBackendContract (cfg : MaskConfig) (stem : String) (bindings : Gateway.Bindings)
    (w m : Hardware.ParsedWidth) : Prop :=
  Interface.generateParsed (some m) (some w) stem cfg.fullpath bindings =
    .ok (Interface.fixedArtifactSpec stem cfg.fullpath bindings) ∧
  Hardware.FixedInterfaceCompatible (Interface.fixedArtifactSpec stem cfg.fullpath bindings).plan ∧
  (∀ port, Gateway.candidate cfg.fullpath port = Gateway.maskName cfg.fullpath port) ∧
  (∀ outs ins, Mask.MaskRelation cfg outs ins (Mask.runMask cfg outs ins))

theorem repaired_backend_contract (cfg : MaskConfig) (stem : String) (bindings : Gateway.Bindings)
    (w m : Hardware.ParsedWidth) (h : Hardware.ExactWidth w 512 ∧ Hardware.ExactWidth m 64) :
    RepairedBackendContract cfg stem bindings w m := by
  refine ⟨(Interface.parsed_generation_contract w m stem cfg.fullpath bindings).2 h, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact Gateway.naming_contract cfg.fullpath
  · exact Mask.runMask_sound cfg

/-- Successful generation uses the exact fixed-width interface of the existing
hardware model. Simulation and hardware retain their distinct execution contracts. -/
theorem accepted_generated_family_contract (cfg : MaskConfig) (stem : String)
    (bindings : Gateway.Bindings) (w m : Hardware.ParsedWidth)
    (h : Hardware.ExactWidth w 512 ∧ Hardware.ExactWidth m 64)
    (history : Nat → Sim.Inputs Payload) (users : Nat → Hardware.UserInput)
    (vendors : Nat → Hardware.VendorObservation) (t : Nat) :
    RepairedBackendContract cfg stem bindings w m ∧
    Sim.Contract (Sim.trace cfg history t).outputs ∧
    Hardware.Contract (users t) (vendors t) (Hardware.run users vendors t) := by
  exact ⟨repaired_backend_contract cfg stem bindings w m h,
    family_contract cfg history users vendors t⟩

end Casper.Blocks.Ddr4

namespace Casper.Blocks.Ddr4
namespace Simulink
open Casper.Simulink

def inputs : Ports :=
  ⟨InputPort, fun
    | .din => packed 512
    | .addr => unsignedTy 30
    | .cmd => packed 3
    | .dinMask => packed 64
    | _ => flagTy, false⟩

def outputs : Ports :=
  ⟨OutputPort, fun | .dout => unsignedTy 512 | _ => flagTy, false⟩

def readPins (x : PortFrame inputs) : Sim.Inputs Nat := fun p => some (x.data p).toNat

def bits : Option (Sim.Value Nat) → Nat
  | some (.word512 w) => w.toNat
  | some (.boolean b) => b.toNat
  | _ => 0

/-- The stored simulation graph terminates the command path. -/
def block (cfg : MaskConfig) : SimulinkBlock inputs outputs :=
  ⟨fun x t => ⟨fun p => BitVec.ofNat _ (bits (Sim.execute cfg (readPins (x t)) p)), false⟩⟩

theorem spec (cfg : MaskConfig) (x : Stream inputs) (t : Nat) (p : OutputPort) :
    ((block cfg).run x t).data p = 0 := by
  change BitVec.ofNat _ (bits (Sim.execute cfg (readPins (x t)) p)) = _
  rw [Sim.family_contract cfg _ p]
  cases p with
  | dout => exact congrArg (BitVec.ofNat 512) (BitVec.toNat_zero (w := 512))
  | _ => rfl

end Simulink
end Casper.Blocks.Ddr4
