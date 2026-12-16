import CasperLean.Candidates

namespace I2cInterfaceClient
open Casper.Blocks.I2cInterface

theorem public_complete (c : Config) (s : State) (input : Nat → Input) :
    PlanContract c (generatePlan c) ∧ TraceSpec s input (stateAt s input) :=
  ⟨(complete_contract c s input).1, (complete_contract c s input).2.1⟩

theorem public_driven_error (s : State) : (observe s).error = some false :=
  (outputs_and_driven_error s).1

theorem public_all_indices (c : Config) :
    IndexPartition c.sdaIndex ∧ IndexPartition c.sclIndex :=
  ⟨(configuration_partition c).1, (configuration_partition c).2.1⟩

theorem public_byte_lineage (s : State) (input : Nat → Input) (n : Nat) :
    LineageConsistent (stateAt s input n).byte
      (lineageAt s.byte (childInputHistory s input) n) :=
  top_byte_lineage_consistent s input n

theorem public_enabled_read_delivery :
    (byteClosedRun byteReadScript 409 byteClosedReady).sr = 255 :=
  byte_closed_read_delivery.2.2.1

end I2cInterfaceClient
