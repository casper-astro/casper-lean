import CasperLean.Candidates

namespace Casper.DblBuffer.Client

example (c : Casper.DblBuffer.Config) (zero : α)
    (input : Nat → Casper.DblBuffer.Input c.depth α) (event : Nat) :
    Casper.DblBuffer.sourceCircuit zero c.cspLatency input
      (event + c.cspLatency + 2) = some (Casper.DblBuffer.readSpec zero input event) :=
  Casper.DblBuffer.sourceCircuit_delivery c zero input event

example (zero value : α) :
    Casper.DblBuffer.output zero 1
      (Casper.DblBuffer.writeThenRead (0 : Fin 1) true value zero) 4 = some value :=
  Casper.DblBuffer.minimum_configuration_payload zero value true

example (zero : α) (latency : Nat) (input : Nat → Casper.DblBuffer.Input depth α)
    (clock event : Nat) :
    (Casper.DblBuffer.run zero latency input clock).map (fun o => o.readEvent) = some event ↔
      clock = event + latency + 2 :=
  Casper.DblBuffer.read_delivery_bijection zero latency input clock event

#check Casper.DblBuffer.resolveConfig_partition
#check Casper.DblBuffer.resolved_family_complete
#check Casper.DblBuffer.sourceCircuit_contract
#check Casper.DblBuffer.sourceCircuit_prefix
#check Casper.DblBuffer.eventState_eq_expectedCell
#check Casper.DblBuffer.lastWriter_some_iff
#check Casper.DblBuffer.arbitrary_decode_exact
#check Casper.DblBuffer.alternating_delivers_predecessor
#check Casper.DblBuffer.equal_payload_latest_writer
#check Casper.DblBuffer.same_bank_reads_initial

end Casper.DblBuffer.Client
