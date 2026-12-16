import CasperLean.Candidates
import CasperLean.Verification.Audit

namespace Casper.Blocks.FortyGbe.Client

example (c : RawConfig) (u : Nat → PublicInput) (g : Nat → GatewayInput)
    (cpu : SnapCpu) : FamilyContract c u g cpu :=
  family_contract c u g cpu

example (c : ResolvedConfig) (u : Nat → PublicInput) (g : Nat → GatewayInput)
    (cpu : SnapCpu) : FamilyContract c.raw u g cpu :=
  resolved_family_contract c u g cpu

example : maskParameterNames.length = 45 := mask_parameter_count

example (path suffix : String) :
    maskGatewayName path suffix = jasperGatewayName path suffix :=
  gateway_name_agreement path suffix

example (t : Nat) : packetPulse (fun _ => true) (fun _ => true) (t+1) = true :=
  packet_high_counts_each_clock t

example (w t : Nat) : counterRun w (fun _ => false)
    (packetPulse (fun _ => true) (fun _ => true)) (t+1) = t % 2^w :=
  packet_counter_continuous_count w t

example (c : RawConfig) (u : Nat → PublicInput) (g : Nat → GatewayInput) (t : Nat) :
    debugEvent c u g .rxPacket (t+c.pipelineDelay.toNat+1) =
      (((g t).rxValid != 0) && (u t).rxAck && (g t).rxEof) :=
  rx_packet_event_exact c u g t

example (c : RawConfig) (b : SnapBank) :
    Casper.Blocks.SnapshotFamily.dimensionIssue (snapConfig c b).raw = none :=
  snapshot_dimension_admissible c b

#audit_theorems ["Casper.Blocks.FortyGbe.family_contract",
  "Casper.Blocks.FortyGbe.resolved_family_contract",
  "Casper.Blocks.FortyGbe.mask_parameter_count",
  "Casper.Blocks.FortyGbe.snapshot_dimension_admissible",
  "Casper.Blocks.FortyGbe.gateway_name_agreement",
  "Casper.Blocks.FortyGbe.packet_counter_continuous_count",
  "Casper.Blocks.FortyGbe.rx_packet_event_exact",
  "Casper.Blocks.FortyGbe.snapshot_productive_witness"]

end Casper.Blocks.FortyGbe.Client
