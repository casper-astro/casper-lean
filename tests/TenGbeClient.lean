import CasperLean.Candidates

namespace Casper.Blocks.TenGbe.Client

example (r : RawConfig) (h : ResolvedDomain r) (convertLatency andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (reset : Nat → Bool) (t : Nat) :
    runFamily r convertLatency andLatency tx rx reset t =
      .ok (familySpecification r convertLatency andLatency tx rx reset t) :=
  family_contract r h convertLatency andLatency tx rx reset t

example (r : RawConfig) : resolveConfig r = .ok r ↔ ResolvedDomain r :=
  configuration_partition r

example (cfg : DebugConfig) (i : Nat → DebugInput) (k : CounterKind) (t : Nat) :
    debugValue cfg i k t = debugContract cfg i k t := debug_contract cfg i k t

example (valid eof : Nat → Bool) (k : Nat) (hv : valid k = true) (he : eof k = true) :
    packetEnable valid eof (k + 1) = true := packet_every_accepted_eof valid eof k hv he

example (valid eof ack : Nat → Bool) (k : Nat) :
    rxPacketEnable valid eof ack (k + 1) = true ↔
      valid k = true ∧ eof k = true ∧ ack k = true :=
  rx_packet_accepted_identity valid eof ack k

example (path suffix : String) :
    jasperGatewayName path suffix = matlabGatewayName path suffix := gateway_names_agree path suffix

example :
    packetEnable (fun _ => true) (fun _ => true) 0 = false ∧
    packetEnable (fun _ => true) (fun _ => true) 1 = true ∧
    packetEnable (fun _ => true) (fun _ => true) 2 = true := packet_consecutive_eof_witness

example :
    requestedSnapshotReference ∉ scopesLibraryBlocks ∧
    forwardedSnapshotReference = "casper_library_scopes/bitfield_snapshot" ∧
    forwardedSnapshotReference ∈ scopesLibraryBlocks :=
  snapshot_forwarding_table

example (s : SnapshotLength) (andLatency : Nat)
    (tx : Nat → TxInput) (rx : Nat → RxInput) (t : Nat) :
    runSnapshot (rxSnapshotRequest s) andLatency tx rx t = rxSnapshotSpec andLatency rx t ∧
    runSnapshot (txSnapshotRequest s) andLatency tx rx t =
      txSnapshotSpec andLatency tx rx t :=
  ⟨rx_snapshot_refinement s andLatency tx rx t, tx_snapshot_refinement s andLatency tx rx t⟩

end Casper.Blocks.TenGbe.Client
