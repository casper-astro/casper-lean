import CasperLean.Candidates

namespace Casper.Blocks.SnapshotFamily.Client
open Casper.Blocks.SnapshotFamily

example (c : CircuitConfig) (u : Nat → Inputs) : traceContract c u (machineRun c u) := full_contract c u
example (c : RawConfig) : PlanContract c (plan c) := plan_contract c
example (c : RawConfig) (h : isDram c = true) : publicPlan c = none :=
  public_dram_rejected c h
example (c : RawConfig) : ((inputRequests c).map PortRequest.index).Nodup :=
  input_requests_unique c
example (c : RawConfig) : ((outputRequests c).map PortRequest.index).Nodup :=
  output_requests_unique c
example (n w : Int) :
    checkDramGeometry n w = .ok (64, n) ↔ 3 ≤ n ∧ n ≤ 27 ∧ w = 64 :=
  dram_geometry_contract n w
example (hi lo : Nat) (hh : hi < 2^64) (hl : lo < 2^64) :
    (narrow 144 ⟨hi*2^72+lo,[]⟩).bits / 2^72 = hi ∧
    (narrow 144 ⟨hi*2^72+lo,[]⟩).bits % 2^64 = lo :=
  (dram_packing_preserves_full_samples hi lo hh hl).2
example (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) (h : isDram c.raw = false) :
    (outputTrace c u (t+(plan c.raw).delayToStorage)).data.origins = [t] :=
  storage_identity c u t h
example (c : CircuitConfig) (u : Nat → Inputs) (ha : c.raw.extArm = true)
    (hc : c.raw.extCirc = true) (a : (u 0).arm = true) (b : (u 0).circular = true)
    (ho : c.raw.offset = true) :
    truth ((machineRun c u 7).bank .stopMode) = true := by
  simpa [ho] using simultaneous_ext_arm_circ_latches_circular_mode c u 0 ha hc a b rfl

end Casper.Blocks.SnapshotFamily.Client
