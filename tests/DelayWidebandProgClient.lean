import CasperLean.Candidates

namespace Casper.DelayWidebandProg.PublicClient

open Casper.DelayWidebandProg

example (c : RuntimeConfig) (hc : SourceLegal c) (zero : α)
    (seed : Seed α) (xs : Nat → Input α) (t : Nat) :
    controlRun c seed.control xs t = controlSpec c seed.control xs t ∧
    (∀ lane, bankOutput c zero seed xs t lane = bankSpec c zero seed xs t lane) ∧
    (outputAt c zero seed xs t).sync = (contract c zero seed xs t).sync ∧
    (outputAt c zero seed xs t).valid = (contract c zero seed xs t).valid ∧
    ∀ lane, lane < lanes c →
      (outputAt c zero seed xs t).data lane = (contract c zero seed xs t).data lane :=
  full_contract c hc zero seed xs t

example (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t : Nat) (ht : syncLatency c + c.n ≤ t) :
    (outputAt c zero seed xs t).sync = (xs (t - (syncLatency c + c.n))).sync :=
  sync_after_fill c zero seed xs t ht

example (raw : SourceRawConfig) (outcome : SourceOutcome) :
    sourceClassify raw = outcome ↔ SourceOutcomeMeaning raw outcome :=
  (source_configuration_partition raw outcome).1

example (c : RuntimeConfig) (hc : SourceLegal c) (zero : α)
    (data : Nat → Nat → α) (sync enable : Nat → Bool) (t lane : Nat)
    (hl : lane < lanes c) :
    (outputAt c zero (productiveSeed c) (productiveInputs data sync enable)
      (t + 1 + c.bramLatency + c.n)).data lane =
        some (inputSample (productiveInputs data sync enable) t lane) :=
  (productive_public c hc zero data sync enable t lane hl).1

example (r : SourceRawConfig) (h : sourceClassify r = .populated) :
    0 < (sourceRuntimeConfig r).ramBits := (positive_slice_width r h).1

example (c : RuntimeConfig) (j : Nat) (h : j < lanes c) :
    bankNode c j ∈ (generatedGraph c).nodes := (source_lane_inventory c j h).1

example (r : SourceRawConfig) (h : sourceClassify r = .cached) :
    validate r = none ∧ preflight r.retry (stateArgs r) = none ∧ bramHit r = true :=
  (source_cached_iff r).mp h

example (xs : Nat → Input Nat) (s : ControlState) (c : RuntimeConfig) (t : Nat) :
    (controlRun c s xs (t+1)).delayReg =
      if (xs t).load then (xs t).delay else (controlRun c s xs t).delayReg :=
  load_strobe c s xs t

end Casper.DelayWidebandProg.PublicClient
