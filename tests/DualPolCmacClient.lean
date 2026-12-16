import CasperLean.Candidates

namespace Casper.DualPolCmac.Client

example (c : Casper.DualPolCmac.Config) (initial : Casper.DualPolCmac.Startup c)
    (input : Nat → Casper.DualPolCmac.Input c) :
    Casper.DualPolCmac.FamilyContract c initial input :=
  Casper.DualPolCmac.family_contract c initial input

example (c : Casper.DualPolCmac.Config) (initial : Casper.DualPolCmac.Startup c)
    (input : Nat → Casper.DualPolCmac.Input c) (t : Nat) :
    Casper.DualPolCmac.execute c initial input (t + 2) =
      Casper.DualPolCmac.specification c initial input t :=
  Casper.DualPolCmac.public_output_contract c initial input t

example (c : Casper.DualPolCmac.Config) (initial : Casper.DualPolCmac.Startup c)
    (input : Nat → Casper.DualPolCmac.Input c) (t : Nat) :
    Casper.DualPolCmac.executeWired c initial input (t + 2) =
      Casper.DualPolCmac.specification c initial input t :=
  Casper.DualPolCmac.wired_public_contract c initial input t

example (n width m d : Nat) (point : Int) (i : Casper.Cmac.MultiplierImplementation)
    (hn : 0 < n) (hl : 0 < m + d) :
    Casper.DualPolCmac.Legal (Casper.DualPolCmac.witnessConfig n width m d point i) :=
  Casper.DualPolCmac.legal_witness n width m d point i hn hl

example (c : Casper.DualPolCmac.Config) (initial : Casper.DualPolCmac.Startup c)
    (input : Nat → Casper.DualPolCmac.Input c) (hn : 0 < c.accLen) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      Casper.DualPolCmac.resetStream c input t = true ∧
      (Casper.DualPolCmac.execute c initial input (t + 2)).validOut = true :=
  Casper.DualPolCmac.local_event_progress c initial input hn deadline

example :
    Casper.Cmac.outputPoint (Casper.DualPolCmac.childConfig
      {Casper.DualPolCmac.defaultConfig with binPtIn := 0}) = 6 :=
  Casper.DualPolCmac.bin_point_defect_witness.1

example (r : Casper.DualPolCmac.RawConfig) (h : r.addLatency + r.mulLatency = 0) :
    Casper.DualPolCmac.callerResolve r = .error "casper:cmacLatency" :=
  Casper.DualPolCmac.zero_sum_rejected r h

example (a b : Int × Int) :
    Casper.Cmac.multiplyNetwork a b = Casper.Cmac.complexMul a (Casper.Cmac.conjugate b) ∧
    Casper.Cmac.visibility a b = (a.1 * b.1 + a.2 * b.2, a.2 * b.1 - a.1 * b.2) :=
  Casper.DualPolCmac.polarization_and_conjugation_witness.1 a b

example (hash : Casper.Cmac.Mask.Value → Int) (oldKey : List Casper.Cmac.Mask.Value) :
    Casper.Cmac.Mask.sameState (Casper.Cmac.Mask.writeState false hash (Casper.Cmac.Mask.cells oldKey) oldKey) hash oldKey = true ∧
    (∀ h' k',
      Casper.Cmac.Mask.sameState (Casper.DualPolCmac.Mask.invalidateState (Casper.Cmac.Mask.writeState false hash (Casper.Cmac.Mask.cells oldKey) oldKey)) h' k' = false ∧
      Casper.Cmac.Mask.sameStateExact (Casper.DualPolCmac.Mask.invalidateState (Casper.Cmac.Mask.writeState false hash (Casper.Cmac.Mask.cells oldKey) oldKey)) h' k' = false) :=
  Casper.DualPolCmac.Mask.populated_cache_hit_then_invalidate_misses hash oldKey

end Casper.DualPolCmac.Client
