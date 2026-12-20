import CasperLean.Candidates

namespace Casper.Blocks.FftStageNFamily.Client
open Casper.Blocks.FftStageNFamily

theorem public_contract (c : Config) (policy : Policy) (data : CoefficientData c)
    (input : Nat → Input) : FamilyContract c policy data input (execute c policy data input) :=
  family_contract c policy data input

theorem public_history (c : Config) (policy : Policy) (input : Nat → Input) :
    executeFront c policy input = frontSpecification c policy input :=
  front_history_contract c policy input

theorem public_graph (p : Parameters) (h : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) :
    GraphComplete (effectiveBram p) p.async (sourceNodes p) (sourceWires p) :=
  generated_graph_complete p h

theorem public_format (c : Config) (hf : c.source.floating = true) :
    c.butterfly.source.inputBitWidth = effectiveWidth c.source ∧
    (Casper.ButterflyDirectFamily.outputBusWidth c.butterfly.source).toNat = c.busWidth ∧
    c.butterfly.source.binPtIn = 0 := floating_datapath_agrees c hf

theorem public_single_word (p : Parameters) (h : p.fftStage = p.fftSize) :
    effectiveBram p = false ∧ bramComp p = 0 := one_word_uses_distributed p h

theorem empty_library : resolve libraryDefaults = .empty := library_default_is_empty

theorem clock_delivery (latency event : Nat) (input : Nat → Token) :
    clockDelay latency input zeroToken (event + latency) = input event :=
  registered_delivery latency event input

example (sync en : Nat → Bool) (t : Nat) (hs : sync t = true) :
    syncCounter 8 sync en (t + 1) = 8 := sync_load_priority _ _ _ _ hs

#check asyncDue_eq_saved_syncDelayEn
#check stalled_due_holds
#check stalled_external_gate_suppresses

-- Load while disabled, decrement once, hold at one for two clocks, release.
example :
    let rst := fun t : Nat => t == 0
    let en := fun t : Nat => t == 1 || t == 4
    let count := syncCounter 2 rst en
    (List.range 6).map (fun t => (count t, asyncDue count rst en t && en t)) =
      [(0, false), (2, false), (1, false), (1, false), (1, true), (0, false)] := by
  decide +kernel

end Casper.Blocks.FftStageNFamily.Client
