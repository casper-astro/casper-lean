import CasperLean.Candidates

#check Casper.Xeng.family_contract
#check Casper.Xeng.configuration_coverage
#check Casper.Xeng.auto_arbitrary_signed_window
#check Casper.Xeng.baseline_arbitrary_signed_window
#check Casper.Xeng.baseline_postfill_operands
#check Casper.Xeng.baseline_postfill_signed_window
#check Casper.Xeng.baseline_chain_signed_preservation
#check Casper.Xeng.baseline_accumulator_state_history
#check Casper.Xeng.general_public_event_delivery
#check Casper.Xeng.four_public_delivery
#check Casper.Xeng.full_engine_productive_witness

namespace XengClient

example (c : Casper.Xeng.Config) (legal : Casper.Xeng.Legal c)
    (initial : Casper.Xeng.Startup c) (input : Nat → Casper.Xeng.Input c) :
    Casper.Xeng.FamilyContract c initial input (Casper.Xeng.tapTrace c initial input)
      (Casper.Xeng.windowTrace c initial input)
      (CasperLean.Blocks.XengDescramble.Circuit.run (Casper.Xeng.generalConfig c)
        (Casper.Xeng.generalInputs c initial input))
      (Casper.Xeng.execute c initial input) :=
  Casper.Xeng.family_contract c legal initial input

example (c : Casper.Xeng.Config) (legal : Casper.Xeng.Legal c)
    (initial : Casper.Xeng.Startup c) (input : Nat → Casper.Xeng.Input c) (n : Nat) :
    (Casper.Xeng.tapTrace c initial input 0 (n + Casper.Xeng.frameLength c)).endData =
      (input n).ant :=
  Casper.Xeng.feedback_delivery c legal initial input n

example (width extra : Nat) (demux : Casper.Blocks.XengDescramble4Ant.Demux)
    (bram : Bool) (code : Int) (bound : extra + 4 ≤ 2^48) :
    Casper.Xeng.Legal (Casper.Xeng.fourParamWitness width extra demux bram code) :=
  Casper.Xeng.four_param_legal width extra demux bram code bound

example (antennas accumulation : Nat) (positive : 1 ≤ accumulation) :
    Casper.Xeng.Source.autoLoopDelay antennas accumulation +
      Casper.Xeng.Source.tailDelay antennas accumulation = antennas * accumulation :=
  Casper.Xeng.Source.feedback_frame_delay antennas accumulation positive

example (raw : Int) (nonzero : raw ≠ 0) (small : raw < 4) :
    Casper.Xeng.Source.effectiveAnts raw = 4 :=
  Casper.Xeng.Source.effective_clamp raw nonzero small

example :
    Casper.Xeng.Source.descramblerFor 4 = some .fourAnt ∧
    Casper.Xeng.resolve { Casper.Xeng.fallbackDefault with ants := 5 } = .fiveAntennasRejected :=
  ⟨Casper.Xeng.Source.four_ant_branch, Casper.Xeng.five_preflight _ rfl⟩

open Casper.Xeng in
example (r : RawConfig) (c : Config) (hr : resolve r = .resolved c)
    (i : Fin (elements c)) (chunk : Fin c.demux.factor) :
    ∃ w, (writeClocks c)[i.val]? = some w ∧
      w < firstRead c i.val + chunk.val * wordPeriod c ∧
      firstRead c i.val + chunk.val * wordPeriod c < w + frameLength c :=
  every_read_in_range r c hr i chunk

open Casper.Xeng in
example (c : Config) :
    (sourceGraph c).blocks.map Source.Block.id = requiredNodes c ∧
    (sourceGraph c).edges = requiredEdges c :=
  complete_graph c

open Casper.Xeng in
example (bram : Bool) :
    let c := productiveConfig .one bram
    let out := execute c (zeroStartup c) (productiveInput .one bram) 36
    out.valid = true ∧ fourWriterNumerators out.acc =
      some (some ⟨24, false⟩, [1, 0, 1, 0, 1, 0, 1, 0]) :=
  four_full_engine_nonzero_witness bram

open Casper.Xeng in
example (bram : Bool) :
    let c := pacedGeneralConfig bram
    let out := execute c (zeroStartup c) (pacedGeneralInput bram) 60
    out.valid = true ∧ generalOriginWord out.acc =
      some (.written 58 (some 56) 11 0 false, 0x0100010001000100) :=
  general_full_engine_nonzero_witness bram

end XengClient
