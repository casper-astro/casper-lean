import CasperLean.Candidates

#check Casper.Xeng.family_contract
#check Casper.Xeng.tap_descrambler_widths
#check Casper.Xeng.nonpower_nine_draws
open Casper.Xeng in
#guard [8, 9, 128].map (fun n =>
  let c := fourParamWitness 3 (n - 4) .one false 1
  (componentWidth c, (fourConfig c).laneBits,
    CasperLean.Blocks.XengDescramble.inputWidth (generalConfig c))) =
  [(12, 12, 12), (13, 13, 13), (16, 16, 16)]
-- The audit's four real 9s must stay in their original 13-bit fields.
open Casper.Xeng in
#guard (let c := fourParamWitness 3 5 .one false 1
        let bus : TapBus c := ⟨0, 0, 0, BitVec.ofNat _
          (9 * (2^91 + 2^65 + 2^39 + 2^13)), true, false, none⟩
        let a := generalInput c (fun _ => bus) (fun _ => true) 0
        let b := fourInput c (fun _ => bus) (fun _ => true) 0
        (List.ofFn fun k => (a.acc k).toInt, List.ofFn fun k => (b.acc k).toInt)) =
    ([9, 0, 9, 0, 9, 0, 9, 0], [9, 0, 9, 0, 9, 0, 9, 0])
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
    let out := execute c (zeroStartup c) (productiveInput .one bram) 43
    out.valid = true ∧ fourWriterNumerators out.acc =
      some (some ⟨29, false⟩, [4, 0, 4, 0, 4, 0, 4, 0]) :=
  four_full_engine_nonzero_witness bram

open Casper.Xeng in
example (bram : Bool) :
    let c := pacedGeneralConfig bram
    let out := execute c (zeroStartup c) (pacedGeneralInput bram) 77
    out.valid = true ∧ generalOriginWord out.acc =
      some (.written 51 (some 49) 11 0 false, 0x0800080008000800) :=
  general_full_engine_nonzero_witness bram

end XengClient
