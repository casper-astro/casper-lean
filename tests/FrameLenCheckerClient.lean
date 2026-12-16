/- Public submitted-family client for the sealed `frame_len_checker` contract.
-/
import CasperLean.Candidates

open Casper.HW
open Casper.Blocks.FrameLenChecker

#check @Casper.Blocks.FrameLenChecker.complete_contract
#check @Casper.Blocks.FrameLenChecker.integer_complete
#check @Casper.Blocks.FrameLenChecker.resolution_complete
#check @Casper.Blocks.FrameLenChecker.configuration_coverage
#check @Casper.Blocks.FrameLenChecker.state_contract
#check @Casper.Blocks.FrameLenChecker.optional_state
#check @Casper.Blocks.FrameLenChecker.frame_progress
#check @Casper.Blocks.FrameLenChecker.accepted_frame
#check @Casper.Blocks.FrameLenChecker.bounded_exact
#check @Casper.Blocks.FrameLenChecker.terminal_reset
#check @Casper.Blocks.FrameLenChecker.stalled
#check @Casper.Blocks.FrameLenChecker.event_identity
#check @Casper.Blocks.FrameLenChecker.productive_witness
#check @Casper.Blocks.FrameLenChecker.run_productive_witness
#check @Casper.Blocks.FrameLenChecker.resolved_run_witness
#check @Casper.Blocks.FrameLenChecker.wrong_length_witness
#check @Casper.Blocks.FrameLenChecker.periodic_run_witness
#check @Casper.Blocks.FrameLenChecker.wraparound_alias
#check @Casper.Blocks.FrameLenChecker.prefix_consistency
#check @Casper.Blocks.FrameLenChecker.optional_complete
#check @Casper.Blocks.FrameLenChecker.wordContract
#check @Casper.Blocks.FrameLenChecker.wordOpen
#check @Casper.Blocks.FrameLenChecker.outputTrace_word
#check @Casper.Blocks.FrameLenChecker.countTrace_word
#check @Casper.Blocks.FrameLenChecker.terminalTrace_word
#check @Casper.Blocks.FrameLenChecker.wordContract_shape
#check @Casper.Blocks.FrameLenChecker.wordContract_absorbing
#check @Casper.Blocks.FrameLenChecker.wordContract_boolean
#check @Casper.Blocks.FrameLenChecker.drawing_structure
#check @Casper.Blocks.FrameLenChecker.output_metadata
#check @Casper.Blocks.FrameLenChecker.missing_input_absorbing
#check @Casper.Blocks.FrameLenChecker.event_membership
#check @Casper.Blocks.FrameLenChecker.no_duplicate_errors
#check @Casper.Blocks.FrameLenChecker.error_events_ordered
#check @Casper.Blocks.FrameLenChecker.boundary_witnesses

example (w : Nat) (threshold : Int) (input : Nat → Input) (T : Nat) :
    (drawing w threshold).run (inputs input T) T =
      #[stream T (fun t => some (bit (errorSpec w threshold input t)))] :=
  complete_contract w threshold input T

example (w : Nat) (threshold : Int) (ins : Array (Array (Option TV))) (T : Nat) :
    (drawing w threshold).run ins T =
      #[stream T (wordContract w threshold (readInput ins))] :=
  optional_complete w threshold ins T

example (n : Int) (hn : 0 < n) (fuel T : Nat) (input : Nat → Input) :
    Netlist.sem fuel (frameLenChecker n) (inputs input T) T =
      #[stream T (fun t => some (bit (terminal (input t) &&
        decide (openWords input t % 2^width n.toNat ≠ n.toNat-1))))] :=
  integer_complete n hn fuel T input

example (w : Nat) (threshold : Int) (ins : Array (Array (Option TV))) (T : Nat) :
    ((drawing w threshold).run ins T).size = 1 ∧
      (((drawing w threshold).run ins T)[0]?.getD #[]).size = T+1 :=
  run_shape w threshold ins T

example : frameLenChecker 0 =
    .error "frame_len_checker: mask logarithm has no finite real width" :=
  frameLenChecker_nonpositive 0 (by decide)

example (n : Nat) (hn : 0 < n) (input : Nat → Input) (t : Nat)
    (last : terminal (input t) = true) :
    errorSpec (width n) ((n : Int)-1) input t = false ↔
      (openWords input t + 1) % 2^width n = n :=
  completed_frame n hn input t last

