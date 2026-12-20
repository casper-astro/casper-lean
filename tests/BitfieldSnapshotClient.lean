import CasperLean.Candidates

namespace Casper.Blocks.BitfieldSnapshot.Client

example (c : CircuitConfig) (u : Nat → Inputs) :
    ∀ t r, (run c u t).bank r =
      SnapshotFamily.equationRun (childConfig c) (inputSpec c u) t r :=
  (full_contract c u).1

example (xs : List Chunk) : pack xs < 2 ^ totalWidth xs := packing_width xs

example (c : RawConfig) : (childRaw c).provideOutputs = false :=
  child_outputs_forced_off c

example (d t : Nat) : pipeline 0 (fun n => n + 1) d (t + d) = t + 1 :=
  pipeline_delivery 0 (fun n => n + 1) d t

example (c : RawConfig) (hl : c.libraryContext = false)
    (hd : SnapshotFamily.isDram c.snapshot = true) :
    sourceResolution c = .dramUnsupported := source_dram_rejected c hl hd

example (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) :
    generatedArmOutput c u t = some (SnapshotFamily.sourceArm (childConfig c) (inputSpec c u t)) ∧
    (plan c.raw).outputChildPort = 1 := named_arm_output_contract c u t

example (names : List String) (hn : names ≠ []) (hd : names.Nodup) :
    checkNamedFields (names.length : Int)
      {names := names, widths := [1], bps := [0], types := [0]} =
      .ok (normalized {names := names, widths := [1], bps := [0], types := [0]}) :=
  arbitrary_distinct_field_count_witness names hn hd

example (master : CircuitConfig) (u : Nat → Inputs)
    (slave : Fin 5 → CircuitConfig) (v : Fin 5 → Nat → Inputs)
    (ext : ∀ i, (childRaw (slave i).raw).extArm = true)
    (quiet : ∀ i t, SnapshotFamily.controlBit (inputSpec (slave i) (v i) t) 0 = 0)
    (wire : ∀ i t, (v i t).arm = armOut master u t) (i : Fin 5) (t : Nat) :
    armOut (slave i) (v i) t = armOut master u t ∧
    SnapshotFamily.sourceInit (run (slave i) (v i) t).bank =
      SnapshotFamily.sourceInit (run master u t).bank :=
  multi_bank_zero_skew_slave_arming master u slave v ext quiet wire i t

end Casper.Blocks.BitfieldSnapshot.Client
