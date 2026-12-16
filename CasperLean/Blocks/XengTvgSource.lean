import CasperLean.Blocks.XengTvg

/-! Byte-pinned external-source inventory for casper_library_correlator/xeng_tvg.
These literals record the inspected parent drawing. Their finite structural
checks do not establish vendor execution or a general Netlist.run equivalence.
The family checker compares these constants with the pinned SLX snapshots. -/

namespace Casper.Blocks.XengTvg

def sourceBlockNames : List String := [
  "tvg_sel",
  "sync",
  "data_in",
  "valid_in",
  "Concat1",
  "Concat2",
  "Constant",
  "Constant1",
  "Constant10",
  "Constant11",
  "Constant12",
  "Constant13",
  "Constant2",
  "Constant3",
  "Constant4",
  "Constant5",
  "Constant6",
  "Constant7",
  "Constant8",
  "Constant9",
  "Counter",
  "Counter1",
  "Counter2",
  "Counter3",
  "Counter4",
  "Delay1",
  "Delay10",
  "Delay2",
  "Delay3",
  "Delay4",
  "Delay5",
  "Delay6",
  "Delay7",
  "Delay8",
  "Delay9",
  "From1",
  "From2",
  "Goto",
  "Mux1",
  "Mux2",
  "Mux3",
  "Mux4",
  "Reinterpret",
  "Reinterpret1",
  "Reinterpret2",
  "Reinterpret3",
  "Relational",
  "Slice10",
  "Slice11",
  "Slice2",
  "Slice3",
  "Slice4",
  "Slice5",
  "Slice6",
  "Slice7",
  "Slice8",
  "Slice9",
  "ant_edge",
  "edge2",
  "tv0",
  "tv1",
  "tv2",
  "tv3",
  "tv4",
  "tv5",
  "tv6",
  "tv7",
  "sync_out",
  "data_out",
  "valid_out"]

def sourceConnections : List (Nat × Nat × Nat × Nat) := [
  (744, 1, 755, 1),
  (752, 1, 746, 1),
  (729, 1, 756, 3),
  (753, 1, 756, 1),
  (756, 1, 752, 1),
  (721, 1, 756, 2),
  (748, 1, 787, 1),
  (736, 1, 803, 1),
  (737, 1, 804, 1),
  (726, 1, 805, 1),
  (727, 1, 806, 1),
  (728, 1, 807, 1),
  (730, 1, 802, 1),
  (725, 1, 801, 1),
  (763, 1, 723, 4),
  (762, 1, 723, 3),
  (761, 1, 723, 2),
  (760, 1, 723, 1),
  (732, 1, 763, 1),
  (733, 1, 762, 1),
  (734, 1, 761, 1),
  (735, 1, 760, 1),
  (799, 1, 759, 3),
  (766, 1, 757, 9),
  (765, 1, 757, 8),
  (774, 1, 757, 7),
  (773, 1, 757, 6),
  (772, 1, 757, 5),
  (771, 1, 757, 4),
  (770, 1, 757, 3),
  (807, 1, 766, 1),
  (806, 1, 765, 1),
  (805, 1, 774, 1),
  (804, 1, 773, 1),
  (803, 1, 772, 1),
  (802, 1, 771, 1),
  (801, 1, 770, 1),
  (740, 1, 757, 1),
  (768, 1, 757, 2),
  (757, 1, 758, 5),
  (724, 1, 800, 1),
  (800, 1, 768, 1),
  (759, 1, 751, 1),
  (759, 1, 738, 1),
  (719, 1, 759, 2),
  (742, 1, 769, 1),
  (769, 1, 799, 1),
  (754, 1, 759, 1),
  (764, 1, 744, 1),
  (747, 1, 758, 3),
  (751, 1, 740, 1),
  (751, 1, 743, 1),
  (751, 1, 741, 1),
  (751, 1, 739, 1),
  (743, 1, 750, 1),
  (741, 1, 722, 4),
  (741, 1, 722, 2),
  (723, 1, 758, 4),
  (731, 1, 764, 2),
  (749, 1, 758, 1),
  (718, 1, 764, 1),
  (718, 1, 749, 1),
  (746, 1, 748, 1),
  (758, 1, 786, 1),
  (745, 1, 758, 2),
  (720, 1, 745, 1),
  (750, 1, 785, 1),
  (722, 1, 747, 1),
  (767, 1, 798, 1),
  (738, 1, 767, 1),
  (798, 1, 741, 2),
  (798, 1, 739, 2),
  (798, 1, 740, 2),
  (739, 1, 722, 3),
  (739, 1, 722, 1)]

def configurationDefaults : Int × Int × Int := (2, 5, 15)

def sourceDelays : List (String × Nat) := [("Delay1", 1), ("Delay10", 1), ("Delay2", 2), ("Delay3", 1), ("Delay4", 1), ("Delay5", 1), ("Delay6", 1), ("Delay7", 1), ("Delay8", 1), ("Delay9", 1)]

def sourceMuxLatencies : List (String × Nat) := [("Mux1", 0), ("Mux2", 1), ("Mux3", 1), ("Mux4", 0)]

def sourceMask : List String := ["ant_bits", "x_int_bits", "sync_period"]

def sourcePorts : List (String × Nat × String) :=
  [("tvg_sel", 1, "ufix_2_0"), ("sync", 2, "Boolean"), ("data_in", 3, "Inherited"),
   ("valid_in", 4, "Boolean"), ("sync_out", 1, "Boolean"),
   ("data_out", 2, "Resolved by the data mux"), ("valid_out", 3, "Boolean")]

def controlTags : List (String × String) :=
  [("Goto", "use_tvg"), ("From1", "use_tvg"), ("From2", "use_tvg")]

/-- The ordered mask, the actual input/output numbering and the default instance. -/
theorem documented_interface :
    sourceMask = ["ant_bits", "x_int_bits", "sync_period"] ∧
    configurationDefaults = (2, 5, 15) ∧
    defaultConfig = ⟨2, 5, 15, ⟨16, 0, false⟩, 1⟩ ∧
    sourcePorts = [("tvg_sel", 1, "ufix_2_0"), ("sync", 2, "Boolean"),
      ("data_in", 3, "Inherited"), ("valid_in", 4, "Boolean"), ("sync_out", 1, "Boolean"),
      ("data_out", 2, "Resolved by the data mux"), ("valid_out", 3, "Boolean")] ∧
    sourceBlockNames.take 4 ++ sourceBlockNames.drop 67 = sourcePorts.map Prod.fst := by decide

/-- Group the pipeline inventory by path and check local Goto/From routing. -/
theorem pipeline_inventory :
    sourceDelays = [("Delay1", 1), ("Delay10", 1), ("Delay2", 2), ("Delay3", 1),
      ("Delay4", 1), ("Delay5", 1), ("Delay6", 1), ("Delay7", 1), ("Delay8", 1),
      ("Delay9", 1)] ∧
    sourceMuxLatencies = [("Mux1", 0), ("Mux2", 1), ("Mux3", 1), ("Mux4", 0)] ∧
    controlTags = [("Goto", "use_tvg"), ("From1", "use_tvg"), ("From2", "use_tvg")] := by decide

/-- The drawing orders SIDs 718–774, then the two edge detectors and eight
registers, then outputs 785–787. Decode every numeric endpoint in that order. -/
def sourceName (sid : Nat) : String :=
  let index := if 718 ≤ sid ∧ sid ≤ 774 then sid - 718
    else if 798 ≤ sid ∧ sid ≤ 807 then sid - 798 + 57
    else if 785 ≤ sid ∧ sid ≤ 787 then sid - 785 + 67 else 70
  sourceBlockNames[index]?.getD ""

def namedWires : List (String × Nat × String × Nat) :=
  sourceConnections.map fun (s, i, d, j) => (sourceName s, i, sourceName d, j)

/-- A routing change must fail elaboration even if it preserves the graph size.
The reference is expressed in signal names independently of numeric SIDs. -/
theorem signal_routes :
    sourceBlockNames.length = 70 ∧ sourceConnections.length = 75 ∧
    namedWires = [
      ("Delay10", 1, "Goto", 1),
      ("Delay9", 1, "Delay3", 1),
      ("Constant13", 1, "Mux1", 3),
      ("From1", 1, "Mux1", 1),
      ("Mux1", 1, "Delay9", 1),
      ("valid_in", 1, "Mux1", 2),
      ("Delay5", 1, "valid_out", 1),
      ("Constant8", 1, "tv3", 1),
      ("Constant9", 1, "tv4", 1),
      ("Constant10", 1, "tv5", 1),
      ("Constant11", 1, "tv6", 1),
      ("Constant12", 1, "tv7", 1),
      ("Constant2", 1, "tv2", 1),
      ("Constant1", 1, "tv1", 1),
      ("Reinterpret3", 1, "Concat2", 4),
      ("Reinterpret2", 1, "Concat2", 3),
      ("Reinterpret1", 1, "Concat2", 2),
      ("Reinterpret", 1, "Concat2", 1),
      ("Constant4", 1, "Reinterpret3", 1),
      ("Constant5", 1, "Reinterpret2", 1),
      ("Constant6", 1, "Reinterpret1", 1),
      ("Constant7", 1, "Reinterpret", 1),
      ("edge2", 1, "Mux4", 3),
      ("Slice11", 1, "Mux2", 9),
      ("Slice10", 1, "Mux2", 8),
      ("Slice9", 1, "Mux2", 7),
      ("Slice8", 1, "Mux2", 6),
      ("Slice7", 1, "Mux2", 5),
      ("Slice6", 1, "Mux2", 4),
      ("Slice5", 1, "Mux2", 3),
      ("tv7", 1, "Slice11", 1),
      ("tv6", 1, "Slice10", 1),
      ("tv5", 1, "Slice9", 1),
      ("tv4", 1, "Slice8", 1),
      ("tv3", 1, "Slice7", 1),
      ("tv2", 1, "Slice6", 1),
      ("tv1", 1, "Slice5", 1),
      ("Counter2", 1, "Mux2", 1),
      ("Slice3", 1, "Mux2", 2),
      ("Mux2", 1, "Mux3", 5),
      ("Constant", 1, "tv0", 1),
      ("tv0", 1, "Slice3", 1),
      ("Mux4", 1, "Delay8", 1),
      ("Mux4", 1, "Counter", 1),
      ("sync", 1, "Mux4", 2),
      ("Counter4", 1, "Slice4", 1),
      ("Slice4", 1, "edge2", 1),
      ("From2", 1, "Mux4", 1),
      ("Relational", 1, "Delay10", 1),
      ("Delay4", 1, "Mux3", 3),
      ("Delay8", 1, "Counter2", 1),
      ("Delay8", 1, "Delay1", 1),
      ("Delay8", 1, "Counter3", 1),
      ("Delay8", 1, "Counter1", 1),
      ("Delay1", 1, "Delay7", 1),
      ("Counter3", 1, "Concat1", 4),
      ("Counter3", 1, "Concat1", 2),
      ("Concat2", 1, "Mux3", 4),
      ("Constant3", 1, "Relational", 2),
      ("Delay6", 1, "Mux3", 1),
      ("tvg_sel", 1, "Relational", 1),
      ("tvg_sel", 1, "Delay6", 1),
      ("Delay3", 1, "Delay5", 1),
      ("Mux3", 1, "data_out", 1),
      ("Delay2", 1, "Mux3", 2),
      ("data_in", 1, "Delay2", 1),
      ("Delay7", 1, "sync_out", 1),
      ("Concat1", 1, "Delay4", 1),
      ("Slice2", 1, "ant_edge", 1),
      ("Counter", 1, "Slice2", 1),
      ("ant_edge", 1, "Counter3", 2),
      ("ant_edge", 1, "Counter1", 2),
      ("ant_edge", 1, "Counter2", 2),
      ("Counter1", 1, "Concat1", 3),
      ("Counter1", 1, "Concat1", 1)] := by decide

end Casper.Blocks.XengTvg
