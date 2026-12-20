import Std

/-!
# Pinned dual-polarization CMAC source structure

Exact catalog: `casper_library_correlator/dual_pol_cmac`.
Source commit: `e34036bdf1b0abb6ae836053ebd91ffd550894d4`.
This module proves finite properties of the represented source graph. The
fail-closed source checker binds these inventories to the archived XML bytes.
The four child templates represent direct CMAC graphs after normalizing SIDs;
recursive XML subtree agreement is separately checked as external source evidence.
No theorem here executes MATLAB callbacks or System Generator primitives.
-/

namespace Casper.DualPolCmac.Source

structure Endpoint where
  sid : Nat
  port : Nat
  deriving DecidableEq, BEq, Repr

structure Wire where
  src : Endpoint
  dst : Endpoint
  deriving DecidableEq, BEq, Repr

def endpoint (sid port : Nat) : Endpoint := ⟨sid, port⟩

def wire (source sourcePort target targetPort : Nat) : Wire :=
  ⟨endpoint source sourcePort, endpoint target targetPort⟩

structure Node where
  sid : Nat
  name : String
  kind : String
  inputs : Nat
  outputs : Nat
  deriving DecidableEq, BEq, Repr

/-- Every direct block, including constants, terminators and public ports. -/
def parentNodes : List Node :=
[ ⟨815, "a1", "Inport", 0, 1⟩,
    ⟨816, "a2", "Inport", 0, 1⟩,
    ⟨817, "acc_in", "Inport", 0, 1⟩,
    ⟨818, "sync", "Inport", 0, 1⟩,
    ⟨819, "valid_in", "Inport", 0, 1⟩,
    ⟨820, "Concat", "Concat", 4, 1⟩,
    ⟨821, "Constant1", "Constant", 0, 1⟩,
    ⟨822, "Constant2", "Constant", 0, 1⟩,
    ⟨823, "Constant4", "Constant", 0, 1⟩,
    ⟨824, "Slice", "Slice", 1, 1⟩,
    ⟨825, "Slice1", "Slice", 1, 1⟩,
    ⟨826, "Slice10", "Slice", 1, 1⟩,
    ⟨827, "Slice11", "Slice", 1, 1⟩,
    ⟨828, "Slice2", "Slice", 1, 1⟩,
    ⟨829, "Slice3", "Slice", 1, 1⟩,
    ⟨830, "Slice4", "Slice", 1, 1⟩,
    ⟨831, "Slice5", "Slice", 1, 1⟩,
    ⟨832, "Slice6", "Slice", 1, 1⟩,
    ⟨833, "Slice7", "Slice", 1, 1⟩,
    ⟨834, "Slice8", "Slice", 1, 1⟩,
    ⟨835, "Slice9", "Slice", 1, 1⟩,
    ⟨836, "Terminator", "Terminator", 1, 0⟩,
    ⟨837, "Terminator1", "Terminator", 1, 0⟩,
    ⟨838, "Terminator2", "Terminator", 1, 0⟩,
    ⟨858, "cmac", "SubSystem", 5, 2⟩,
    ⟨927, "cmac1", "SubSystem", 5, 2⟩,
    ⟨855, "cmac2", "SubSystem", 5, 2⟩,
    ⟨856, "cmac3", "SubSystem", 5, 2⟩,
    ⟨843, "acc_out", "Outport", 1, 0⟩,
    ⟨844, "valid_out", "Outport", 1, 0⟩ ]

/-- Every source line and branch, expanded in archive order. -/
def parentWires : List Wire :=
[ wire 817 1 828 1,
    wire 817 1 831 1,
    wire 817 1 834 1,
    wire 817 1 827 1,
    wire 816 1 826 1,
    wire 816 1 833 1,
    wire 816 1 830 1,
    wire 816 1 825 1,
    wire 815 1 835 1,
    wire 815 1 832 1,
    wire 815 1 829 1,
    wire 815 1 824 1,
    wire 856 1 820 4,
    wire 855 1 820 3,
    wire 927 1 820 2,
    wire 858 1 820 1,
    wire 856 2 844 1,
    wire 855 2 838 1,
    wire 927 2 837 1,
    wire 818 1 856 4,
    wire 818 1 855 4,
    wire 818 1 927 4,
    wire 818 1 858 4,
    wire 827 1 856 3,
    wire 826 1 856 2,
    wire 835 1 856 1,
    wire 823 1 855 5,
    wire 834 1 855 3,
    wire 833 1 855 2,
    wire 832 1 855 1,
    wire 821 1 927 5,
    wire 858 2 836 1,
    wire 819 1 856 5,
    wire 820 1 843 1,
    wire 831 1 927 3,
    wire 830 1 927 2,
    wire 829 1 927 1,
    wire 828 1 858 3,
    wire 825 1 858 2,
    wire 824 1 858 1,
    wire 822 1 858 5 ]

def publicInputs : List (Nat × String × Nat) :=
  [(815, "a1", 1), (816, "a2", 2), (817, "acc_in", 3),
   (818, "sync", 4), (819, "valid_in", 5)]

def publicOutputs : List (Nat × String × Nat) :=
  [(843, "acc_out", 1), (844, "valid_out", 2)]

def maskDefaults : List (String × String) :=
  [("acc_len", "128"), ("n_bits_in", "4"), ("bin_pt_in", "3"),
   ("mult_latency", "1"), ("add_latency", "1"),
   ("multiplier_implementation", "embedded multiplier core")]

def derivedExpressions : List (String × String) :=
  [("bit_growth", "ceil(log2(acc_len))"),
   ("n_bits_out", "n_bits_in*2 + 1 + bit_growth"),
   ("bin_pt_out", "bin_pt_in*2")]

/-- The outer callback explicitly sends these expressions to every CMAC. -/
def forwardedChildSettings : List (String × String) :=
  [("mult_latency", "mult_latency"), ("add_latency", "add_latency"),
   ("acc_len", "acc_len"), ("n_bits_a", "n_bits_in"),
   ("n_bits_b", "n_bits_in"), ("bin_pt_a", "bin_pt_in"),
   ("bin_pt_b", "bin_pt_in"),
   ("multiplier_implementation", "multiplier_implementation"),
   ("LinkStatus", "inactive")]

def fixedGrandchildSettings : List (String × String) :=
  [("conjugated", "on"), ("in_latency", "0"), ("conv_latency", "0")]

def retainedGrandchildSettings : List (String × String) :=
  [("quantization", "Truncate"), ("overflow", "Wrap"),
   ("async", "off"), ("pipelined_enable", "on")]

def fallbackGrandchildSettings : List (String × String) :=
  [("floating_point", "0"), ("pipeline_cmult_en", "off"),
   ("pipeline_latency", "2")]

def multiplierOptions : List String :=
  ["behavioral HDL", "standard core", "embedded multiplier core"]

/-- SID, width expression and upper-bit offset; all slices use MSB-relative
Upper Bit Location + Width and produce unsigned words with binary point zero. -/
def sliceExpressions : List (Nat × String × String) :=
  [ (824, "2*n_bits_in", "0"),
    (825, "2*n_bits_in", "0"),
    (826, "2*n_bits_in", "0"),
    (827, "2*n_bits_out", "-6*n_bits_out"),
    (828, "2*n_bits_out", "0"),
    (829, "2*n_bits_in", "-2*n_bits_in"),
    (830, "2*n_bits_in", "-2*n_bits_in"),
    (831, "2*n_bits_out", "-2*n_bits_out"),
    (832, "2*n_bits_in", "0"),
    (833, "2*n_bits_in", "-2*n_bits_in"),
    (834, "2*n_bits_out", "-4*n_bits_out"),
    (835, "2*n_bits_in", "-2*n_bits_in") ]

/-- CMAC SID, input-A polarization, input-B polarization, chain/output slot.
Polarization zero is the high complex half; slot zero is the most significant. -/
def laneRoutes : List (Nat × Nat × Nat × Nat) :=
  [(858, 0, 0, 0), (927, 1, 1, 1), (855, 0, 1, 2), (856, 1, 0, 3)]

def incoming (edges : List Wire) (target : Endpoint) : List Endpoint :=
  (edges.filter fun e => e.dst == target).map (·.src)

def outgoing (edges : List Wire) (source : Endpoint) : List Endpoint :=
  (edges.filter fun e => e.src == source).map (·.dst)

def endpointExists (nodes : List Node) (e : Endpoint) (isInput : Bool) : Bool :=
  nodes.any fun n => n.sid == e.sid && 0 < e.port &&
    e.port ≤ (if isInput then n.inputs else n.outputs)

theorem parent_inventory :
    parentNodes.length = 30 ∧ parentWires.length = 41 ∧
    publicInputs.length = 5 ∧ publicOutputs.length = 2 := by decide

theorem parent_unique_nodes : (parentNodes.map (·.sid)).Nodup := by decide

theorem parent_unique_drivers : (parentWires.map (·.dst)).Nodup := by decide

theorem parent_ports_well_formed :
    parentWires.all (fun w => endpointExists parentNodes w.src false &&
      endpointExists parentNodes w.dst true) = true := by decide

theorem parent_lane_routing :
    incoming parentWires (endpoint 858 1) = [endpoint 824 1] ∧
    incoming parentWires (endpoint 858 2) = [endpoint 825 1] ∧
    incoming parentWires (endpoint 927 1) = [endpoint 829 1] ∧
    incoming parentWires (endpoint 927 2) = [endpoint 830 1] ∧
    incoming parentWires (endpoint 855 1) = [endpoint 832 1] ∧
    incoming parentWires (endpoint 855 2) = [endpoint 833 1] ∧
    incoming parentWires (endpoint 856 1) = [endpoint 835 1] ∧
    incoming parentWires (endpoint 856 2) = [endpoint 826 1] := by decide

theorem parent_accumulator_slices :
    incoming parentWires (endpoint 858 3) = [endpoint 828 1] ∧
    incoming parentWires (endpoint 927 3) = [endpoint 831 1] ∧
    incoming parentWires (endpoint 855 3) = [endpoint 834 1] ∧
    incoming parentWires (endpoint 856 3) = [endpoint 827 1] := by decide

theorem parent_concat_order :
    incoming parentWires (endpoint 820 1) = [endpoint 858 1] ∧
    incoming parentWires (endpoint 820 2) = [endpoint 927 1] ∧
    incoming parentWires (endpoint 820 3) = [endpoint 855 1] ∧
    incoming parentWires (endpoint 820 4) = [endpoint 856 1] ∧
    incoming parentWires (endpoint 843 1) = [endpoint 820 1] := by decide

theorem parent_shared_sync :
    outgoing parentWires (endpoint 818 1) =
      [endpoint 856 4, endpoint 855 4, endpoint 927 4, endpoint 858 4] := by decide

theorem parent_valid_routes :
    incoming parentWires (endpoint 858 5) = [endpoint 822 1] ∧
    incoming parentWires (endpoint 927 5) = [endpoint 821 1] ∧
    incoming parentWires (endpoint 855 5) = [endpoint 823 1] ∧
    outgoing parentWires (endpoint 819 1) = [endpoint 856 5] ∧
    incoming parentWires (endpoint 844 1) = [endpoint 856 2] ∧
    outgoing parentWires (endpoint 858 2) = [endpoint 836 1] ∧
    outgoing parentWires (endpoint 927 2) = [endpoint 837 1] ∧
    outgoing parentWires (endpoint 855 2) = [endpoint 838 1] := by decide

theorem lane_order :
    laneRoutes.map (fun row => (row.2.1, row.2.2.1)) =
      [(0, 0), (1, 1), (0, 1), (1, 0)] ∧
    laneRoutes.map (fun row => row.2.2.2) = [0, 1, 2, 3] := by decide

/-- Arithmetic interpretation of the mask expressions. These do not assert
that unresolved MATLAB expressions or vendor zero-width blocks are accepted. -/
def childInputPoint (binPointIn : Int) : Int := binPointIn

def childProductPoint (binPointIn : Int) : Int :=
  childInputPoint binPointIn + childInputPoint binPointIn

def childChainPoint (n : Int) : Int := 2 * n - 2

def childOutputPoint (n binPointIn : Int) : Int :=
  max (childProductPoint binPointIn) (childChainPoint n)

/-- Accumulator and chain component width before binary-point alignment at the output adder. -/
def childOutputWidth (n growth : Int) : Int := 2 * n + 1 + growth

theorem child_output_point_exact (n b : Int) :
    childOutputPoint n b = max (2 * b) (2 * n - 2) := by
  simp only [childOutputPoint, childProductPoint, childInputPoint, childChainPoint]
  omega

theorem input_binary_point_forwarded (b : Int) :
    childInputPoint b = b ∧ childProductPoint b = 2 * b ∧
    ("bin_pt_a", "bin_pt_in") ∈ forwardedChildSettings ∧
    ("bin_pt_b", "bin_pt_in") ∈ forwardedChildSettings := by
  refine ⟨rfl, by simp [childProductPoint, childInputPoint]; omega, by decide, by decide⟩

theorem accumulator_decode_point_matches (n growth : Int) :
    childOutputWidth n growth - growth - 3 = childOutputPoint n (n - 1) := by
  simp only [childOutputWidth, childOutputPoint, childProductPoint, childInputPoint, childChainPoint]
  omega

theorem nondefault_binary_point_propagated :
    childProductPoint 0 = 0 ∧ childProductPoint 3 = 6 ∧
    childOutputPoint 4 4 = 8 ∧ childOutputPoint 4 3 = 6 := by decide

structure NamedNode where
  name : String
  kind : String
  inputs : Nat
  outputs : Nat
  deriving DecidableEq, BEq, Repr

structure NamedEndpoint where
  name : String
  port : Nat
  deriving DecidableEq, BEq, Repr

structure NamedWire where
  src : NamedEndpoint
  dst : NamedEndpoint
  deriving DecidableEq, BEq, Repr

def namedWire (source : String) (sourcePort : Nat) (target : String)
    (targetPort : Nat) : NamedWire := ⟨⟨source, sourcePort⟩, ⟨target, targetPort⟩⟩

structure ChildTemplate where
  nodes : List NamedNode
  wires : List NamedWire
  deriving DecidableEq, BEq, Repr

/-- Canonical system_810 direct template, normalized by block name. -/
def canonicalChild : ChildTemplate :=
⟨[ ⟨"Constant1", "Constant", 0, 1⟩,
    ⟨"Constant2", "Constant", 0, 1⟩,
    ⟨"Counter", "Counter", 1, 1⟩,
    ⟨"Delay", "Delay", 1, 1⟩,
    ⟨"Relational", "Relational", 2, 1⟩,
    ⟨"Terminator", "Terminator", 1, 0⟩,
    ⟨"a+bi", "Inport", 0, 1⟩,
    ⟨"acc", "SubSystem", 4, 2⟩,
    ⟨"acc1", "SubSystem", 4, 2⟩,
    ⟨"acc_in", "Inport", 0, 1⟩,
    ⟨"acc_out", "Outport", 1, 0⟩,
    ⟨"c+di", "Inport", 0, 1⟩,
    ⟨"c_to_ri1", "SubSystem", 1, 2⟩,
    ⟨"c_to_ri2", "SubSystem", 1, 2⟩,
    ⟨"cmult*", "SubSystem", 2, 1⟩,
    ⟨"ri_to_c", "SubSystem", 2, 1⟩,
    ⟨"sync", "Inport", 0, 1⟩,
    ⟨"valid_in", "Inport", 0, 1⟩,
    ⟨"valid_out", "Outport", 1, 0⟩ ],
  [ namedWire "Constant1" 1 "Relational" 2,
    namedWire "Constant2" 1 "acc" 4,
    namedWire "Counter" 1 "Relational" 1,
    namedWire "Delay" 1 "Counter" 1,
    namedWire "Relational" 1 "acc" 1,
    namedWire "Relational" 1 "acc1" 1,
    namedWire "a+bi" 1 "cmult*" 1,
    namedWire "acc" 1 "ri_to_c" 1,
    namedWire "acc" 2 "Terminator" 1,
    namedWire "acc1" 1 "ri_to_c" 2,
    namedWire "acc1" 2 "valid_out" 1,
    namedWire "acc_in" 1 "c_to_ri2" 1,
    namedWire "c+di" 1 "cmult*" 2,
    namedWire "c_to_ri1" 1 "acc" 2,
    namedWire "c_to_ri1" 2 "acc1" 2,
    namedWire "c_to_ri2" 1 "acc" 3,
    namedWire "c_to_ri2" 2 "acc1" 3,
    namedWire "cmult*" 1 "c_to_ri1" 1,
    namedWire "ri_to_c" 1 "acc_out" 1,
    namedWire "sync" 1 "Delay" 1,
    namedWire "valid_in" 1 "acc1" 4 ]⟩

/-- Independently extracted system_858 direct template. -/
def childHH : ChildTemplate :=
⟨[ ⟨"Constant1", "Constant", 0, 1⟩,
    ⟨"Constant2", "Constant", 0, 1⟩,
    ⟨"Counter", "Counter", 1, 1⟩,
    ⟨"Delay", "Delay", 1, 1⟩,
    ⟨"Relational", "Relational", 2, 1⟩,
    ⟨"Terminator", "Terminator", 1, 0⟩,
    ⟨"a+bi", "Inport", 0, 1⟩,
    ⟨"acc", "SubSystem", 4, 2⟩,
    ⟨"acc1", "SubSystem", 4, 2⟩,
    ⟨"acc_in", "Inport", 0, 1⟩,
    ⟨"acc_out", "Outport", 1, 0⟩,
    ⟨"c+di", "Inport", 0, 1⟩,
    ⟨"c_to_ri1", "SubSystem", 1, 2⟩,
    ⟨"c_to_ri2", "SubSystem", 1, 2⟩,
    ⟨"cmult*", "SubSystem", 2, 1⟩,
    ⟨"ri_to_c", "SubSystem", 2, 1⟩,
    ⟨"sync", "Inport", 0, 1⟩,
    ⟨"valid_in", "Inport", 0, 1⟩,
    ⟨"valid_out", "Outport", 1, 0⟩ ],
  [ namedWire "Constant1" 1 "Relational" 2,
    namedWire "Constant2" 1 "acc" 4,
    namedWire "Counter" 1 "Relational" 1,
    namedWire "Delay" 1 "Counter" 1,
    namedWire "Relational" 1 "acc" 1,
    namedWire "Relational" 1 "acc1" 1,
    namedWire "a+bi" 1 "cmult*" 1,
    namedWire "acc" 1 "ri_to_c" 1,
    namedWire "acc" 2 "Terminator" 1,
    namedWire "acc1" 1 "ri_to_c" 2,
    namedWire "acc1" 2 "valid_out" 1,
    namedWire "acc_in" 1 "c_to_ri2" 1,
    namedWire "c+di" 1 "cmult*" 2,
    namedWire "c_to_ri1" 1 "acc" 2,
    namedWire "c_to_ri1" 2 "acc1" 2,
    namedWire "c_to_ri2" 1 "acc" 3,
    namedWire "c_to_ri2" 2 "acc1" 3,
    namedWire "cmult*" 1 "c_to_ri1" 1,
    namedWire "ri_to_c" 1 "acc_out" 1,
    namedWire "sync" 1 "Delay" 1,
    namedWire "valid_in" 1 "acc1" 4 ]⟩

/-- Independently extracted system_927 direct template. -/
def childLL : ChildTemplate :=
⟨[ ⟨"Constant1", "Constant", 0, 1⟩,
    ⟨"Constant2", "Constant", 0, 1⟩,
    ⟨"Counter", "Counter", 1, 1⟩,
    ⟨"Delay", "Delay", 1, 1⟩,
    ⟨"Relational", "Relational", 2, 1⟩,
    ⟨"Terminator", "Terminator", 1, 0⟩,
    ⟨"a+bi", "Inport", 0, 1⟩,
    ⟨"acc", "SubSystem", 4, 2⟩,
    ⟨"acc1", "SubSystem", 4, 2⟩,
    ⟨"acc_in", "Inport", 0, 1⟩,
    ⟨"acc_out", "Outport", 1, 0⟩,
    ⟨"c+di", "Inport", 0, 1⟩,
    ⟨"c_to_ri1", "SubSystem", 1, 2⟩,
    ⟨"c_to_ri2", "SubSystem", 1, 2⟩,
    ⟨"cmult*", "SubSystem", 2, 1⟩,
    ⟨"ri_to_c", "SubSystem", 2, 1⟩,
    ⟨"sync", "Inport", 0, 1⟩,
    ⟨"valid_in", "Inport", 0, 1⟩,
    ⟨"valid_out", "Outport", 1, 0⟩ ],
  [ namedWire "Constant1" 1 "Relational" 2,
    namedWire "Constant2" 1 "acc" 4,
    namedWire "Counter" 1 "Relational" 1,
    namedWire "Delay" 1 "Counter" 1,
    namedWire "Relational" 1 "acc" 1,
    namedWire "Relational" 1 "acc1" 1,
    namedWire "a+bi" 1 "cmult*" 1,
    namedWire "acc" 1 "ri_to_c" 1,
    namedWire "acc" 2 "Terminator" 1,
    namedWire "acc1" 1 "ri_to_c" 2,
    namedWire "acc1" 2 "valid_out" 1,
    namedWire "acc_in" 1 "c_to_ri2" 1,
    namedWire "c+di" 1 "cmult*" 2,
    namedWire "c_to_ri1" 1 "acc" 2,
    namedWire "c_to_ri1" 2 "acc1" 2,
    namedWire "c_to_ri2" 1 "acc" 3,
    namedWire "c_to_ri2" 2 "acc1" 3,
    namedWire "cmult*" 1 "c_to_ri1" 1,
    namedWire "ri_to_c" 1 "acc_out" 1,
    namedWire "sync" 1 "Delay" 1,
    namedWire "valid_in" 1 "acc1" 4 ]⟩

/-- Independently extracted system_855 direct template. -/
def childHL : ChildTemplate :=
⟨[ ⟨"Constant1", "Constant", 0, 1⟩,
    ⟨"Constant2", "Constant", 0, 1⟩,
    ⟨"Counter", "Counter", 1, 1⟩,
    ⟨"Delay", "Delay", 1, 1⟩,
    ⟨"Relational", "Relational", 2, 1⟩,
    ⟨"Terminator", "Terminator", 1, 0⟩,
    ⟨"a+bi", "Inport", 0, 1⟩,
    ⟨"acc", "SubSystem", 4, 2⟩,
    ⟨"acc1", "SubSystem", 4, 2⟩,
    ⟨"acc_in", "Inport", 0, 1⟩,
    ⟨"acc_out", "Outport", 1, 0⟩,
    ⟨"c+di", "Inport", 0, 1⟩,
    ⟨"c_to_ri1", "SubSystem", 1, 2⟩,
    ⟨"c_to_ri2", "SubSystem", 1, 2⟩,
    ⟨"cmult*", "SubSystem", 2, 1⟩,
    ⟨"ri_to_c", "SubSystem", 2, 1⟩,
    ⟨"sync", "Inport", 0, 1⟩,
    ⟨"valid_in", "Inport", 0, 1⟩,
    ⟨"valid_out", "Outport", 1, 0⟩ ],
  [ namedWire "Constant1" 1 "Relational" 2,
    namedWire "Constant2" 1 "acc" 4,
    namedWire "Counter" 1 "Relational" 1,
    namedWire "Delay" 1 "Counter" 1,
    namedWire "Relational" 1 "acc" 1,
    namedWire "Relational" 1 "acc1" 1,
    namedWire "a+bi" 1 "cmult*" 1,
    namedWire "acc" 1 "ri_to_c" 1,
    namedWire "acc" 2 "Terminator" 1,
    namedWire "acc1" 1 "ri_to_c" 2,
    namedWire "acc1" 2 "valid_out" 1,
    namedWire "acc_in" 1 "c_to_ri2" 1,
    namedWire "c+di" 1 "cmult*" 2,
    namedWire "c_to_ri1" 1 "acc" 2,
    namedWire "c_to_ri1" 2 "acc1" 2,
    namedWire "c_to_ri2" 1 "acc" 3,
    namedWire "c_to_ri2" 2 "acc1" 3,
    namedWire "cmult*" 1 "c_to_ri1" 1,
    namedWire "ri_to_c" 1 "acc_out" 1,
    namedWire "sync" 1 "Delay" 1,
    namedWire "valid_in" 1 "acc1" 4 ]⟩

/-- Independently extracted system_856 direct template. -/
def childLH : ChildTemplate :=
⟨[ ⟨"Constant1", "Constant", 0, 1⟩,
    ⟨"Constant2", "Constant", 0, 1⟩,
    ⟨"Counter", "Counter", 1, 1⟩,
    ⟨"Delay", "Delay", 1, 1⟩,
    ⟨"Relational", "Relational", 2, 1⟩,
    ⟨"Terminator", "Terminator", 1, 0⟩,
    ⟨"a+bi", "Inport", 0, 1⟩,
    ⟨"acc", "SubSystem", 4, 2⟩,
    ⟨"acc1", "SubSystem", 4, 2⟩,
    ⟨"acc_in", "Inport", 0, 1⟩,
    ⟨"acc_out", "Outport", 1, 0⟩,
    ⟨"c+di", "Inport", 0, 1⟩,
    ⟨"c_to_ri1", "SubSystem", 1, 2⟩,
    ⟨"c_to_ri2", "SubSystem", 1, 2⟩,
    ⟨"cmult*", "SubSystem", 2, 1⟩,
    ⟨"ri_to_c", "SubSystem", 2, 1⟩,
    ⟨"sync", "Inport", 0, 1⟩,
    ⟨"valid_in", "Inport", 0, 1⟩,
    ⟨"valid_out", "Outport", 1, 0⟩ ],
  [ namedWire "Constant1" 1 "Relational" 2,
    namedWire "Constant2" 1 "acc" 4,
    namedWire "Counter" 1 "Relational" 1,
    namedWire "Delay" 1 "Counter" 1,
    namedWire "Relational" 1 "acc" 1,
    namedWire "Relational" 1 "acc1" 1,
    namedWire "a+bi" 1 "cmult*" 1,
    namedWire "acc" 1 "ri_to_c" 1,
    namedWire "acc" 2 "Terminator" 1,
    namedWire "acc1" 1 "ri_to_c" 2,
    namedWire "acc1" 2 "valid_out" 1,
    namedWire "acc_in" 1 "c_to_ri2" 1,
    namedWire "c+di" 1 "cmult*" 2,
    namedWire "c_to_ri1" 1 "acc" 2,
    namedWire "c_to_ri1" 2 "acc1" 2,
    namedWire "c_to_ri2" 1 "acc" 3,
    namedWire "c_to_ri2" 2 "acc1" 3,
    namedWire "cmult*" 1 "c_to_ri1" 1,
    namedWire "ri_to_c" 1 "acc_out" 1,
    namedWire "sync" 1 "Delay" 1,
    namedWire "valid_in" 1 "acc1" 4 ]⟩


theorem child_templates_agree :
    childHH = canonicalChild ∧ childLL = canonicalChild ∧
    childHL = canonicalChild ∧ childLH = canonicalChild := by decide

theorem child_template_inventory :
    canonicalChild.nodes.length = 19 ∧ canonicalChild.wires.length = 21 ∧
    (canonicalChild.nodes.map (·.name)).Nodup ∧
    (canonicalChild.wires.map (·.dst)).Nodup := by decide

/-- Pinned upstream `cmult_init.m` help line (line 44) after CASPER-394 fix. -/
def cmultConjugatedHelp : String :=
  "% conjugated = Whether to conjugate the 'b' input."

/-- Active caller latency guard in `auto_tap_init.m`, `baseline_tap_init.m`, and `xeng_init.m`
enforcing CASPER-193 before cache reuse or redraw. -/
def callerLatencyGuardExpr : String :=
  "if add_latency < 0 || mult_latency < 0 || add_latency + mult_latency < 1"

def callerGuardErrorId : String := "casper:cmacLatency"

/-- Child CMAC mask parameters omitted by the `dual_pol_cmac` inline `reuse_block` call,
which are therefore preserved on matching/forced reuse and reset to template defaults on add/replace. -/
def omittedChildParams : List String :=
  ["quantization", "overflow", "in_latency", "conv_latency"]

theorem forwarded_omits_retained_and_hidden :
    omittedChildParams.all (fun p => !(forwardedChildSettings.map (·.1)).contains p) = true := by
  decide

theorem caller_guard_matches_sync_delay (m d : Int) :
    (0 ≤ d ∧ 0 ≤ m ∧ 1 ≤ d + m) ↔ (0 ≤ d ∧ 0 ≤ m ∧ 0 ≤ d + m - 1) := by
  omega

/-- Source structural facts hold independently of data and control histories. -/
theorem structural_contract :
    parentNodes.length = 30 ∧ parentWires.length = 41 ∧
    (parentNodes.map (·.sid)).Nodup ∧ (parentWires.map (·.dst)).Nodup ∧
    childHH = canonicalChild ∧ childLL = canonicalChild ∧
    childHL = canonicalChild ∧ childLH = canonicalChild := by
  exact ⟨parent_inventory.1, parent_inventory.2.1, parent_unique_nodes,
    parent_unique_drivers, child_templates_agree⟩

end Casper.DualPolCmac.Source
