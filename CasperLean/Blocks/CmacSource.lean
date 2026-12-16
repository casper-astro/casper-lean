import CasperLean.Blocks.CmacModel

/-!
# Exact `casper_library_correlator/cmac` structure

Pinned source: mlib_devel 6989d899ee09873333fdad1b6c182869bcfa027f.
The source identity and every reviewed byte are recorded in
the saved parent SID 810,
its two scalar accumulator children, and the fixed child configuration. External
XML review connects these finite inventories to the snapshots; these theorems
prove properties of the represented inventories, not execution of MATLAB or
vendor blocks. All register, mux, accumulator, and fixed-point interpretations
are specified separately by the executable model.
-/

namespace Casper.Cmac.Source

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

/-- All nineteen direct children of system_810.xml, retaining source SIDs. -/
def parentNodes : List Node :=
  [ ⟨860, "a+bi", "Inport", 0, 1⟩,
    ⟨861, "c+di", "Inport", 0, 1⟩,
    ⟨862, "acc_in", "Inport", 0, 1⟩,
    ⟨863, "sync", "Inport", 0, 1⟩,
    ⟨864, "valid_in", "Inport", 0, 1⟩,
    ⟨865, "Constant1", "Constant", 0, 1⟩,
    ⟨866, "Constant2", "Constant", 0, 1⟩,
    ⟨867, "Counter", "Counter", 1, 1⟩,
    ⟨868, "Delay", "Delay", 1, 1⟩,
    ⟨869, "Relational", "Relational", 2, 1⟩,
    ⟨870, "Terminator", "Terminator", 1, 0⟩,
    ⟨871, "acc", "SubSystem", 4, 2⟩,
    ⟨886, "acc1", "SubSystem", 4, 2⟩,
    ⟨901, "c_to_ri1", "SubSystem", 1, 2⟩,
    ⟨909, "c_to_ri2", "SubSystem", 1, 2⟩,
    ⟨917, "cmult*", "SubSystem", 2, 1⟩,
    ⟨918, "ri_to_c", "SubSystem", 2, 1⟩,
    ⟨925, "acc_out", "Outport", 1, 0⟩,
    ⟨926, "valid_out", "Outport", 1, 0⟩ ]

/-- Branches are expanded into individual directed wires; source order retained. -/
def parentWires : List Wire :=
  [ wire 917 1 901 1, wire 864 1 886 4, wire 886 2 926 1,
    wire 871 2 870 1, wire 866 1 871 4, wire 868 1 867 1,
    wire 863 1 868 1, wire 865 1 869 2, wire 867 1 869 1,
    wire 869 1 886 1, wire 869 1 871 1, wire 909 2 886 3,
    wire 918 1 925 1, wire 886 1 918 2, wire 862 1 909 1,
    wire 861 1 917 2, wire 860 1 917 1, wire 901 1 871 2,
    wire 901 2 886 2, wire 871 1 918 1, wire 909 1 871 3 ]

def publicInputs : List (Nat × String × Nat) :=
  [(860, "a+bi", 1), (861, "c+di", 2), (862, "acc_in", 3),
   (863, "sync", 4), (864, "valid_in", 5)]

def publicOutputs : List (Nat × String × Nat) :=
  [(925, "acc_out", 1), (926, "valid_out", 2)]

/-- Source list of saved parent mask values, including hidden disabled controls. -/
def maskDefaults : List (String × String) :=
  [("acc_len", "128"), ("n_bits_a", "4"), ("bin_pt_a", "3"),
   ("n_bits_b", "4"), ("bin_pt_b", "3"), ("quantization", "Truncate"),
   ("overflow", "Wrap"), ("mult_latency", "1"), ("add_latency", "1"),
   ("in_latency", "0"), ("conv_latency", "0"),
   ("multiplier_implementation", "embedded multiplier core")]

/-- Parent-mask arithmetic (system_root lines 138–154), control expressions
from system_810, and the independent chain decoder expression from system_909. -/
def derivedExpressions : List (String × String) :=
  [("bit_growth", "ceil(log2(acc_len))"),
   ("n_bits_out", "n_bits_a + n_bits_b + 1 + bit_growth"),
   ("bin_pt_out", "bin_pt_a + bin_pt_b"),
   ("sync_delay", "add_latency + mult_latency - 1"),
   ("counter_limit", "acc_len - 1"),
   ("chain_binary_point", "n_bits_out - bit_growth - 3")]

/-- Parent-forced values, separated from unpropagated child mask defaults. -/
def forcedChildSettings : List (String × String) :=
  [("conjugated", "on"), ("in_latency", "0"), ("conv_latency", "0")]

def retainedChildSettings : List (String × String) :=
  [("quantization", "Truncate"), ("overflow", "Wrap"),
   ("async", "off"), ("pipelined_enable", "on")]

/-- Absent from the saved child mask; these come from cmult_init.m defaults. -/
def fallbackChildSettings : List (String × String) :=
  [("floating_point", "0"), ("pipeline_cmult_en", "off"),
   ("pipeline_latency", "2")]

inductive MultiplierImplementation where
  | behavioral
  | standard
  | embedded
  deriving DecidableEq, BEq, Repr

def implementationLabel : MultiplierImplementation → String
  | .behavioral => "behavioral HDL"
  | .standard => "standard core"
  | .embedded => "embedded multiplier core"

/-- (use_behavioral_HDL, use_embedded), as selected by cmult_init.m. -/
def implementationControls : MultiplierImplementation → Bool × Bool
  | .behavioral => (true, false)
  | .standard => (false, false)
  | .embedded => (false, true)

def implementationOptions : List MultiplierImplementation :=
  [.behavioral, .standard, .embedded]

theorem implementation_partition (i : MultiplierImplementation) :
    i = .behavioral ∨ i = .standard ∨ i = .embedded := by
  cases i <;> simp

theorem implementation_no_simultaneous_controls (i : MultiplierImplementation) :
    ¬ ((implementationControls i).1 = true ∧ (implementationControls i).2 = true) := by
  cases i <;> decide

def incoming (edges : List Wire) (target : Endpoint) : List Endpoint :=
  (edges.filter fun e => e.dst == target).map (·.src)

def outgoing (edges : List Wire) (source : Endpoint) : List Endpoint :=
  (edges.filter fun e => e.src == source).map (·.dst)

theorem parent_inventory :
    parentNodes.length = 19 ∧ parentWires.length = 21 ∧
    publicInputs.length = 5 ∧ publicOutputs.length = 2 := by decide

theorem parent_unique_nodes : (parentNodes.map (·.sid)).Nodup := by decide

theorem parent_unique_drivers : (parentWires.map (·.dst)).Nodup := by decide

theorem parent_real_imag_routes :
    incoming parentWires (endpoint 871 2) = [endpoint 901 1] ∧
    incoming parentWires (endpoint 886 2) = [endpoint 901 2] ∧
    incoming parentWires (endpoint 871 3) = [endpoint 909 1] ∧
    incoming parentWires (endpoint 886 3) = [endpoint 909 2] := by decide

theorem parent_shared_boundary :
    incoming parentWires (endpoint 871 1) = [endpoint 869 1] ∧
    incoming parentWires (endpoint 886 1) = [endpoint 869 1] := by decide

theorem parent_valid_routes :
    outgoing parentWires (endpoint 864 1) = [endpoint 886 4] ∧
    incoming parentWires (endpoint 871 4) = [endpoint 866 1] ∧
    outgoing parentWires (endpoint 871 2) = [endpoint 870 1] ∧
    incoming parentWires (endpoint 926 1) = [endpoint 886 2] := by decide

theorem parent_sync_chain :
    outgoing parentWires (endpoint 863 1) = [endpoint 868 1] ∧
    outgoing parentWires (endpoint 868 1) = [endpoint 867 1] ∧
    outgoing parentWires (endpoint 867 1) = [endpoint 869 1] ∧
    incoming parentWires (endpoint 869 2) = [endpoint 865 1] := by decide

theorem parent_output_order :
    incoming parentWires (endpoint 918 1) = [endpoint 871 1] ∧
    incoming parentWires (endpoint 918 2) = [endpoint 886 1] ∧
    incoming parentWires (endpoint 925 1) = [endpoint 918 1] := by decide

/-! Scalar children: system_871 and system_886. Their corresponding SIDs differ
by fifteen; boundary nodes are reset, data, chain, valid, data-out, valid-out. -/

def realAccWires : List Wire :=
  [ wire 876 1 882 3, wire 882 1 884 1, wire 874 1 882 2,
    wire 875 1 879 1, wire 877 1 883 3, wire 883 1 885 1,
    wire 873 1 878 1, wire 872 1 881 1, wire 880 1 883 1,
    wire 880 1 882 1, wire 878 1 876 1, wire 881 1 876 2,
    wire 881 1 880 1, wire 879 1 883 2 ]

def imagAccWires : List Wire :=
  [ wire 894 1 898 2, wire 896 1 895 1, wire 896 1 891 2,
    wire 893 1 891 1, wire 895 1 897 1, wire 895 1 898 1,
    wire 887 1 896 1, wire 888 1 893 1, wire 898 1 900 1,
    wire 892 1 898 3, wire 890 1 894 1, wire 889 1 897 2,
    wire 897 1 899 1, wire 891 1 897 3 ]

/-- All parameters here are explicit saved InstanceData values, not defaults. -/
def accumulatorSettings : List (String × String) :=
  [("operation", "Add"), ("n_bits", "n_bits_out"), ("overflow", "Wrap"),
   ("scale", "1"), ("rst", "on"), ("hasbypass", "on"),
   ("en", "off"), ("latency", "1")]

def muxSettings : List (String × String) :=
  [("inputs", "2"), ("en", "off"), ("latency", "2"),
   ("precision", "Full"), ("arith_type", "Signed  (2's comp)")]

def counterSettings : List (String × String) :=
  [("cnt_type", "Count Limited"), ("cnt_to", "acc_len - 1"),
   ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"),
   ("arith_type", "Unsigned"), ("n_bits", "bit_growth"),
   ("bin_pt", "0"), ("load_pin", "off"), ("rst", "on"), ("en", "off")]

/-- Saved InstanceData on the equality comparator SID 869. -/
def relationalSettings : List (String × String) :=
  [("mode", "a=b"), ("op_type", "Bool"), ("en", "off"), ("latency", "1")]

/-- Read only an explicitly represented field. Missing or malformed settings
stay absent; these readers introduce no vendor default. -/
def settingValue (key : String) : List (String × String) → Option String
  | [] => none
  | (name, value) :: rest => if key = name then some value else settingValue key rest

/-- The three literal natural values used by the fixed primitive settings.
Symbolic expressions and all other strings are deliberately unrecognized. -/
def naturalSetting (key : String) (settings : List (String × String)) : Option Nat :=
  match settingValue key settings with
  | some "0" => some 0
  | some "1" => some 1
  | some "2" => some 2
  | _ => none

def booleanSetting (key : String) (settings : List (String × String)) : Option Bool :=
  match settingValue key settings with
  | some "on" => some true
  | some "off" => some false
  | _ => none

/-- The generated interpreter's fixed register delays and child switches are
the values parsed from the reviewed saved fields and parent-forced settings. -/
theorem generated_fixed_settings (c : Config) :
    naturalSetting "latency" relationalSettings = some (generate c).compareDelay ∧
    naturalSetting "latency" accumulatorSettings = some (generate c).accumulatorDelay ∧
    naturalSetting "latency" muxSettings = some (generate c).muxDelay ∧
    booleanSetting "conjugated" forcedChildSettings = some (generate c).conjugated ∧
    booleanSetting "async" retainedChildSettings = some (generate c).async ∧
    naturalSetting "in_latency" forcedChildSettings = some (generate c).childInDelay ∧
    naturalSetting "conv_latency" forcedChildSettings = some (generate c).childConvertDelay := by
  simp only [generate]
  decide

def sourceImplementation : Casper.Cmac.MultiplierImplementation → MultiplierImplementation
  | .behavioral => .behavioral
  | .standard => .standard
  | .embedded => .embedded

theorem generated_resource_settings (c : Config) :
    implementationControls (sourceImplementation c.implementation) =
      ((generate c).behavioral, (generate c).embedded) := by
  simp only [generate]
  cases c.implementation <;> rfl

theorem generated_resource_label (i : Casper.Cmac.MultiplierImplementation) :
    parseImplementation (implementationLabel (sourceImplementation i)) = some i := by
  cases i <;> decide

/-- The saved chain decoder's expression uses accumulator width and count
growth, independently of the multiplier's binary point. -/
theorem generated_chain_expression (c : Config) :
    (generate c).externalBinPt =
      ((generate c).signedWidth : Int) - ((generate c).countWidth : Int) - 3 := by
  simp only [generate, chainPoint, accumulatorWidth]
  omega

/-- The guarded sync delay agrees with the signed SLX expression. -/
theorem generated_sync_expression (c : Config) (h : Legal c) :
    callerResolve (rawOfConfig c) = .ok (.resolved c) ∧
    ((generate c).syncDelay : Int) = (c.addLatency : Int) + c.mulLatency - 1 ∧
    0 ≤ (c.addLatency : Int) + c.mulLatency - 1 ∧
    (generate c).syncDelay + 1 = productLatency c := by
  refine ⟨caller_legal c h, ?_⟩
  have hl : 0 < productLatency c := h.2.2.2.2.2
  simp only [generate, productLatency] at *
  omega

def shiftEndpoint (offset : Nat) (e : Endpoint) : Endpoint :=
  ⟨e.sid + offset, e.port⟩

def shiftWire (offset : Nat) (e : Wire) : Wire :=
  ⟨shiftEndpoint offset e.src, shiftEndpoint offset e.dst⟩

/-- Equality of finite wiring sets; storage order need not coincide. -/
def sameWiring (a b : List Wire) : Bool :=
  a.all (fun e => b.contains e) && b.all (fun e => a.contains e)

theorem accumulator_children_same_template :
    sameWiring (realAccWires.map (shiftWire 15)) imagAccWires = true := by decide

theorem accumulator_unique_drivers :
    (realAccWires.map (·.dst)).Nodup ∧ (imagAccWires.map (·.dst)).Nodup := by decide

/-- Mux input one is the selector, input two selects chain, input three selects local state. -/
theorem accumulator_data_mux_routes :
    incoming realAccWires (endpoint 882 1) = [endpoint 880 1] ∧
    incoming realAccWires (endpoint 882 2) = [endpoint 874 1] ∧
    incoming realAccWires (endpoint 882 3) = [endpoint 876 1] ∧
    incoming imagAccWires (endpoint 897 1) = [endpoint 895 1] ∧
    incoming imagAccWires (endpoint 897 2) = [endpoint 889 1] ∧
    incoming imagAccWires (endpoint 897 3) = [endpoint 891 1] := by decide

theorem accumulator_valid_mux_routes :
    incoming realAccWires (endpoint 883 1) = [endpoint 880 1] ∧
    incoming realAccWires (endpoint 883 2) = [endpoint 879 1] ∧
    incoming realAccWires (endpoint 883 3) = [endpoint 877 1] ∧
    incoming imagAccWires (endpoint 898 1) = [endpoint 895 1] ∧
    incoming imagAccWires (endpoint 898 2) = [endpoint 894 1] ∧
    incoming imagAccWires (endpoint 898 3) = [endpoint 892 1] := by decide

theorem accumulator_state_routes :
    incoming realAccWires (endpoint 876 1) = [endpoint 878 1] ∧
    incoming realAccWires (endpoint 876 2) = [endpoint 881 1] ∧
    incoming imagAccWires (endpoint 891 1) = [endpoint 893 1] ∧
    incoming imagAccWires (endpoint 891 2) = [endpoint 896 1] := by decide

/-! Flatten only the two scalar-accumulator subsystem interfaces. Other parent
nodes remain conservative dependency nodes: every input may affect every output.
This overapproximation suffices to prove that neither public valid nor chain
payload can reach the counter or either accumulation register. -/

def flattenSource (e : Endpoint) : Endpoint :=
  if e.sid = 871 then endpoint (883 + e.port) 1
  else if e.sid = 886 then endpoint (898 + e.port) 1
  else e

def flattenTarget (e : Endpoint) : Endpoint :=
  if e.sid = 871 then endpoint (871 + e.port) 1
  else if e.sid = 886 then endpoint (886 + e.port) 1
  else e

def flattenWire (e : Wire) : Wire :=
  ⟨flattenSource e.src, flattenTarget e.dst⟩

def flatWires : List Wire :=
  parentWires.map flattenWire ++ realAccWires ++ imagAccWires

def flatNodeEdges : List (Nat × Nat) :=
  flatWires.map fun e => (e.src.sid, e.dst.sid)

def publicValidCone : List Nat := [864, 890, 894, 898, 900, 926]

def chainPayloadCone : List Nat := [862, 909, 874, 889, 882, 897, 884, 899, 918, 925]

def arithmeticStateNodes : List Nat := [867, 876, 891]

inductive Reach (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (sid : Nat) : Reach edges sid sid
  | tail {a b c : Nat} : Reach edges a b → (b, c) ∈ edges → Reach edges a c

theorem public_valid_cone_closed :
    ∀ e ∈ flatNodeEdges, e.1 ∈ publicValidCone → e.2 ∈ publicValidCone := by decide

theorem chain_payload_cone_closed :
    ∀ e ∈ flatNodeEdges, e.1 ∈ chainPayloadCone → e.2 ∈ chainPayloadCone := by decide

theorem public_valid_reach_stays_in_cone {a b : Nat}
    (h : Reach flatNodeEdges a b) (ha : a ∈ publicValidCone) : b ∈ publicValidCone := by
  induction h with
  | refl => exact ha
  | tail _ hEdge ih => exact public_valid_cone_closed _ hEdge ih

theorem chain_payload_reach_stays_in_cone {a b : Nat}
    (h : Reach flatNodeEdges a b) (ha : a ∈ chainPayloadCone) : b ∈ chainPayloadCone := by
  induction h with
  | refl => exact ha
  | tail _ hEdge ih => exact chain_payload_cone_closed _ hEdge ih

/-- Arbitrary graph paths, not merely direct wires: valid cannot gate arithmetic state. -/
theorem public_valid_cannot_reach_arithmetic_state (target : Nat)
    (ht : target ∈ arithmeticStateNodes) : ¬ Reach flatNodeEdges 864 target := by
  intro h
  have hc := public_valid_reach_stays_in_cone h (by decide : 864 ∈ publicValidCone)
  have disjoint : ∀ n ∈ arithmeticStateNodes, n ∉ publicValidCone := by decide
  exact disjoint target ht hc

/-- The external accumulator input is a bypass payload, not local accumulation feedback. -/
theorem chain_payload_cannot_reach_arithmetic_state (target : Nat)
    (ht : target ∈ arithmeticStateNodes) : ¬ Reach flatNodeEdges 862 target := by
  intro h
  have hc := chain_payload_reach_stays_in_cone h (by decide : 862 ∈ chainPayloadCone)
  have disjoint : ∀ n ∈ arithmeticStateNodes, n ∉ chainPayloadCone := by decide
  exact disjoint target ht hc

/-- Literal contracts keep every SID, port, parameter and edge observable. -/
theorem parentNodes_exact :
    parentNodes = (
      [ ⟨860, "a+bi", "Inport", 0, 1⟩,
        ⟨861, "c+di", "Inport", 0, 1⟩,
        ⟨862, "acc_in", "Inport", 0, 1⟩,
        ⟨863, "sync", "Inport", 0, 1⟩,
        ⟨864, "valid_in", "Inport", 0, 1⟩,
        ⟨865, "Constant1", "Constant", 0, 1⟩,
        ⟨866, "Constant2", "Constant", 0, 1⟩,
        ⟨867, "Counter", "Counter", 1, 1⟩,
        ⟨868, "Delay", "Delay", 1, 1⟩,
        ⟨869, "Relational", "Relational", 2, 1⟩,
        ⟨870, "Terminator", "Terminator", 1, 0⟩,
        ⟨871, "acc", "SubSystem", 4, 2⟩,
        ⟨886, "acc1", "SubSystem", 4, 2⟩,
        ⟨901, "c_to_ri1", "SubSystem", 1, 2⟩,
        ⟨909, "c_to_ri2", "SubSystem", 1, 2⟩,
        ⟨917, "cmult*", "SubSystem", 2, 1⟩,
        ⟨918, "ri_to_c", "SubSystem", 2, 1⟩,
        ⟨925, "acc_out", "Outport", 1, 0⟩,
        ⟨926, "valid_out", "Outport", 1, 0⟩ ]) := rfl

theorem parentWires_exact :
    parentWires = (
      [ wire 917 1 901 1, wire 864 1 886 4, wire 886 2 926 1,
        wire 871 2 870 1, wire 866 1 871 4, wire 868 1 867 1,
        wire 863 1 868 1, wire 865 1 869 2, wire 867 1 869 1,
        wire 869 1 886 1, wire 869 1 871 1, wire 909 2 886 3,
        wire 918 1 925 1, wire 886 1 918 2, wire 862 1 909 1,
        wire 861 1 917 2, wire 860 1 917 1, wire 901 1 871 2,
        wire 901 2 886 2, wire 871 1 918 1, wire 909 1 871 3 ]) := rfl

theorem publicInputs_exact :
    publicInputs = (
      [(860, "a+bi", 1), (861, "c+di", 2), (862, "acc_in", 3),
       (863, "sync", 4), (864, "valid_in", 5)]) := rfl

theorem publicOutputs_exact :
    publicOutputs = (
      [(925, "acc_out", 1), (926, "valid_out", 2)]) := rfl

theorem maskDefaults_exact :
    maskDefaults = (
      [("acc_len", "128"), ("n_bits_a", "4"), ("bin_pt_a", "3"),
       ("n_bits_b", "4"), ("bin_pt_b", "3"), ("quantization", "Truncate"),
       ("overflow", "Wrap"), ("mult_latency", "1"), ("add_latency", "1"),
       ("in_latency", "0"), ("conv_latency", "0"),
       ("multiplier_implementation", "embedded multiplier core")]) := rfl

theorem derivedExpressions_exact :
    derivedExpressions = (
      [("bit_growth", "ceil(log2(acc_len))"),
       ("n_bits_out", "n_bits_a + n_bits_b + 1 + bit_growth"),
       ("bin_pt_out", "bin_pt_a + bin_pt_b"),
       ("sync_delay", "add_latency + mult_latency - 1"),
       ("counter_limit", "acc_len - 1"),
       ("chain_binary_point", "n_bits_out - bit_growth - 3")]) := rfl

theorem forcedChildSettings_exact :
    forcedChildSettings = (
      [("conjugated", "on"), ("in_latency", "0"), ("conv_latency", "0")]) := rfl

theorem retainedChildSettings_exact :
    retainedChildSettings = (
      [("quantization", "Truncate"), ("overflow", "Wrap"),
       ("async", "off"), ("pipelined_enable", "on")]) := rfl

theorem fallbackChildSettings_exact :
    fallbackChildSettings = (
      [("floating_point", "0"), ("pipeline_cmult_en", "off"),
       ("pipeline_latency", "2")]) := rfl

theorem implementationOptions_exact :
    implementationOptions = (
      [.behavioral, .standard, .embedded]) := rfl

theorem realAccWires_exact :
    realAccWires = (
      [ wire 876 1 882 3, wire 882 1 884 1, wire 874 1 882 2,
        wire 875 1 879 1, wire 877 1 883 3, wire 883 1 885 1,
        wire 873 1 878 1, wire 872 1 881 1, wire 880 1 883 1,
        wire 880 1 882 1, wire 878 1 876 1, wire 881 1 876 2,
        wire 881 1 880 1, wire 879 1 883 2 ]) := rfl

theorem imagAccWires_exact :
    imagAccWires = (
      [ wire 894 1 898 2, wire 896 1 895 1, wire 896 1 891 2,
        wire 893 1 891 1, wire 895 1 897 1, wire 895 1 898 1,
        wire 887 1 896 1, wire 888 1 893 1, wire 898 1 900 1,
        wire 892 1 898 3, wire 890 1 894 1, wire 889 1 897 2,
        wire 897 1 899 1, wire 891 1 897 3 ]) := rfl

theorem accumulatorSettings_exact :
    accumulatorSettings = (
      [("operation", "Add"), ("n_bits", "n_bits_out"), ("overflow", "Wrap"),
       ("scale", "1"), ("rst", "on"), ("hasbypass", "on"),
       ("en", "off"), ("latency", "1")]) := rfl

theorem muxSettings_exact :
    muxSettings = (
      [("inputs", "2"), ("en", "off"), ("latency", "2"),
       ("precision", "Full"), ("arith_type", "Signed  (2's comp)")]) := rfl

theorem counterSettings_exact :
    counterSettings = (
      [("cnt_type", "Count Limited"), ("cnt_to", "acc_len - 1"),
       ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"),
       ("arith_type", "Unsigned"), ("n_bits", "bit_growth"),
       ("bin_pt", "0"), ("load_pin", "off"), ("rst", "on"), ("en", "off")]) := rfl

theorem relationalSettings_exact :
    relationalSettings = (
      [("mode", "a=b"), ("op_type", "Bool"), ("en", "off"), ("latency", "1")]) := rfl

theorem flatWires_exact :
    flatWires = (
      parentWires.map flattenWire ++ realAccWires ++ imagAccWires) := rfl

theorem flatNodeEdges_exact :
    flatNodeEdges = (
      flatWires.map fun e => (e.src.sid, e.dst.sid)) := rfl

theorem publicValidCone_exact :
    publicValidCone = [864, 890, 894, 898, 900, 926] := rfl

theorem chainPayloadCone_exact :
    chainPayloadCone = [862, 909, 874, 889, 882, 897, 884, 899, 918, 925] := rfl

theorem arithmeticStateNodes_exact :
    arithmeticStateNodes = [867, 876, 891] := rfl

/-- The fixed child requests. A target rebuild has no product pipeline,
enable fanout or valid delay. Unspecified vendor parameters are not generated. -/
abbrev Settings := List (String × String)

def switchText (b : Bool) : String := if b then "on" else "off"

def multRequest (c : Config) : Settings :=
  [("use_behavioral_HDL", switchText (generate c).behavioral),
   ("use_embedded", switchText (generate c).embedded), ("en", "off"),
   ("latency", toString c.mulLatency), ("precision", "Full")]

def addRequest (c : Config) (mode : String) : Settings :=
  [("en", "off"), ("use_behavioral_HDL", "on"), ("pipelined", "on"),
   ("latency", toString c.addLatency), ("use_rpm", "on"), ("precision", "Full"), ("mode", mode)]

def convertRequest (c : Config) : Settings :=
  [("en", "off"), ("n_bits", toString (accumulatorWidth c)), ("bin_pt", toString (productPoint c)),
   ("quantization", "Truncate"), ("overflow", "Wrap"), ("pipeline", "on"), ("latency", "0")]

def repeatFour (s : String) : String := "[" ++ s ++ " " ++ s ++ " " ++ s ++ " " ++ s ++ "]"

def expandRequest (w : Nat) (p : Int) : Settings :=
  [("mode", "divisions of equal size"), ("outputNum", "4"),
   ("outputWidth", repeatFour (toString w)), ("outputBinaryPt", repeatFour (toString p)),
   ("outputArithmeticType", "[1 1 1 1]")]

def replicaRequest : Settings := [("replication", "2"), ("csp_latency", "0"), ("misc", "off")]

def cmultRequests (c : Config) : List (Nat × Settings) :=
  [(1,[("Port","1")]), (2,[("Port","2")]), (3, replicaRequest), (4, replicaRequest),
   (5, expandRequest c.aWidth c.aPoint), (6, expandRequest c.bWidth c.bPoint),
   (7, multRequest c), (8, multRequest c), (9, multRequest c), (10, multRequest c),
   (11, addRequest c "Addition"), (12, addRequest c "Subtraction"),
   (13, convertRequest c), (14, convertRequest c), (15, [("LinkStatus","inactive")]),
   (16, [("Port","1")])]

def sliceRequest (w lane : Nat) : Settings :=
  [("boolean_output","off"), ("nbits",toString w), ("bit1",toString (-(lane * w : Nat) : Int))]

def reinterpretRequest (arith point : String) : Settings :=
  [("force_arith_type","on"), ("arith_type",arith), ("force_bin_pt","on"), ("bin_pt",point)]

def laneRequests (w : Nat) (p : Int) : List (Nat × Settings) :=
  let signed := reinterpretRequest "Signed  (2's comp)" (toString p)
  [(9, []), (59,sliceRequest w 0), (60,signed), (61,[("Port","1")]),
   (62,sliceRequest w 1), (63,signed), (64,[("Port","2")]),
   (13,sliceRequest w 2), (11,signed), (65,[("Port","3")]),
   (12,sliceRequest w 3), (10,signed), (15,[("Port","4")])]

def replicateRequests : List (Nat × Settings) :=
  [(6,[("Port","1")]), (7,[("inputNum","2")]), (8,[("Port","1")])]

def createRequests : List (Nat × Settings) :=
  [(7,[]), (4,[("num_inputs","2")]), (2,[]), (5,reinterpretRequest "Unsigned" "0"),
   (3,[]), (6,reinterpretRequest "Unsigned" "0")]

theorem switchText_exact (b : Bool) :
    switchText b = if b then "on" else "off" := rfl

theorem multRequest_exact (c : Config) :
    multRequest c = (
      [("use_behavioral_HDL", switchText (generate c).behavioral),
       ("use_embedded", switchText (generate c).embedded), ("en", "off"),
       ("latency", toString c.mulLatency), ("precision", "Full")]) := rfl

theorem addRequest_exact (c : Config) (mode : String) :
    addRequest c mode = (
      [("en", "off"), ("use_behavioral_HDL", "on"), ("pipelined", "on"),
       ("latency", toString c.addLatency), ("use_rpm", "on"), ("precision", "Full"), ("mode", mode)]) := rfl

theorem convertRequest_exact (c : Config) :
    convertRequest c = (
      [("en", "off"), ("n_bits", toString (accumulatorWidth c)), ("bin_pt", toString (productPoint c)),
       ("quantization", "Truncate"), ("overflow", "Wrap"), ("pipeline", "on"), ("latency", "0")]) := rfl

theorem repeatFour_exact (s : String) :
    repeatFour s = "[" ++ s ++ " " ++ s ++ " " ++ s ++ " " ++ s ++ "]" := rfl

theorem expandRequest_exact (w : Nat) (p : Int) :
    expandRequest w p = (
      [("mode", "divisions of equal size"), ("outputNum", "4"),
       ("outputWidth", repeatFour (toString w)), ("outputBinaryPt", repeatFour (toString p)),
       ("outputArithmeticType", "[1 1 1 1]")]) := rfl

theorem replicaRequest_exact :
    replicaRequest = [("replication", "2"), ("csp_latency", "0"), ("misc", "off")] := rfl

theorem cmultRequests_exact (c : Config) :
    cmultRequests c = (
      [(1,[("Port","1")]), (2,[("Port","2")]), (3, replicaRequest), (4, replicaRequest),
       (5, expandRequest c.aWidth c.aPoint), (6, expandRequest c.bWidth c.bPoint),
       (7, multRequest c), (8, multRequest c), (9, multRequest c), (10, multRequest c),
       (11, addRequest c "Addition"), (12, addRequest c "Subtraction"),
       (13, convertRequest c), (14, convertRequest c), (15, [("LinkStatus","inactive")]),
       (16, [("Port","1")])]) := rfl

theorem sliceRequest_exact (w lane : Nat) :
    sliceRequest w lane = (
      [("boolean_output","off"), ("nbits",toString w), ("bit1",toString (-(lane * w : Nat) : Int))]) := rfl

theorem reinterpretRequest_exact (arith point : String) :
    reinterpretRequest arith point = (
      [("force_arith_type","on"), ("arith_type",arith), ("force_bin_pt","on"), ("bin_pt",point)]) := rfl

theorem laneRequests_exact (w : Nat) (p : Int) :
    laneRequests w p = (
      let signed := reinterpretRequest "Signed  (2's comp)" (toString p)
      [(9, []), (59,sliceRequest w 0), (60,signed), (61,[("Port","1")]),
       (62,sliceRequest w 1), (63,signed), (64,[("Port","2")]),
       (13,sliceRequest w 2), (11,signed), (65,[("Port","3")]),
       (12,sliceRequest w 3), (10,signed), (15,[("Port","4")])]) := rfl

theorem replicateRequests_exact :
    replicateRequests = (
      [(6,[("Port","1")]), (7,[("inputNum","2")]), (8,[("Port","1")])]) := rfl

theorem createRequests_exact :
    createRequests = (
      [(7,[]), (4,[("num_inputs","2")]), (2,[]), (5,reinterpretRequest "Unsigned" "0"),
       (3,[]), (6,reinterpretRequest "Unsigned" "0")]) := rfl

/-- SIDs in referenced systems use the final numeric segment within the
containing system. The recursive references retain the full ancestry. -/
structure Drawing where
  system : String
  nodes : List Node
  wires : List Wire
  saved : List (Nat × Settings)
  requested : List (Nat × Settings)
  children : List (Nat × Drawing)

def settings920 : Settings :=
  [ ("Port", "2") ]

theorem settings920_exact :
    settings920 = (
      [ ("Port", "2") ]) := rfl

def settings921 : Settings :=
  [ ("MultithreadedSim", "auto"), ("num_inputs", "2"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "9.2.01"),
    ("SourceBlock", "xbsIndex_r4/Concat") ]

theorem settings921_exact :
    settings921 = (
      [ ("MultithreadedSim", "auto"), ("num_inputs", "2"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "9.2.01"),
        ("SourceBlock", "xbsIndex_r4/Concat") ]) := rfl

def settings922 : Settings :=
  [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Unsigned"),
    ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"),
    ("block_type", "reinterpret"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]

theorem settings922_exact :
    settings922 = (
      [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Unsigned"),
        ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"),
        ("block_type", "reinterpret"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]) := rfl

def nodes918 : List Node :=
  [ ⟨919, "In1", "Inport", 0, 1⟩, ⟨920, "In2", "Inport", 0, 1⟩,
    ⟨921, "Concat", "Concat", 2, 1⟩, ⟨922, "Reinterpret", "Reinterpret", 1, 1⟩,
    ⟨923, "Reinterpret1", "Reinterpret", 1, 1⟩, ⟨924, "Out1", "Outport", 1, 0⟩ ]

theorem nodes918_exact :
    nodes918 = (
      [ ⟨919, "In1", "Inport", 0, 1⟩, ⟨920, "In2", "Inport", 0, 1⟩,
        ⟨921, "Concat", "Concat", 2, 1⟩, ⟨922, "Reinterpret", "Reinterpret", 1, 1⟩,
        ⟨923, "Reinterpret1", "Reinterpret", 1, 1⟩, ⟨924, "Out1", "Outport", 1, 0⟩ ]) := rfl

def wires918 : List Wire :=
  [ wire 922 1 921 1, wire 923 1 921 2, wire 919 1 922 1,
    wire 921 1 924 1, wire 920 1 923 1 ]

theorem wires918_exact :
    wires918 = (
      [ wire 922 1 921 1, wire 923 1 921 2, wire 919 1 922 1,
        wire 921 1 924 1, wire 920 1 923 1 ]) := rfl

def saved918 : List (Nat × Settings) :=
  [ (920, settings920), (921, settings921), (922, settings922),
    (923, settings922) ]

theorem saved918_exact :
    saved918 = (
      [ (920, settings920), (921, settings921), (922, settings922),
        (923, settings922) ]) := rfl

def drawing918 (_c : Config) : Drawing :=
  ⟨"system_918", nodes918, wires918, saved918, [],
    []⟩

theorem drawing918_exact (_c : Config) :
    drawing918 _c = (
      ⟨"system_918", nodes918, wires918, saved918, [],
        []⟩) := rfl

def settings917_6_10 : Settings :=
  [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
    ("force_bin_pt", "on"), ("bin_pt", "3"), ("has_advanced_control", "0"),
    ("block_type", "reinterpret"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]

theorem settings917_6_10_exact :
    settings917_6_10 = (
      [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
        ("force_bin_pt", "on"), ("bin_pt", "3"), ("has_advanced_control", "0"),
        ("block_type", "reinterpret"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]) := rfl

def settings917_6_12 : Settings :=
  [ ("MultithreadedSim", "auto"), ("nbits", "4"), ("boolean_output", "off"),
    ("mode", "Upper Bit Location + Width"), ("bit1", "-12"), ("base1", "MSB of Input"),
    ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "slice"), ("SourceBlock", "xbsIndex_r4/Slice") ]

theorem settings917_6_12_exact :
    settings917_6_12 = (
      [ ("MultithreadedSim", "auto"), ("nbits", "4"), ("boolean_output", "off"),
        ("mode", "Upper Bit Location + Width"), ("bit1", "-12"), ("base1", "MSB of Input"),
        ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "slice"), ("SourceBlock", "xbsIndex_r4/Slice") ]) := rfl

def settings917_6_13 : Settings :=
  [ ("MultithreadedSim", "auto"), ("nbits", "4"), ("boolean_output", "off"),
    ("mode", "Upper Bit Location + Width"), ("bit1", "-8"), ("base1", "MSB of Input"),
    ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "slice"), ("SourceBlock", "xbsIndex_r4/Slice") ]

theorem settings917_6_13_exact :
    settings917_6_13 = (
      [ ("MultithreadedSim", "auto"), ("nbits", "4"), ("boolean_output", "off"),
        ("mode", "Upper Bit Location + Width"), ("bit1", "-8"), ("base1", "MSB of Input"),
        ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "slice"), ("SourceBlock", "xbsIndex_r4/Slice") ]) := rfl

def settings917_6_62 : Settings :=
  [ ("MultithreadedSim", "auto"), ("nbits", "4"), ("boolean_output", "off"),
    ("mode", "Upper Bit Location + Width"), ("bit1", "-4"), ("base1", "MSB of Input"),
    ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "slice"), ("SourceBlock", "xbsIndex_r4/Slice") ]

theorem settings917_6_62_exact :
    settings917_6_62 = (
      [ ("MultithreadedSim", "auto"), ("nbits", "4"), ("boolean_output", "off"),
        ("mode", "Upper Bit Location + Width"), ("bit1", "-4"), ("base1", "MSB of Input"),
        ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "slice"), ("SourceBlock", "xbsIndex_r4/Slice") ]) := rfl

def settings917_6_59 : Settings :=
  [ ("MultithreadedSim", "auto"), ("nbits", "4"), ("boolean_output", "off"),
    ("mode", "Upper Bit Location + Width"), ("bit1", "0"), ("base1", "MSB of Input"),
    ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "slice"), ("SourceBlock", "xbsIndex_r4/Slice") ]

theorem settings917_6_59_exact :
    settings917_6_59 = (
      [ ("MultithreadedSim", "auto"), ("nbits", "4"), ("boolean_output", "off"),
        ("mode", "Upper Bit Location + Width"), ("bit1", "0"), ("base1", "MSB of Input"),
        ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "slice"), ("SourceBlock", "xbsIndex_r4/Slice") ]) := rfl

def settings917_6_65 : Settings :=
  [ ("Port", "3") ]

theorem settings917_6_65_exact :
    settings917_6_65 = (
      [ ("Port", "3") ]) := rfl

def settings917_6_15 : Settings :=
  [ ("Port", "4") ]

theorem settings917_6_15_exact :
    settings917_6_15 = (
      [ ("Port", "4") ]) := rfl

def nodes917_6 : List Node :=
  [ ⟨9, "bus_in", "Inport", 0, 1⟩, ⟨10, "reinterpret1", "Reinterpret", 1, 1⟩,
    ⟨11, "reinterpret2", "Reinterpret", 1, 1⟩, ⟨63, "reinterpret3", "Reinterpret", 1, 1⟩,
    ⟨60, "reinterpret4", "Reinterpret", 1, 1⟩, ⟨12, "slice1", "Slice", 1, 1⟩,
    ⟨13, "slice2", "Slice", 1, 1⟩, ⟨62, "slice3", "Slice", 1, 1⟩,
    ⟨59, "slice4", "Slice", 1, 1⟩, ⟨61, "msb_out4", "Outport", 1, 0⟩,
    ⟨64, "out3", "Outport", 1, 0⟩, ⟨65, "out2", "Outport", 1, 0⟩,
    ⟨15, "lsb_out1", "Outport", 1, 0⟩ ]

theorem nodes917_6_exact :
    nodes917_6 = (
      [ ⟨9, "bus_in", "Inport", 0, 1⟩, ⟨10, "reinterpret1", "Reinterpret", 1, 1⟩,
        ⟨11, "reinterpret2", "Reinterpret", 1, 1⟩, ⟨63, "reinterpret3", "Reinterpret", 1, 1⟩,
        ⟨60, "reinterpret4", "Reinterpret", 1, 1⟩, ⟨12, "slice1", "Slice", 1, 1⟩,
        ⟨13, "slice2", "Slice", 1, 1⟩, ⟨62, "slice3", "Slice", 1, 1⟩,
        ⟨59, "slice4", "Slice", 1, 1⟩, ⟨61, "msb_out4", "Outport", 1, 0⟩,
        ⟨64, "out3", "Outport", 1, 0⟩, ⟨65, "out2", "Outport", 1, 0⟩,
        ⟨15, "lsb_out1", "Outport", 1, 0⟩ ]) := rfl

def wires917_6 : List Wire :=
  [ wire 9 1 59 1, wire 9 1 62 1, wire 9 1 13 1,
    wire 9 1 12 1, wire 59 1 60 1, wire 60 1 61 1,
    wire 62 1 63 1, wire 63 1 64 1, wire 13 1 11 1,
    wire 11 1 65 1, wire 12 1 10 1, wire 10 1 15 1 ]

theorem wires917_6_exact :
    wires917_6 = (
      [ wire 9 1 59 1, wire 9 1 62 1, wire 9 1 13 1,
        wire 9 1 12 1, wire 59 1 60 1, wire 60 1 61 1,
        wire 62 1 63 1, wire 63 1 64 1, wire 13 1 11 1,
        wire 11 1 65 1, wire 12 1 10 1, wire 10 1 15 1 ]) := rfl

def saved917_6 : List (Nat × Settings) :=
  [ (10, settings917_6_10), (11, settings917_6_10), (63, settings917_6_10),
    (60, settings917_6_10), (12, settings917_6_12), (13, settings917_6_13),
    (62, settings917_6_62), (59, settings917_6_59), (64, settings920),
    (65, settings917_6_65), (15, settings917_6_15) ]

theorem saved917_6_exact :
    saved917_6 = (
      [ (10, settings917_6_10), (11, settings917_6_10), (63, settings917_6_10),
        (60, settings917_6_10), (12, settings917_6_12), (13, settings917_6_13),
        (62, settings917_6_62), (59, settings917_6_59), (64, settings920),
        (65, settings917_6_65), (15, settings917_6_15) ]) := rfl

def drawing917_6 (c : Config) : Drawing :=
  ⟨"system_917_6", nodes917_6, wires917_6, saved917_6, laneRequests c.bWidth c.bPoint,
    []⟩

theorem drawing917_6_exact (c : Config) :
    drawing917_6 c = (
      ⟨"system_917_6", nodes917_6, wires917_6, saved917_6, laneRequests c.bWidth c.bPoint,
        []⟩) := rfl

def nodes917_5 : List Node :=
  [ ⟨9, "bus_in", "Inport", 0, 1⟩, ⟨10, "reinterpret1", "Reinterpret", 1, 1⟩,
    ⟨11, "reinterpret2", "Reinterpret", 1, 1⟩, ⟨63, "reinterpret3", "Reinterpret", 1, 1⟩,
    ⟨60, "reinterpret4", "Reinterpret", 1, 1⟩, ⟨12, "slice1", "Slice", 1, 1⟩,
    ⟨13, "slice2", "Slice", 1, 1⟩, ⟨62, "slice3", "Slice", 1, 1⟩,
    ⟨59, "slice4", "Slice", 1, 1⟩, ⟨61, "msb_out4", "Outport", 1, 0⟩,
    ⟨64, "out3", "Outport", 1, 0⟩, ⟨65, "out2", "Outport", 1, 0⟩,
    ⟨15, "lsb_out1", "Outport", 1, 0⟩ ]

theorem nodes917_5_exact :
    nodes917_5 = (
      [ ⟨9, "bus_in", "Inport", 0, 1⟩, ⟨10, "reinterpret1", "Reinterpret", 1, 1⟩,
        ⟨11, "reinterpret2", "Reinterpret", 1, 1⟩, ⟨63, "reinterpret3", "Reinterpret", 1, 1⟩,
        ⟨60, "reinterpret4", "Reinterpret", 1, 1⟩, ⟨12, "slice1", "Slice", 1, 1⟩,
        ⟨13, "slice2", "Slice", 1, 1⟩, ⟨62, "slice3", "Slice", 1, 1⟩,
        ⟨59, "slice4", "Slice", 1, 1⟩, ⟨61, "msb_out4", "Outport", 1, 0⟩,
        ⟨64, "out3", "Outport", 1, 0⟩, ⟨65, "out2", "Outport", 1, 0⟩,
        ⟨15, "lsb_out1", "Outport", 1, 0⟩ ]) := rfl

def wires917_5 : List Wire :=
  [ wire 9 1 59 1, wire 9 1 62 1, wire 9 1 13 1,
    wire 9 1 12 1, wire 59 1 60 1, wire 60 1 61 1,
    wire 62 1 63 1, wire 63 1 64 1, wire 13 1 11 1,
    wire 11 1 65 1, wire 12 1 10 1, wire 10 1 15 1 ]

theorem wires917_5_exact :
    wires917_5 = (
      [ wire 9 1 59 1, wire 9 1 62 1, wire 9 1 13 1,
        wire 9 1 12 1, wire 59 1 60 1, wire 60 1 61 1,
        wire 62 1 63 1, wire 63 1 64 1, wire 13 1 11 1,
        wire 11 1 65 1, wire 12 1 10 1, wire 10 1 15 1 ]) := rfl

def saved917_5 : List (Nat × Settings) :=
  [ (10, settings917_6_10), (11, settings917_6_10), (63, settings917_6_10),
    (60, settings917_6_10), (12, settings917_6_12), (13, settings917_6_13),
    (62, settings917_6_62), (59, settings917_6_59), (64, settings920),
    (65, settings917_6_65), (15, settings917_6_15) ]

theorem saved917_5_exact :
    saved917_5 = (
      [ (10, settings917_6_10), (11, settings917_6_10), (63, settings917_6_10),
        (60, settings917_6_10), (12, settings917_6_12), (13, settings917_6_13),
        (62, settings917_6_62), (59, settings917_6_59), (64, settings920),
        (65, settings917_6_65), (15, settings917_6_15) ]) := rfl

def drawing917_5 (c : Config) : Drawing :=
  ⟨"system_917_5", nodes917_5, wires917_5, saved917_5, laneRequests c.aWidth c.aPoint,
    []⟩

theorem drawing917_5_exact (c : Config) :
    drawing917_5 c = (
      ⟨"system_917_5", nodes917_5, wires917_5, saved917_5, laneRequests c.aWidth c.aPoint,
        []⟩) := rfl

def settings917_4_7_4 : Settings :=
  [ ("MultithreadedSim", "auto"), ("num_inputs", "2"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "11.4"),
    ("SourceBlock", "xbsIndex_r4/Concat") ]

theorem settings917_4_7_4_exact :
    settings917_4_7_4 = (
      [ ("MultithreadedSim", "auto"), ("num_inputs", "2"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "11.4"),
        ("SourceBlock", "xbsIndex_r4/Concat") ]) := rfl

def settings917_4_7_5 : Settings :=
  [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Unsigned"),
    ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"),
    ("block_type", "reinterpret"), ("block_version", "11.4"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]

theorem settings917_4_7_5_exact :
    settings917_4_7_5 = (
      [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Unsigned"),
        ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"),
        ("block_type", "reinterpret"), ("block_version", "11.4"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]) := rfl

def nodes917_4_7 : List Node :=
  [ ⟨2, "in1", "Inport", 0, 1⟩, ⟨3, "in2", "Inport", 0, 1⟩,
    ⟨4, "concatenate", "Concat", 2, 1⟩, ⟨5, "reinterpret1", "Reinterpret", 1, 1⟩,
    ⟨6, "reinterpret2", "Reinterpret", 1, 1⟩, ⟨7, "bus_out", "Outport", 1, 0⟩ ]

theorem nodes917_4_7_exact :
    nodes917_4_7 = (
      [ ⟨2, "in1", "Inport", 0, 1⟩, ⟨3, "in2", "Inport", 0, 1⟩,
        ⟨4, "concatenate", "Concat", 2, 1⟩, ⟨5, "reinterpret1", "Reinterpret", 1, 1⟩,
        ⟨6, "reinterpret2", "Reinterpret", 1, 1⟩, ⟨7, "bus_out", "Outport", 1, 0⟩ ]) := rfl

def wires917_4_7 : List Wire :=
  [ wire 4 1 7 1, wire 2 1 5 1, wire 5 1 4 1,
    wire 3 1 6 1, wire 6 1 4 2 ]

theorem wires917_4_7_exact :
    wires917_4_7 = (
      [ wire 4 1 7 1, wire 2 1 5 1, wire 5 1 4 1,
        wire 3 1 6 1, wire 6 1 4 2 ]) := rfl

def saved917_4_7 : List (Nat × Settings) :=
  [ (3, settings920), (4, settings917_4_7_4), (5, settings917_4_7_5),
    (6, settings917_4_7_5) ]

theorem saved917_4_7_exact :
    saved917_4_7 = (
      [ (3, settings920), (4, settings917_4_7_4), (5, settings917_4_7_5),
        (6, settings917_4_7_5) ]) := rfl

def drawing917_4_7 (_c : Config) : Drawing :=
  ⟨"system_917_4_7", nodes917_4_7, wires917_4_7, saved917_4_7, createRequests,
    []⟩

theorem drawing917_4_7_exact (_c : Config) :
    drawing917_4_7 _c = (
      ⟨"system_917_4_7", nodes917_4_7, wires917_4_7, saved917_4_7, createRequests,
        []⟩) := rfl

def settings917_4_7 : Settings :=
  [ ("inputNum", "2"), ("AncestorBlock", "casper_library_flow_control/bus_create") ]

theorem settings917_4_7_exact :
    settings917_4_7 = (
      [ ("inputNum", "2"), ("AncestorBlock", "casper_library_flow_control/bus_create") ]) := rfl

def nodes917_4 : List Node :=
  [ ⟨6, "in", "Inport", 0, 1⟩, ⟨7, "bussify", "SubSystem", 2, 1⟩,
    ⟨8, "out", "Outport", 1, 0⟩ ]

theorem nodes917_4_exact :
    nodes917_4 = (
      [ ⟨6, "in", "Inport", 0, 1⟩, ⟨7, "bussify", "SubSystem", 2, 1⟩,
        ⟨8, "out", "Outport", 1, 0⟩ ]) := rfl

def wires917_4 : List Wire :=
  [ wire 6 1 7 1, wire 6 1 7 2, wire 7 1 8 1 ]

theorem wires917_4_exact :
    wires917_4 = (
      [ wire 6 1 7 1, wire 6 1 7 2, wire 7 1 8 1 ]) := rfl

def saved917_4 : List (Nat × Settings) :=
  [ (7, settings917_4_7) ]

theorem saved917_4_exact :
    saved917_4 = (
      [ (7, settings917_4_7) ]) := rfl

def drawing917_4 (c : Config) : Drawing :=
  ⟨"system_917_4", nodes917_4, wires917_4, saved917_4, replicateRequests,
    [(7, drawing917_4_7 c)]⟩

theorem drawing917_4_exact (c : Config) :
    drawing917_4 c = (
      ⟨"system_917_4", nodes917_4, wires917_4, saved917_4, replicateRequests,
        [(7, drawing917_4_7 c)]⟩) := rfl

def nodes917_3_7 : List Node :=
  [ ⟨2, "in1", "Inport", 0, 1⟩, ⟨3, "in2", "Inport", 0, 1⟩,
    ⟨4, "concatenate", "Concat", 2, 1⟩, ⟨5, "reinterpret1", "Reinterpret", 1, 1⟩,
    ⟨6, "reinterpret2", "Reinterpret", 1, 1⟩, ⟨7, "bus_out", "Outport", 1, 0⟩ ]

theorem nodes917_3_7_exact :
    nodes917_3_7 = (
      [ ⟨2, "in1", "Inport", 0, 1⟩, ⟨3, "in2", "Inport", 0, 1⟩,
        ⟨4, "concatenate", "Concat", 2, 1⟩, ⟨5, "reinterpret1", "Reinterpret", 1, 1⟩,
        ⟨6, "reinterpret2", "Reinterpret", 1, 1⟩, ⟨7, "bus_out", "Outport", 1, 0⟩ ]) := rfl

def wires917_3_7 : List Wire :=
  [ wire 4 1 7 1, wire 2 1 5 1, wire 5 1 4 1,
    wire 3 1 6 1, wire 6 1 4 2 ]

theorem wires917_3_7_exact :
    wires917_3_7 = (
      [ wire 4 1 7 1, wire 2 1 5 1, wire 5 1 4 1,
        wire 3 1 6 1, wire 6 1 4 2 ]) := rfl

def saved917_3_7 : List (Nat × Settings) :=
  [ (3, settings920), (4, settings917_4_7_4), (5, settings917_4_7_5),
    (6, settings917_4_7_5) ]

theorem saved917_3_7_exact :
    saved917_3_7 = (
      [ (3, settings920), (4, settings917_4_7_4), (5, settings917_4_7_5),
        (6, settings917_4_7_5) ]) := rfl

def drawing917_3_7 (_c : Config) : Drawing :=
  ⟨"system_917_3_7", nodes917_3_7, wires917_3_7, saved917_3_7, createRequests,
    []⟩

theorem drawing917_3_7_exact (_c : Config) :
    drawing917_3_7 _c = (
      ⟨"system_917_3_7", nodes917_3_7, wires917_3_7, saved917_3_7, createRequests,
        []⟩) := rfl

def nodes917_3 : List Node :=
  [ ⟨6, "in", "Inport", 0, 1⟩, ⟨7, "bussify", "SubSystem", 2, 1⟩,
    ⟨8, "out", "Outport", 1, 0⟩ ]

theorem nodes917_3_exact :
    nodes917_3 = (
      [ ⟨6, "in", "Inport", 0, 1⟩, ⟨7, "bussify", "SubSystem", 2, 1⟩,
        ⟨8, "out", "Outport", 1, 0⟩ ]) := rfl

def wires917_3 : List Wire :=
  [ wire 6 1 7 1, wire 6 1 7 2, wire 7 1 8 1 ]

theorem wires917_3_exact :
    wires917_3 = (
      [ wire 6 1 7 1, wire 6 1 7 2, wire 7 1 8 1 ]) := rfl

def saved917_3 : List (Nat × Settings) :=
  [ (7, settings917_4_7) ]

theorem saved917_3_exact :
    saved917_3 = (
      [ (7, settings917_4_7) ]) := rfl

def drawing917_3 (c : Config) : Drawing :=
  ⟨"system_917_3", nodes917_3, wires917_3, saved917_3, replicateRequests,
    [(7, drawing917_3_7 c)]⟩

theorem drawing917_3_exact (c : Config) :
    drawing917_3 c = (
      ⟨"system_917_3", nodes917_3, wires917_3, saved917_3, replicateRequests,
        [(7, drawing917_3_7 c)]⟩) := rfl

def settings917_15_3 : Settings :=
  [ ("MultithreadedSim", "auto"), ("num_inputs", "2"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "9.1.01"),
    ("SourceBlock", "xbsIndex_r4/Concat") ]

theorem settings917_15_3_exact :
    settings917_15_3 = (
      [ ("MultithreadedSim", "auto"), ("num_inputs", "2"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "9.1.01"),
        ("SourceBlock", "xbsIndex_r4/Concat") ]) := rfl

def settings917_15_4 : Settings :=
  [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Unsigned"),
    ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"),
    ("block_type", "reinterpret"), ("block_version", "9.1.01"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]

theorem settings917_15_4_exact :
    settings917_15_4 = (
      [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Unsigned"),
        ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"),
        ("block_type", "reinterpret"), ("block_version", "9.1.01"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]) := rfl

def nodes917_15 : List Node :=
  [ ⟨1, "re", "Inport", 0, 1⟩, ⟨2, "im", "Inport", 0, 1⟩,
    ⟨3, "concat", "Concat", 2, 1⟩, ⟨4, "force_im", "Reinterpret", 1, 1⟩,
    ⟨5, "force_re", "Reinterpret", 1, 1⟩, ⟨6, "c", "Outport", 1, 0⟩ ]

theorem nodes917_15_exact :
    nodes917_15 = (
      [ ⟨1, "re", "Inport", 0, 1⟩, ⟨2, "im", "Inport", 0, 1⟩,
        ⟨3, "concat", "Concat", 2, 1⟩, ⟨4, "force_im", "Reinterpret", 1, 1⟩,
        ⟨5, "force_re", "Reinterpret", 1, 1⟩, ⟨6, "c", "Outport", 1, 0⟩ ]) := rfl

def wires917_15 : List Wire :=
  [ wire 5 1 3 1, wire 4 1 3 2, wire 1 1 5 1,
    wire 3 1 6 1, wire 2 1 4 1 ]

theorem wires917_15_exact :
    wires917_15 = (
      [ wire 5 1 3 1, wire 4 1 3 2, wire 1 1 5 1,
        wire 3 1 6 1, wire 2 1 4 1 ]) := rfl

def saved917_15 : List (Nat × Settings) :=
  [ (2, settings920), (3, settings917_15_3), (4, settings917_15_4),
    (5, settings917_15_4) ]

theorem saved917_15_exact :
    saved917_15 = (
      [ (2, settings920), (3, settings917_15_3), (4, settings917_15_4),
        (5, settings917_15_4) ]) := rfl

def drawing917_15 (_c : Config) : Drawing :=
  ⟨"system_917_15", nodes917_15, wires917_15, saved917_15, [],
    []⟩

theorem drawing917_15_exact (_c : Config) :
    drawing917_15 _c = (
      ⟨"system_917_15", nodes917_15, wires917_15, saved917_15, [],
        []⟩) := rfl

def settings917_5 : Settings :=
  [ ("mode", "divisions of equal size"), ("outputNum", "4"), ("outputWidth", "[4 4 4 4]"),
    ("outputBinaryPt", "[3 3 3 3]"), ("outputArithmeticType", "[1 1 1 1]"), ("show_format", "off"),
    ("outputToWorkspace", "off"), ("variablePrefix", "out"), ("outputToModelAsWell", "on"),
    ("AncestorBlock", "casper_library_flow_control/bus_expand") ]

theorem settings917_5_exact :
    settings917_5 = (
      [ ("mode", "divisions of equal size"), ("outputNum", "4"), ("outputWidth", "[4 4 4 4]"),
        ("outputBinaryPt", "[3 3 3 3]"), ("outputArithmeticType", "[1 1 1 1]"), ("show_format", "off"),
        ("outputToWorkspace", "off"), ("variablePrefix", "out"), ("outputToModelAsWell", "on"),
        ("AncestorBlock", "casper_library_flow_control/bus_expand") ]) := rfl

def settings917_3 : Settings :=
  [ ("replication", "2"), ("csp_latency", "0"), ("misc", "off"),
    ("implementation", "core"), ("AncestorBlock", "casper_library_bus/bus_replicate") ]

theorem settings917_3_exact :
    settings917_3 = (
      [ ("replication", "2"), ("csp_latency", "0"), ("misc", "off"),
        ("implementation", "core"), ("AncestorBlock", "casper_library_bus/bus_replicate") ]) := rfl

def settings917_12 : Settings :=
  [ ("MultithreadedSim", "auto"), ("mode", "Subtraction"), ("use_carryin", "off"),
    ("use_carryout", "off"), ("en", "off"), ("latency", "1"),
    ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "16"),
    ("bin_pt", "14"), ("quantization", "Truncate"), ("overflow", "Wrap"),
    ("use_behavioral_HDL", "on"), ("hw_selection", "DSP48"), ("pipelined", "on"),
    ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0,0,0,0,0,0,0]"), ("has_advanced_control", "0"), ("block_type", "addsub"),
    ("SourceBlock", "xbsIndex_r4/AddSub") ]

theorem settings917_12_exact :
    settings917_12 = (
      [ ("MultithreadedSim", "auto"), ("mode", "Subtraction"), ("use_carryin", "off"),
        ("use_carryout", "off"), ("en", "off"), ("latency", "1"),
        ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "16"),
        ("bin_pt", "14"), ("quantization", "Truncate"), ("overflow", "Wrap"),
        ("use_behavioral_HDL", "on"), ("hw_selection", "DSP48"), ("pipelined", "on"),
        ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0,0,0,0,0,0,0]"), ("has_advanced_control", "0"), ("block_type", "addsub"),
        ("SourceBlock", "xbsIndex_r4/AddSub") ]) := rfl

def settings917_11 : Settings :=
  [ ("MultithreadedSim", "auto"), ("mode", "Addition"), ("use_carryin", "off"),
    ("use_carryout", "off"), ("en", "off"), ("latency", "1"),
    ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "16"),
    ("bin_pt", "14"), ("quantization", "Truncate"), ("overflow", "Wrap"),
    ("use_behavioral_HDL", "on"), ("hw_selection", "DSP48"), ("pipelined", "on"),
    ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0,0,0,0,0,0,0]"), ("has_advanced_control", "0"), ("block_type", "addsub"),
    ("SourceBlock", "xbsIndex_r4/AddSub") ]

theorem settings917_11_exact :
    settings917_11 = (
      [ ("MultithreadedSim", "auto"), ("mode", "Addition"), ("use_carryin", "off"),
        ("use_carryout", "off"), ("en", "off"), ("latency", "1"),
        ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "16"),
        ("bin_pt", "14"), ("quantization", "Truncate"), ("overflow", "Wrap"),
        ("use_behavioral_HDL", "on"), ("hw_selection", "DSP48"), ("pipelined", "on"),
        ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0,0,0,0,0,0,0]"), ("has_advanced_control", "0"), ("block_type", "addsub"),
        ("SourceBlock", "xbsIndex_r4/AddSub") ]) := rfl

def settings917_14 : Settings :=
  [ ("MultithreadedSim", "auto"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"),
    ("n_bits", "16"), ("bin_pt", "6"), ("float_type", "Single"),
    ("exp_bits", "8"), ("fraction_bits", "24"), ("quantization", "Truncate"),
    ("overflow", "Wrap"), ("en", "off"), ("latency", "0"),
    ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0,0,0,0,0,0,0]"), ("has_advanced_control", "0"), ("block_type", "convert"),
    ("SourceBlock", "xbsIndex_r4/Convert") ]

theorem settings917_14_exact :
    settings917_14 = (
      [ ("MultithreadedSim", "auto"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"),
        ("n_bits", "16"), ("bin_pt", "6"), ("float_type", "Single"),
        ("exp_bits", "8"), ("fraction_bits", "24"), ("quantization", "Truncate"),
        ("overflow", "Wrap"), ("en", "off"), ("latency", "0"),
        ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0,0,0,0,0,0,0]"), ("has_advanced_control", "0"), ("block_type", "convert"),
        ("SourceBlock", "xbsIndex_r4/Convert") ]) := rfl

def settings917_8 : Settings :=
  [ ("MultithreadedSim", "auto"), ("precision", "Full"), ("arith_type", "Signed  (2's comp)"),
    ("n_bits", "16"), ("bin_pt", "14"), ("quantization", "Truncate"),
    ("overflow", "Wrap"), ("en", "off"), ("latency", "1"),
    ("use_behavioral_HDL", "off"), ("opt", "Speed"), ("use_embedded", "on"),
    ("optimum_pipeline", "off"), ("pipeline", "on"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0,0,0,0,0,0,0]"), ("use_rpm", "on"),
    ("placement_style", "Triangular"), ("has_advanced_control", "0"), ("block_type", "mult"),
    ("SourceBlock", "xbsIndex_r4/Mult") ]

theorem settings917_8_exact :
    settings917_8 = (
      [ ("MultithreadedSim", "auto"), ("precision", "Full"), ("arith_type", "Signed  (2's comp)"),
        ("n_bits", "16"), ("bin_pt", "14"), ("quantization", "Truncate"),
        ("overflow", "Wrap"), ("en", "off"), ("latency", "1"),
        ("use_behavioral_HDL", "off"), ("opt", "Speed"), ("use_embedded", "on"),
        ("optimum_pipeline", "off"), ("pipeline", "on"), ("dbl_ovrd", "off"),
        ("xl_use_area", "off"), ("xl_area", "[0,0,0,0,0,0,0]"), ("use_rpm", "on"),
        ("placement_style", "Triangular"), ("has_advanced_control", "0"), ("block_type", "mult"),
        ("SourceBlock", "xbsIndex_r4/Mult") ]) := rfl

def settings917_15 : Settings :=
  [ ("AncestorBlock", "casper_library_misc/ri_to_c") ]

theorem settings917_15_exact :
    settings917_15 = (
      [ ("AncestorBlock", "casper_library_misc/ri_to_c") ]) := rfl

def nodes917 : List Node :=
  [ ⟨1, "a", "Inport", 0, 1⟩, ⟨2, "b", "Inport", 0, 1⟩,
    ⟨5, "a_expand", "SubSystem", 1, 4⟩, ⟨3, "a_replicate", "SubSystem", 1, 1⟩,
    ⟨12, "addsub_im", "AddSub", 2, 1⟩, ⟨11, "addsub_re", "AddSub", 2, 1⟩,
    ⟨6, "b_expand", "SubSystem", 1, 4⟩, ⟨4, "b_replicate", "SubSystem", 1, 1⟩,
    ⟨14, "convert_im", "Convert", 1, 1⟩, ⟨13, "convert_re", "Convert", 1, 1⟩,
    ⟨8, "imim", "Mult", 2, 1⟩, ⟨9, "imre", "Mult", 2, 1⟩,
    ⟨10, "reim", "Mult", 2, 1⟩, ⟨7, "rere", "Mult", 2, 1⟩,
    ⟨15, "ri_to_c", "SubSystem", 2, 1⟩, ⟨16, "ab", "Outport", 1, 0⟩ ]

theorem nodes917_exact :
    nodes917 = (
      [ ⟨1, "a", "Inport", 0, 1⟩, ⟨2, "b", "Inport", 0, 1⟩,
        ⟨5, "a_expand", "SubSystem", 1, 4⟩, ⟨3, "a_replicate", "SubSystem", 1, 1⟩,
        ⟨12, "addsub_im", "AddSub", 2, 1⟩, ⟨11, "addsub_re", "AddSub", 2, 1⟩,
        ⟨6, "b_expand", "SubSystem", 1, 4⟩, ⟨4, "b_replicate", "SubSystem", 1, 1⟩,
        ⟨14, "convert_im", "Convert", 1, 1⟩, ⟨13, "convert_re", "Convert", 1, 1⟩,
        ⟨8, "imim", "Mult", 2, 1⟩, ⟨9, "imre", "Mult", 2, 1⟩,
        ⟨10, "reim", "Mult", 2, 1⟩, ⟨7, "rere", "Mult", 2, 1⟩,
        ⟨15, "ri_to_c", "SubSystem", 2, 1⟩, ⟨16, "ab", "Outport", 1, 0⟩ ]) := rfl

def wires917 : List Wire :=
  [ wire 1 1 3 1, wire 2 1 4 1, wire 3 1 5 1,
    wire 4 1 6 1, wire 5 1 7 1, wire 6 1 7 2,
    wire 5 2 8 1, wire 6 2 8 2, wire 5 4 9 1,
    wire 6 3 9 2, wire 5 3 10 1, wire 6 4 10 2,
    wire 7 1 11 1, wire 8 1 11 2, wire 9 1 12 1,
    wire 10 1 12 2, wire 11 1 13 1, wire 12 1 14 1,
    wire 13 1 15 1, wire 14 1 15 2, wire 15 1 16 1 ]

theorem wires917_exact :
    wires917 = (
      [ wire 1 1 3 1, wire 2 1 4 1, wire 3 1 5 1,
        wire 4 1 6 1, wire 5 1 7 1, wire 6 1 7 2,
        wire 5 2 8 1, wire 6 2 8 2, wire 5 4 9 1,
        wire 6 3 9 2, wire 5 3 10 1, wire 6 4 10 2,
        wire 7 1 11 1, wire 8 1 11 2, wire 9 1 12 1,
        wire 10 1 12 2, wire 11 1 13 1, wire 12 1 14 1,
        wire 13 1 15 1, wire 14 1 15 2, wire 15 1 16 1 ]) := rfl

def saved917 : List (Nat × Settings) :=
  [ (2, settings920), (5, settings917_5), (3, settings917_3),
    (12, settings917_12), (11, settings917_11), (6, settings917_5),
    (4, settings917_3), (14, settings917_14), (13, settings917_14),
    (8, settings917_8), (9, settings917_8), (10, settings917_8),
    (7, settings917_8), (15, settings917_15) ]

theorem saved917_exact :
    saved917 = (
      [ (2, settings920), (5, settings917_5), (3, settings917_3),
        (12, settings917_12), (11, settings917_11), (6, settings917_5),
        (4, settings917_3), (14, settings917_14), (13, settings917_14),
        (8, settings917_8), (9, settings917_8), (10, settings917_8),
        (7, settings917_8), (15, settings917_15) ]) := rfl

def drawing917 (c : Config) : Drawing :=
  ⟨"system_917", nodes917, wires917, saved917, cmultRequests c,
    [(5, drawing917_5 c), (3, drawing917_3 c), (6, drawing917_6 c), (4, drawing917_4 c), (15, drawing917_15 c)]⟩

theorem drawing917_exact (c : Config) :
    drawing917 c = (
      ⟨"system_917", nodes917, wires917, saved917, cmultRequests c,
        [(5, drawing917_5 c), (3, drawing917_3 c), (6, drawing917_6 c), (4, drawing917_4 c), (15, drawing917_15 c)]⟩) := rfl

def settings911 : Settings :=
  [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
    ("force_bin_pt", "on"), ("bin_pt", "n_bits_out - bit_growth - 3"), ("has_advanced_control", "0"),
    ("block_type", "reinterpret"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]

theorem settings911_exact :
    settings911 = (
      [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
        ("force_bin_pt", "on"), ("bin_pt", "n_bits_out - bit_growth - 3"), ("has_advanced_control", "0"),
        ("block_type", "reinterpret"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]) := rfl

def settings913 : Settings :=
  [ ("MultithreadedSim", "auto"), ("nbits", "n_bits_out"), ("boolean_output", "off"),
    ("mode", "Upper Bit Location + Width"), ("bit1", "0"), ("base1", "MSB of Input"),
    ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "slice"), ("block_version", "9.2.01"),
    ("SourceBlock", "xbsIndex_r4/Slice") ]

theorem settings913_exact :
    settings913 = (
      [ ("MultithreadedSim", "auto"), ("nbits", "n_bits_out"), ("boolean_output", "off"),
        ("mode", "Upper Bit Location + Width"), ("bit1", "0"), ("base1", "MSB of Input"),
        ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "slice"), ("block_version", "9.2.01"),
        ("SourceBlock", "xbsIndex_r4/Slice") ]) := rfl

def settings914 : Settings :=
  [ ("MultithreadedSim", "auto"), ("nbits", "n_bits_out"), ("boolean_output", "off"),
    ("mode", "Lower Bit Location + Width"), ("bit1", "0"), ("base1", "MSB of Input"),
    ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "slice"), ("block_version", "9.2.01"),
    ("SourceBlock", "xbsIndex_r4/Slice") ]

theorem settings914_exact :
    settings914 = (
      [ ("MultithreadedSim", "auto"), ("nbits", "n_bits_out"), ("boolean_output", "off"),
        ("mode", "Lower Bit Location + Width"), ("bit1", "0"), ("base1", "MSB of Input"),
        ("bit0", "0"), ("base0", "LSB of Input"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "slice"), ("block_version", "9.2.01"),
        ("SourceBlock", "xbsIndex_r4/Slice") ]) := rfl

def nodes909 : List Node :=
  [ ⟨910, "In1", "Inport", 0, 1⟩, ⟨911, "Reinterpret", "Reinterpret", 1, 1⟩,
    ⟨912, "Reinterpret1", "Reinterpret", 1, 1⟩, ⟨913, "Slice", "Slice", 1, 1⟩,
    ⟨914, "Slice1", "Slice", 1, 1⟩, ⟨915, "Out1", "Outport", 1, 0⟩,
    ⟨916, "Out2", "Outport", 1, 0⟩ ]

theorem nodes909_exact :
    nodes909 = (
      [ ⟨910, "In1", "Inport", 0, 1⟩, ⟨911, "Reinterpret", "Reinterpret", 1, 1⟩,
        ⟨912, "Reinterpret1", "Reinterpret", 1, 1⟩, ⟨913, "Slice", "Slice", 1, 1⟩,
        ⟨914, "Slice1", "Slice", 1, 1⟩, ⟨915, "Out1", "Outport", 1, 0⟩,
        ⟨916, "Out2", "Outport", 1, 0⟩ ]) := rfl

def wires909 : List Wire :=
  [ wire 910 1 914 1, wire 910 1 913 1, wire 912 1 916 1,
    wire 911 1 915 1, wire 914 1 912 1, wire 913 1 911 1 ]

theorem wires909_exact :
    wires909 = (
      [ wire 910 1 914 1, wire 910 1 913 1, wire 912 1 916 1,
        wire 911 1 915 1, wire 914 1 912 1, wire 913 1 911 1 ]) := rfl

def saved909 : List (Nat × Settings) :=
  [ (911, settings911), (912, settings911), (913, settings913),
    (914, settings914), (916, settings920) ]

theorem saved909_exact :
    saved909 = (
      [ (911, settings911), (912, settings911), (913, settings913),
        (914, settings914), (916, settings920) ]) := rfl

def drawing909 (_c : Config) : Drawing :=
  ⟨"system_909", nodes909, wires909, saved909, [],
    []⟩

theorem drawing909_exact (_c : Config) :
    drawing909 _c = (
      ⟨"system_909", nodes909, wires909, saved909, [],
        []⟩) := rfl

def settings903 : Settings :=
  [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
    ("force_bin_pt", "on"), ("bin_pt", "bin_pt_out"), ("has_advanced_control", "0"),
    ("block_type", "reinterpret"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]

theorem settings903_exact :
    settings903 = (
      [ ("MultithreadedSim", "auto"), ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
        ("force_bin_pt", "on"), ("bin_pt", "bin_pt_out"), ("has_advanced_control", "0"),
        ("block_type", "reinterpret"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Reinterpret") ]) := rfl

def nodes901 : List Node :=
  [ ⟨902, "In1", "Inport", 0, 1⟩, ⟨903, "Reinterpret", "Reinterpret", 1, 1⟩,
    ⟨904, "Reinterpret1", "Reinterpret", 1, 1⟩, ⟨905, "Slice", "Slice", 1, 1⟩,
    ⟨906, "Slice1", "Slice", 1, 1⟩, ⟨907, "Out1", "Outport", 1, 0⟩,
    ⟨908, "Out2", "Outport", 1, 0⟩ ]

theorem nodes901_exact :
    nodes901 = (
      [ ⟨902, "In1", "Inport", 0, 1⟩, ⟨903, "Reinterpret", "Reinterpret", 1, 1⟩,
        ⟨904, "Reinterpret1", "Reinterpret", 1, 1⟩, ⟨905, "Slice", "Slice", 1, 1⟩,
        ⟨906, "Slice1", "Slice", 1, 1⟩, ⟨907, "Out1", "Outport", 1, 0⟩,
        ⟨908, "Out2", "Outport", 1, 0⟩ ]) := rfl

def wires901 : List Wire :=
  [ wire 905 1 903 1, wire 906 1 904 1, wire 903 1 907 1,
    wire 904 1 908 1, wire 902 1 905 1, wire 902 1 906 1 ]

theorem wires901_exact :
    wires901 = (
      [ wire 905 1 903 1, wire 906 1 904 1, wire 903 1 907 1,
        wire 904 1 908 1, wire 902 1 905 1, wire 902 1 906 1 ]) := rfl

def saved901 : List (Nat × Settings) :=
  [ (903, settings903), (904, settings903), (905, settings913),
    (906, settings914), (908, settings920) ]

theorem saved901_exact :
    saved901 = (
      [ (903, settings903), (904, settings903), (905, settings913),
        (906, settings914), (908, settings920) ]) := rfl

def drawing901 (_c : Config) : Drawing :=
  ⟨"system_901", nodes901, wires901, saved901, [],
    []⟩

theorem drawing901_exact (_c : Config) :
    drawing901 _c = (
      ⟨"system_901", nodes901, wires901, saved901, [],
        []⟩) := rfl

def settings891 : Settings :=
  [ ("MultithreadedSim", "auto"), ("operation", "Add"), ("n_bits", "n_bits_out"),
    ("overflow", "Wrap"), ("scale", "1"), ("rst", "on"),
    ("hasbypass", "on"), ("en", "off"), ("latency", "1"),
    ("msb_inp", "100"), ("msb", "100"), ("lsb", "-100"),
    ("use_behavioral_HDL", "on"), ("implementation", "Fabric"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "accum"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Accumulator") ]

theorem settings891_exact :
    settings891 = (
      [ ("MultithreadedSim", "auto"), ("operation", "Add"), ("n_bits", "n_bits_out"),
        ("overflow", "Wrap"), ("scale", "1"), ("rst", "on"),
        ("hasbypass", "on"), ("en", "off"), ("latency", "1"),
        ("msb_inp", "100"), ("msb", "100"), ("lsb", "-100"),
        ("use_behavioral_HDL", "on"), ("implementation", "Fabric"), ("dbl_ovrd", "off"),
        ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
        ("block_type", "accum"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Accumulator") ]) := rfl

def settings892 : Settings :=
  [ ("MultithreadedSim", "auto"), ("const", "1"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Boolean"), ("n_bits", "1"), ("bin_pt", "0"),
    ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"),
    ("explicit_period", "on"), ("period", "1"), ("equ", "P=C"),
    ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"),
    ("inp1", "P"), ("carry", "CIN"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "constant"), ("block_version", "9.2.01"),
    ("SourceBlock", "xbsIndex_r4/Constant") ]

theorem settings892_exact :
    settings892 = (
      [ ("MultithreadedSim", "auto"), ("const", "1"), ("gui_display_data_type", "Fixed-point"),
        ("arith_type", "Boolean"), ("n_bits", "1"), ("bin_pt", "0"),
        ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"),
        ("explicit_period", "on"), ("period", "1"), ("equ", "P=C"),
        ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"),
        ("inp1", "P"), ("carry", "CIN"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "constant"), ("block_version", "9.2.01"),
        ("SourceBlock", "xbsIndex_r4/Constant") ]) := rfl

def settings893 : Settings :=
  [ ("MultithreadedSim", "auto"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"),
    ("n_bits", "n_bits_out"), ("bin_pt", "bin_pt_out"), ("float_type", "Single"),
    ("exp_bits", "8"), ("fraction_bits", "24"), ("quantization", "Truncate"),
    ("overflow", "Wrap"), ("en", "off"), ("latency", "0"),
    ("pipeline", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "convert"),
    ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Convert") ]

theorem settings893_exact :
    settings893 = (
      [ ("MultithreadedSim", "auto"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"),
        ("n_bits", "n_bits_out"), ("bin_pt", "bin_pt_out"), ("float_type", "Single"),
        ("exp_bits", "8"), ("fraction_bits", "24"), ("quantization", "Truncate"),
        ("overflow", "Wrap"), ("en", "off"), ("latency", "0"),
        ("pipeline", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "convert"),
        ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Convert") ]) := rfl

def settings894 : Settings :=
  [ ("MultithreadedSim", "auto"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Boolean"),
    ("n_bits", "8"), ("bin_pt", "6"), ("float_type", "Single"),
    ("exp_bits", "8"), ("fraction_bits", "24"), ("quantization", "Truncate"),
    ("overflow", "Wrap"), ("en", "off"), ("latency", "0"),
    ("pipeline", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "convert"),
    ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Convert") ]

theorem settings894_exact :
    settings894 = (
      [ ("MultithreadedSim", "auto"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Boolean"),
        ("n_bits", "8"), ("bin_pt", "6"), ("float_type", "Single"),
        ("exp_bits", "8"), ("fraction_bits", "24"), ("quantization", "Truncate"),
        ("overflow", "Wrap"), ("en", "off"), ("latency", "0"),
        ("pipeline", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "convert"),
        ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Convert") ]) := rfl

def settings895 : Settings :=
  [ ("MultithreadedSim", "auto"), ("rst", "off"), ("en", "off"),
    ("latency", "0"), ("reg_retiming", "off"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "delay"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Delay") ]

theorem settings895_exact :
    settings895 = (
      [ ("MultithreadedSim", "auto"), ("rst", "off"), ("en", "off"),
        ("latency", "0"), ("reg_retiming", "off"), ("dbl_ovrd", "off"),
        ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
        ("block_type", "delay"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Delay") ]) := rfl

def settings897 : Settings :=
  [ ("MultithreadedSim", "auto"), ("inputs", "2"), ("en", "off"),
    ("latency", "2"), ("precision", "Full"), ("arith_type", "Signed  (2's comp)"),
    ("n_bits", "0"), ("bin_pt", "0"), ("quantization", "Round  (unbiased: +/- Inf)"),
    ("overflow", "Wrap"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "mux"),
    ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Mux") ]

theorem settings897_exact :
    settings897 = (
      [ ("MultithreadedSim", "auto"), ("inputs", "2"), ("en", "off"),
        ("latency", "2"), ("precision", "Full"), ("arith_type", "Signed  (2's comp)"),
        ("n_bits", "0"), ("bin_pt", "0"), ("quantization", "Round  (unbiased: +/- Inf)"),
        ("overflow", "Wrap"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "mux"),
        ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Mux") ]) := rfl

def settings898 : Settings :=
  [ ("MultithreadedSim", "auto"), ("inputs", "2"), ("en", "off"),
    ("latency", "2"), ("precision", "Full"), ("arith_type", "Signed  (2's comp)"),
    ("n_bits", "0"), ("bin_pt", "0"), ("quantization", "Truncate"),
    ("overflow", "Wrap"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "mux"),
    ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Mux") ]

theorem settings898_exact :
    settings898 = (
      [ ("MultithreadedSim", "auto"), ("inputs", "2"), ("en", "off"),
        ("latency", "2"), ("precision", "Full"), ("arith_type", "Signed  (2's comp)"),
        ("n_bits", "0"), ("bin_pt", "0"), ("quantization", "Truncate"),
        ("overflow", "Wrap"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "mux"),
        ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Mux") ]) := rfl

def nodes886 : List Node :=
  [ ⟨887, "rst", "Inport", 0, 1⟩, ⟨888, "din", "Inport", 0, 1⟩,
    ⟨889, "acc_in", "Inport", 0, 1⟩, ⟨890, "valid_in", "Inport", 0, 1⟩,
    ⟨891, "Accumulator", "Accumulator", 2, 1⟩, ⟨892, "Constant", "Constant", 0, 1⟩,
    ⟨893, "Convert1", "Convert", 1, 1⟩, ⟨894, "Convert2", "Convert", 1, 1⟩,
    ⟨895, "Delay", "Delay", 1, 1⟩, ⟨896, "Delay1", "Delay", 1, 1⟩,
    ⟨897, "Mux2", "Mux", 3, 1⟩, ⟨898, "Mux3", "Mux", 3, 1⟩,
    ⟨899, "acc_out", "Outport", 1, 0⟩, ⟨900, "valid_out", "Outport", 1, 0⟩ ]

theorem nodes886_exact :
    nodes886 = (
      [ ⟨887, "rst", "Inport", 0, 1⟩, ⟨888, "din", "Inport", 0, 1⟩,
        ⟨889, "acc_in", "Inport", 0, 1⟩, ⟨890, "valid_in", "Inport", 0, 1⟩,
        ⟨891, "Accumulator", "Accumulator", 2, 1⟩, ⟨892, "Constant", "Constant", 0, 1⟩,
        ⟨893, "Convert1", "Convert", 1, 1⟩, ⟨894, "Convert2", "Convert", 1, 1⟩,
        ⟨895, "Delay", "Delay", 1, 1⟩, ⟨896, "Delay1", "Delay", 1, 1⟩,
        ⟨897, "Mux2", "Mux", 3, 1⟩, ⟨898, "Mux3", "Mux", 3, 1⟩,
        ⟨899, "acc_out", "Outport", 1, 0⟩, ⟨900, "valid_out", "Outport", 1, 0⟩ ]) := rfl

def saved886 : List (Nat × Settings) :=
  [ (888, settings920), (889, settings917_6_65), (890, settings917_6_15),
    (891, settings891), (892, settings892), (893, settings893),
    (894, settings894), (895, settings895), (896, settings895),
    (897, settings897), (898, settings898), (900, settings920) ]

theorem saved886_exact :
    saved886 = (
      [ (888, settings920), (889, settings917_6_65), (890, settings917_6_15),
        (891, settings891), (892, settings892), (893, settings893),
        (894, settings894), (895, settings895), (896, settings895),
        (897, settings897), (898, settings898), (900, settings920) ]) := rfl

def drawing886 (_c : Config) : Drawing :=
  ⟨"system_886", nodes886, imagAccWires, saved886, [],
    []⟩

theorem drawing886_exact (_c : Config) :
    drawing886 _c = (
      ⟨"system_886", nodes886, imagAccWires, saved886, [],
        []⟩) := rfl

def nodes871 : List Node :=
  [ ⟨872, "rst", "Inport", 0, 1⟩, ⟨873, "din", "Inport", 0, 1⟩,
    ⟨874, "acc_in", "Inport", 0, 1⟩, ⟨875, "valid_in", "Inport", 0, 1⟩,
    ⟨876, "Accumulator", "Accumulator", 2, 1⟩, ⟨877, "Constant", "Constant", 0, 1⟩,
    ⟨878, "Convert1", "Convert", 1, 1⟩, ⟨879, "Convert2", "Convert", 1, 1⟩,
    ⟨880, "Delay", "Delay", 1, 1⟩, ⟨881, "Delay1", "Delay", 1, 1⟩,
    ⟨882, "Mux2", "Mux", 3, 1⟩, ⟨883, "Mux3", "Mux", 3, 1⟩,
    ⟨884, "acc_out", "Outport", 1, 0⟩, ⟨885, "valid_out", "Outport", 1, 0⟩ ]

theorem nodes871_exact :
    nodes871 = (
      [ ⟨872, "rst", "Inport", 0, 1⟩, ⟨873, "din", "Inport", 0, 1⟩,
        ⟨874, "acc_in", "Inport", 0, 1⟩, ⟨875, "valid_in", "Inport", 0, 1⟩,
        ⟨876, "Accumulator", "Accumulator", 2, 1⟩, ⟨877, "Constant", "Constant", 0, 1⟩,
        ⟨878, "Convert1", "Convert", 1, 1⟩, ⟨879, "Convert2", "Convert", 1, 1⟩,
        ⟨880, "Delay", "Delay", 1, 1⟩, ⟨881, "Delay1", "Delay", 1, 1⟩,
        ⟨882, "Mux2", "Mux", 3, 1⟩, ⟨883, "Mux3", "Mux", 3, 1⟩,
        ⟨884, "acc_out", "Outport", 1, 0⟩, ⟨885, "valid_out", "Outport", 1, 0⟩ ]) := rfl

def saved871 : List (Nat × Settings) :=
  [ (873, settings920), (874, settings917_6_65), (875, settings917_6_15),
    (876, settings891), (877, settings892), (878, settings893),
    (879, settings894), (880, settings895), (881, settings895),
    (882, settings897), (883, settings898), (885, settings920) ]

theorem saved871_exact :
    saved871 = (
      [ (873, settings920), (874, settings917_6_65), (875, settings917_6_15),
        (876, settings891), (877, settings892), (878, settings893),
        (879, settings894), (880, settings895), (881, settings895),
        (882, settings897), (883, settings898), (885, settings920) ]) := rfl

def drawing871 (_c : Config) : Drawing :=
  ⟨"system_871", nodes871, realAccWires, saved871, [],
    []⟩

theorem drawing871_exact (_c : Config) :
    drawing871 _c = (
      ⟨"system_871", nodes871, realAccWires, saved871, [],
        []⟩) := rfl

def settings864 : Settings :=
  [ ("Port", "5") ]

theorem settings864_exact :
    settings864 = (
      [ ("Port", "5") ]) := rfl

def settings865 : Settings :=
  [ ("MultithreadedSim", "auto"), ("const", "0"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "bit_growth"), ("bin_pt", "0"),
    ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"),
    ("explicit_period", "on"), ("period", "1"), ("equ", "P=C"),
    ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"),
    ("inp1", "P"), ("carry", "CIN"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "constant"), ("block_version", "9.2.01"),
    ("SourceBlock", "xbsIndex_r4/Constant") ]

theorem settings865_exact :
    settings865 = (
      [ ("MultithreadedSim", "auto"), ("const", "0"), ("gui_display_data_type", "Fixed-point"),
        ("arith_type", "Unsigned"), ("n_bits", "bit_growth"), ("bin_pt", "0"),
        ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"),
        ("explicit_period", "on"), ("period", "1"), ("equ", "P=C"),
        ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"),
        ("inp1", "P"), ("carry", "CIN"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "constant"), ("block_version", "9.2.01"),
        ("SourceBlock", "xbsIndex_r4/Constant") ]) := rfl

def settings866 : Settings :=
  [ ("MultithreadedSim", "auto"), ("const", "0"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "1"), ("bin_pt", "0"),
    ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"),
    ("explicit_period", "off"), ("period", "1"), ("equ", "P=C"),
    ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"),
    ("inp1", "P"), ("carry", "CIN"), ("dbl_ovrd", "off"),
    ("has_advanced_control", "0"), ("block_type", "constant"), ("block_version", "9.2.01"),
    ("SourceBlock", "xbsIndex_r4/Constant") ]

theorem settings866_exact :
    settings866 = (
      [ ("MultithreadedSim", "auto"), ("const", "0"), ("gui_display_data_type", "Fixed-point"),
        ("arith_type", "Unsigned"), ("n_bits", "1"), ("bin_pt", "0"),
        ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"),
        ("explicit_period", "off"), ("period", "1"), ("equ", "P=C"),
        ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"),
        ("inp1", "P"), ("carry", "CIN"), ("dbl_ovrd", "off"),
        ("has_advanced_control", "0"), ("block_type", "constant"), ("block_version", "9.2.01"),
        ("SourceBlock", "xbsIndex_r4/Constant") ]) := rfl

def settings867 : Settings :=
  [ ("MultithreadedSim", "auto"), ("cnt_type", "Count Limited"), ("cnt_to", "acc_len - 1"),
    ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"),
    ("arith_type", "Unsigned"), ("n_bits", "bit_growth"), ("bin_pt", "0"),
    ("load_pin", "off"), ("rst", "on"), ("en", "off"),
    ("explicit_period", "off"), ("period", "1"), ("use_behavioral_HDL", "off"),
    ("implementation", "Fabric"), ("use_rpm", "on"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "counter"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Counter") ]

theorem settings867_exact :
    settings867 = (
      [ ("MultithreadedSim", "auto"), ("cnt_type", "Count Limited"), ("cnt_to", "acc_len - 1"),
        ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"),
        ("arith_type", "Unsigned"), ("n_bits", "bit_growth"), ("bin_pt", "0"),
        ("load_pin", "off"), ("rst", "on"), ("en", "off"),
        ("explicit_period", "off"), ("period", "1"), ("use_behavioral_HDL", "off"),
        ("implementation", "Fabric"), ("use_rpm", "on"), ("dbl_ovrd", "off"),
        ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
        ("block_type", "counter"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Counter") ]) := rfl

def settings868 : Settings :=
  [ ("MultithreadedSim", "auto"), ("rst", "off"), ("en", "off"),
    ("latency", "add_latency + mult_latency - 1"), ("reg_retiming", "on"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "delay"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Delay") ]

theorem settings868_exact :
    settings868 = (
      [ ("MultithreadedSim", "auto"), ("rst", "off"), ("en", "off"),
        ("latency", "add_latency + mult_latency - 1"), ("reg_retiming", "on"), ("dbl_ovrd", "off"),
        ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
        ("block_type", "delay"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Delay") ]) := rfl

def settings869 : Settings :=
  [ ("MultithreadedSim", "auto"), ("mode", "a=b"), ("op_type", "Bool"),
    ("en", "off"), ("latency", "1"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "relational"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Relational") ]

theorem settings869_exact :
    settings869 = (
      [ ("MultithreadedSim", "auto"), ("mode", "a=b"), ("op_type", "Bool"),
        ("en", "off"), ("latency", "1"), ("dbl_ovrd", "off"),
        ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
        ("block_type", "relational"), ("block_version", "9.2.01"), ("SourceBlock", "xbsIndex_r4/Relational") ]) := rfl

def settings917 : Settings :=
  [ ("n_bits_a", "4"), ("bin_pt_a", "3"), ("n_bits_b", "4"),
    ("bin_pt_b", "3"), ("n_bits_ab", "16"), ("bin_pt_ab", "6"),
    ("quantization", "Truncate"), ("overflow", "Wrap"), ("in_latency", "0"),
    ("mult_latency", "1"), ("add_latency", "1"), ("conv_latency", "0"),
    ("conjugated", "on"), ("async", "off"), ("pipelined_enable", "on"),
    ("multiplier_implementation", "embedded multiplier core"), ("AncestorBlock", "casper_library_multipliers/cmult") ]

theorem settings917_exact :
    settings917 = (
      [ ("n_bits_a", "4"), ("bin_pt_a", "3"), ("n_bits_b", "4"),
        ("bin_pt_b", "3"), ("n_bits_ab", "16"), ("bin_pt_ab", "6"),
        ("quantization", "Truncate"), ("overflow", "Wrap"), ("in_latency", "0"),
        ("mult_latency", "1"), ("add_latency", "1"), ("conv_latency", "0"),
        ("conjugated", "on"), ("async", "off"), ("pipelined_enable", "on"),
        ("multiplier_implementation", "embedded multiplier core"), ("AncestorBlock", "casper_library_multipliers/cmult") ]) := rfl

def saved810 : List (Nat × Settings) :=
  [ (861, settings920), (862, settings917_6_65), (863, settings917_6_15),
    (864, settings864), (865, settings865), (866, settings866),
    (867, settings867), (868, settings868), (869, settings869),
    (917, settings917), (926, settings920) ]

theorem saved810_exact :
    saved810 = (
      [ (861, settings920), (862, settings917_6_65), (863, settings917_6_15),
        (864, settings864), (865, settings865), (866, settings866),
        (867, settings867), (868, settings868), (869, settings869),
        (917, settings917), (926, settings920) ]) := rfl

def drawing810 (c : Config) : Drawing :=
  ⟨"system_810", parentNodes, parentWires, saved810, [],
    [(871, drawing871 c), (886, drawing886 c), (901, drawing901 c), (909, drawing909 c), (917, drawing917 c), (918, drawing918 c)]⟩

theorem drawing810_exact (c : Config) :
    drawing810 c = (
      ⟨"system_810", parentNodes, parentWires, saved810, [],
        [(871, drawing871 c), (886, drawing886 c), (901, drawing901 c), (909, drawing909 c), (917, drawing917 c), (918, drawing918 c)]⟩) := rfl

mutual
def inventory (d : Drawing) : Nat × Nat × Nat :=
  match d with
  | ⟨_, ns, ws, _, _, cs⟩ =>
    let rest := childInventory cs
    (1 + rest.1, ns.length + rest.2.1, ws.length + rest.2.2)

def childInventory : List (Nat × Drawing) → Nat × Nat × Nat
  | [] => (0,0,0)
  | (_, d) :: rest =>
    let a := inventory d
    let b := childInventory rest
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
end

theorem recursive_inventory (c : Config) :
    inventory (drawing810 c) = (14, 133, 132) := by rfl

theorem conjugated_routes (c : Config) (a b : Int × Int) :
    incoming (drawing917 c).wires (endpoint 12 1) = [endpoint 9 1] ∧
    incoming (drawing917 c).wires (endpoint 12 2) = [endpoint 10 1] ∧
    settingValue "mode" (addRequest c "Subtraction") = some "Subtraction" ∧
    multiplyNetwork a b = complexMul a (conjugate b) := by
  exact ⟨rfl, rfl, rfl, multiply_refines_visibility a b⟩

end Casper.Cmac.Source
