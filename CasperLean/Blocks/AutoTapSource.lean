import CasperLean.Blocks.DualPolCmacSource

/-!
# Fixed-source auto-tap structure and generated graph

Catalog entry: casper_library_correlator/auto_tap.
The checker binds the saved tables and fixed generator to exact source bytes. These
theorems prove represented wiring and arithmetic parameter facts; they do not
execute MATLAB callbacks, System Generator primitives, HDL, or silicon.
-/

namespace Casper.AutoTap.Source

structure Endpoint where
  sid : String
  port : Nat
  deriving DecidableEq, BEq, Repr

structure Wire where
  src : Endpoint
  dst : Endpoint
  deriving DecidableEq, BEq, Repr

structure Node where
  sid : String
  name : String
  kind : String
  inputs : Nat
  outputs : Nat
  deriving DecidableEq, BEq, Repr

def endpoint (sid : String) (port : Nat) : Endpoint := ⟨sid, port⟩

def wire (source : String) (sourcePort : Nat) (target : String) (targetPort : Nat) : Wire :=
  ⟨endpoint source sourcePort, endpoint target targetPort⟩

def parentNodes : List Node :=
  [⟨"1:1", "a_del", "Inport", 0, 1⟩,
   ⟨"1:2", "a_ndel", "Inport", 0, 1⟩,
   ⟨"1:3", "a_loop", "Inport", 0, 1⟩,
   ⟨"1:4", "acc_in", "Inport", 0, 1⟩,
   ⟨"1:5", "valid_in", "Inport", 0, 1⟩,
   ⟨"1:6", "sync_in", "Inport", 0, 1⟩,
   ⟨"1:7", "delay", "SubSystem", 1, 1⟩,
   ⟨"1:21", "dual_pol_cmac", "dual_pol_cmac", 5, 2⟩,
   ⟨"1:9", "sync_delay", "sync_delay", 1, 1⟩,
   ⟨"1:10", "a_del_out", "Outport", 1, 0⟩,
   ⟨"1:11", "a_ndel_out", "Outport", 1, 0⟩,
   ⟨"1:12", "a_end_out", "Outport", 1, 0⟩,
   ⟨"1:13", "acc_out", "Outport", 1, 0⟩,
   ⟨"1:14", "valid_out", "Outport", 1, 0⟩,
   ⟨"1:15", "rst_out", "Outport", 1, 0⟩,
   ⟨"1:16", "sync_out", "Outport", 1, 0⟩]

def parentWires : List Wire :=
  [wire "1:6" 1 "1:9" 1,
   wire "1:6" 1 "1:21" 4,
   wire "1:6" 1 "1:15" 1,
   wire "1:1" 1 "1:21" 1,
   wire "1:1" 1 "1:10" 1,
   wire "1:21" 1 "1:13" 1,
   wire "1:4" 1 "1:21" 3,
   wire "1:21" 2 "1:14" 1,
   wire "1:5" 1 "1:21" 5,
   wire "1:2" 1 "1:21" 2,
   wire "1:2" 1 "1:11" 1,
   wire "1:3" 1 "1:7" 1,
   wire "1:7" 1 "1:12" 1,
   wire "1:9" 1 "1:16" 1]

def publicInputs : List (String × String × Nat) :=
  [("1:1", "a_del", 1),
   ("1:2", "a_ndel", 2),
   ("1:3", "a_loop", 3),
   ("1:4", "acc_in", 4),
   ("1:5", "valid_in", 5),
   ("1:6", "sync_in", 6)]

def publicOutputs : List (String × String × Nat) :=
  [("1:10", "a_del_out", 1),
   ("1:11", "a_ndel_out", 2),
   ("1:12", "a_end_out", 3),
   ("1:13", "acc_out", 4),
   ("1:14", "valid_out", 5),
   ("1:15", "rst_out", 6),
   ("1:16", "sync_out", 7)]

def maskDefaults : List (String × String) :=
  [("n_ants", "4"),
   ("n_simultan", "2"),
   ("n_bits", "4"),
   ("acc_len", "64"),
   ("add_latency", "1"),
   ("mult_latency", "2"),
   ("bram_latency", "2"),
   ("mult_type", "0"),
   ("use_bram_delay", "1")]

def fallbackDefaults : List (String × String) :=
  [("n_ants", "4"),
   ("n_bits", "4"),
   ("acc_len", "32"),
   ("add_latency", "1"),
   ("mult_latency", "2"),
   ("bram_latency", "2"),
   ("mult_type", "1"),
   ("use_bram_delay", "1")]

def derivedExpressions : List (String × String) :=
  [("fix_pnt_pos", "(n_bits-1)*2"),
   ("bit_growth", "ceil(log2(acc_len))"),
   ("ant_bits", "ceil(log2(n_ants))"),
   ("n_bits_out", "(2*n_bits + 1 + bit_growth)"),
   ("delay_len", "(acc_len - 1)*ceil(n_ants/2) + ceil(n_ants/2)-floor(n_ants/2)"),
   ("sync_delay.DelayLen", "add_latency + mult_latency + acc_len + floor(n_ants/2 + 1) + 1")]

def childSettings : List (String × String) :=
  [("mult_latency", "mult_latency"),
   ("add_latency", "add_latency"),
   ("acc_len", "acc_len"),
   ("n_bits_in", "n_bits"),
   ("bin_pt_in", "n_bits-1"),
   ("LinkStatus", "inactive")]

def multiplierOptions : List String :=
  ["behavioral HDL",
   "standard core",
   "embedded multiplier core"]

def behaviorParameters : List String :=
  ["n_ants",
   "n_bits",
   "acc_len",
   "add_latency",
   "mult_latency",
   "bram_latency",
   "mult_type",
   "use_bram_delay"]

def childReference : String := "$bdroot/dual_pol_cmac"
def canonicalChildName : String := "dual_pol_cmac"
def canonicalChildSid : Nat := 814

def incoming (edges : List Wire) (target : Endpoint) : List Endpoint :=
  (edges.filter fun e => e.dst == target).map (·.src)

def outgoing (edges : List Wire) (source : Endpoint) : List Endpoint :=
  (edges.filter fun e => e.src == source).map (·.dst)

def endpointExists (nodes : List Node) (e : Endpoint) (isInput : Bool) : Bool :=
  nodes.any fun n => n.sid == e.sid && 0 < e.port &&
    e.port ≤ (if isInput then n.inputs else n.outputs)

def allInputsDriven (nodes : List Node) (edges : List Wire) : Bool :=
  nodes.all fun n => (List.range n.inputs).all fun p =>
    (incoming edges (endpoint n.sid (p + 1))).length == 1

theorem parent_inventory :
    parentNodes.length = 16 ∧ parentWires.length = 14 ∧
    publicInputs.length = 6 ∧ publicOutputs.length = 7 := by decide

theorem parent_unique_nodes : (parentNodes.map (·.sid)).Nodup := by decide
theorem parent_unique_drivers : (parentWires.map (·.dst)).Nodup := by decide

theorem parent_ports_well_formed :
    parentWires.all (fun w => endpointExists parentNodes w.src false &&
      endpointExists parentNodes w.dst true) = true := by decide

theorem parent_all_inputs_driven : allInputsDriven parentNodes parentWires = true := by decide

theorem public_port_numbers :
    publicInputs.map (fun p => p.2.2) = [1, 2, 3, 4, 5, 6] ∧
    publicOutputs.map (fun p => p.2.2) = [1, 2, 3, 4, 5, 6, 7] := by decide

theorem direct_data_routes :
    incoming parentWires (endpoint "1:10" 1) = [endpoint "1:1" 1] ∧
    incoming parentWires (endpoint "1:11" 1) = [endpoint "1:2" 1] := by decide

theorem child_input_routes :
    incoming parentWires (endpoint "1:21" 1) = [endpoint "1:1" 1] ∧
    incoming parentWires (endpoint "1:21" 2) = [endpoint "1:2" 1] ∧
    incoming parentWires (endpoint "1:21" 3) = [endpoint "1:4" 1] ∧
    incoming parentWires (endpoint "1:21" 4) = [endpoint "1:6" 1] ∧
    incoming parentWires (endpoint "1:21" 5) = [endpoint "1:5" 1] := by decide

theorem child_output_routes :
    incoming parentWires (endpoint "1:13" 1) = [endpoint "1:21" 1] ∧
    incoming parentWires (endpoint "1:14" 1) = [endpoint "1:21" 2] := by decide

theorem sync_and_reset_routes :
    incoming parentWires (endpoint "1:15" 1) = [endpoint "1:6" 1] ∧
    incoming parentWires (endpoint "1:9" 1) = [endpoint "1:6" 1] ∧
    incoming parentWires (endpoint "1:16" 1) = [endpoint "1:9" 1] ∧
    outgoing parentWires (endpoint "1:6" 1) =
      [endpoint "1:9" 1, endpoint "1:21" 4, endpoint "1:15" 1] := by decide

theorem inactive_n_simultan : "n_simultan" ∉ behaviorParameters := by decide

theorem default_differences :
    ("acc_len", "64") ∈ maskDefaults ∧ ("acc_len", "32") ∈ fallbackDefaults ∧
    ("mult_type", "0") ∈ maskDefaults ∧ ("mult_type", "1") ∈ fallbackDefaults ∧
    ("n_simultan", "2") ∈ maskDefaults := by decide

/-- Exact resolved integer interpretation of MATLAB ceil(n/2) and floor(n/2). -/
def halfUp (n : Int) : Int := (n + 1) / 2
def halfDown (n : Int) : Int := n / 2
def loopDelay (nAnts accLen : Int) : Int :=
  (accLen - 1) * halfUp nAnts + halfUp nAnts - halfDown nAnts
def syncDelay (nAnts accLen addLatency multLatency : Int) : Int :=
  addLatency + multLatency + accLen + halfDown nAnts + 2
def multiplierName (multType : Int) : String :=
  if multType = 2 then "standard core"
  else if multType = 1 then "embedded multiplier core" else "behavioral HDL"
def usesBram (useBramDelay : Int) : Bool := decide (useBramDelay ≠ 0)

theorem half_even (k : Int) : halfUp (2 * k) = k ∧ halfDown (2 * k) = k := by
  simp only [halfUp, halfDown]
  omega

theorem half_odd (k : Int) : halfUp (2 * k + 1) = k + 1 ∧ halfDown (2 * k + 1) = k := by
  simp only [halfUp, halfDown]
  omega

theorem loop_delay_even (k a : Int) : loopDelay (2 * k) a = (a - 1) * k := by
  simp only [loopDelay, (half_even k).1, (half_even k).2]
  omega

theorem loop_delay_odd (k a : Int) : loopDelay (2 * k + 1) a = (a - 1) * (k + 1) + 1 := by
  simp only [loopDelay, (half_odd k).1, (half_odd k).2]
  omega

theorem defaults_derived :
    loopDelay 4 64 = 126 ∧ syncDelay 4 64 1 2 = 71 ∧
    loopDelay 4 32 = 62 ∧ syncDelay 4 32 1 2 = 39 := by decide

theorem singleton_and_odd_delays :
    loopDelay 4 1 = 0 ∧ loopDelay 5 1 = 1 ∧ loopDelay 1 4 = 4 := by decide

theorem multiplier_partition (t : Int) :
    multiplierName t = "standard core" ∨ multiplierName t = "embedded multiplier core" ∨
    multiplierName t = "behavioral HDL" := by
  by_cases h2 : t = 2
  · simp [multiplierName, h2]
  · by_cases h1 : t = 1 <;> simp [multiplierName, h2, h1]

theorem multiplier_other (t : Int) (h2 : t ≠ 2) (h1 : t ≠ 1) :
    multiplierName t = "behavioral HDL" := by simp [multiplierName, h2, h1]

theorem bram_any_nonzero (u : Int) : usesBram u = true ↔ u ≠ 0 := by simp [usesBram]

def syncNodes : List Node :=
  [⟨"237:1", "In", "Inport", 0, 1⟩,
   ⟨"237:2", "Constant", "Constant", 0, 1⟩,
   ⟨"237:3", "Constant1", "Constant", 0, 1⟩,
   ⟨"237:4", "Constant2", "Constant", 0, 1⟩,
   ⟨"237:5", "Constant3", "Constant", 0, 1⟩,
   ⟨"237:6", "Counter", "Counter", 3, 1⟩,
   ⟨"237:7", "Logical", "Logical", 2, 1⟩,
   ⟨"237:8", "Mux", "Mux", 3, 1⟩,
   ⟨"237:9", "Relational", "Relational", 2, 1⟩,
   ⟨"237:10", "Relational1", "Relational", 2, 1⟩,
   ⟨"237:11", "warn period Logical0", "Warning", 0, 0⟩,
   ⟨"237:12", "warn period Relational10", "Warning", 0, 0⟩,
   ⟨"237:13", "Out", "Outport", 1, 0⟩]

def syncWires : List Wire :=
  [wire "237:6" 1 "237:10" 1,
   wire "237:6" 1 "237:9" 2,
   wire "237:3" 1 "237:10" 2,
   wire "237:2" 1 "237:9" 1,
   wire "237:4" 1 "237:6" 2,
   wire "237:1" 1 "237:6" 1,
   wire "237:1" 1 "237:7" 1,
   wire "237:1" 1 "237:8" 2,
   wire "237:7" 1 "237:6" 3,
   wire "237:10" 1 "237:7" 2,
   wire "237:9" 1 "237:8" 3,
   wire "237:5" 1 "237:8" 1,
   wire "237:8" 1 "237:13" 1]

def syncPrimitiveSettings : List (String × String × String) :=
  [("Constant", "const", "1"),
   ("Constant", "arith_type", "Unsigned"),
   ("Constant", "n_bits", "BitWidth"),
   ("Constant", "bin_pt", "0"),
   ("Constant1", "const", "0"),
   ("Constant2", "const", "DelayLen"),
   ("Constant3", "const", "UseCounter"),
   ("Counter", "cnt_type", "Free Running"),
   ("Counter", "cnt_to", "Inf"),
   ("Counter", "operation", "Down"),
   ("Counter", "start_count", "0"),
   ("Counter", "cnt_by_val", "1"),
   ("Counter", "arith_type", "Unsigned"),
   ("Counter", "n_bits", "BitWidth"),
   ("Counter", "bin_pt", "0"),
   ("Counter", "load_pin", "on"),
   ("Counter", "rst", "off"),
   ("Counter", "en", "on"),
   ("Logical", "logical_function", "OR"),
   ("Logical", "latency", "0"),
   ("Mux", "latency", "0"),
   ("Mux", "precision", "Full"),
   ("Relational", "mode", "a=b"),
   ("Relational", "latency", "0"),
   ("Relational1", "mode", "a!=b"),
   ("Relational1", "latency", "0")]

theorem sync_inventory : syncNodes.length = 13 ∧ syncWires.length = 13 ∧
    (syncNodes.map (·.sid)).Nodup ∧ (syncWires.map (·.dst)).Nodup ∧
    allInputsDriven syncNodes syncWires = true := by decide

theorem sync_counter_control_routes :
    incoming syncWires (endpoint "237:6" 1) = [endpoint "237:1" 1] ∧
    incoming syncWires (endpoint "237:6" 2) = [endpoint "237:4" 1] ∧
    incoming syncWires (endpoint "237:6" 3) = [endpoint "237:7" 1] ∧
    incoming syncWires (endpoint "237:7" 1) = [endpoint "237:1" 1] ∧
    incoming syncWires (endpoint "237:7" 2) = [endpoint "237:10" 1] := by decide

theorem sync_detection_routes :
    incoming syncWires (endpoint "237:9" 1) = [endpoint "237:2" 1] ∧
    incoming syncWires (endpoint "237:9" 2) = [endpoint "237:6" 1] ∧
    incoming syncWires (endpoint "237:10" 1) = [endpoint "237:6" 1] ∧
    incoming syncWires (endpoint "237:10" 2) = [endpoint "237:3" 1] := by decide

theorem sync_output_routes :
    incoming syncWires (endpoint "237:8" 1) = [endpoint "237:5" 1] ∧
    incoming syncWires (endpoint "237:8" 2) = [endpoint "237:1" 1] ∧
    incoming syncWires (endpoint "237:8" 3) = [endpoint "237:9" 1] ∧
    incoming syncWires (endpoint "237:13" 1) = [endpoint "237:8" 1] := by decide

theorem sync_zero_latency_primitives :
    ("Logical", "latency", "0") ∈ syncPrimitiveSettings ∧
    ("Mux", "latency", "0") ∈ syncPrimitiveSettings ∧
    ("Relational", "latency", "0") ∈ syncPrimitiveSettings ∧
    ("Relational1", "latency", "0") ∈ syncPrimitiveSettings := by decide

def loopBramNodes : List Node :=
  [⟨"1:7:1", "din", "Inport", 0, 1⟩,
   ⟨"1:7:2", "constant", "Constant", 0, 1⟩,
   ⟨"1:7:3", "counter", "Counter", 0, 1⟩,
   ⟨"1:7:4", "ram", "Single Port RAM", 3, 1⟩,
   ⟨"1:7:5", "dout", "Outport", 1, 0⟩]

def loopBramWires : List Wire :=
  [wire "1:7:3" 1 "1:7:4" 1,
   wire "1:7:1" 1 "1:7:4" 2,
   wire "1:7:2" 1 "1:7:4" 3,
   wire "1:7:4" 1 "1:7:5" 1]

def loopBramSettings : List (String × String × String) :=
  [("counter", "cnt_to", "DelayLen - bram_latency - 1"),
   ("counter", "start_count", "0"),
   ("counter", "en", "off"),
   ("ram", "initVector", "0"),
   ("ram", "write_mode", "Read Before Write"),
   ("ram", "latency", "bram_latency"),
   ("ram", "en", "off"),
   ("constant", "const", "1")]

theorem loop_bram_inventory : loopBramNodes.length = 5 ∧ loopBramWires.length = 4 ∧
    (loopBramNodes.map (·.sid)).Nodup ∧ (loopBramWires.map (·.dst)).Nodup ∧
    allInputsDriven loopBramNodes loopBramWires = true := by decide

theorem loop_bram_routes :
    incoming loopBramWires (endpoint "1:7:4" 1) = [endpoint "1:7:3" 1] ∧
    incoming loopBramWires (endpoint "1:7:4" 2) = [endpoint "1:7:1" 1] ∧
    incoming loopBramWires (endpoint "1:7:4" 3) = [endpoint "1:7:2" 1] ∧
    incoming loopBramWires (endpoint "1:7:5" 1) = [endpoint "1:7:4" 1] := by decide

def delayBramMaskDefaults : List (String × String) :=
  [("DelayLen", "4"), ("bram_latency", "2"), ("use_dsp48", "off"), ("async", "off")]
def delaySlrMaskDefaults : List (String × String) :=
  [("DelayLen", "0"), ("async", "off")]
def syncDelayMaskDefaults : List (String × String) := [("DelayLen", "4")]

theorem loop_children_synchronous :
    ("async", "off") ∈ delayBramMaskDefaults ∧ ("async", "off") ∈ delaySlrMaskDefaults := by decide

/-- Integral geometry classification of the delegated BRAM helper. Its generic
zero branch still exists, but fixed auto_tap cannot call it with zero. Both positive-depth
parameters must lie within the exact integer range through flintmax. -/
def bramDisposition (delay latency : Int) : String :=
  if delay < 0 ∨ 2^53 < delay then "reject"
  else if delay = 0 then "empty"
  else if latency < 1 ∨ 2^53 < latency ∨ delay ≤ latency + 1 then "reject"
  else "generate"

/-- The fixed parent guards force a positive loop depth for every admitted
antenna count and accumulation period, including singleton and odd arrays. -/
theorem loop_delay_positive (n a : Int) (hn : 0 < n) (ha : 2 ≤ a) :
    0 < loopDelay n a := by
  have hu : 0 < halfUp n := by unfold halfUp; omega
  have hv : halfDown n ≤ halfUp n := by unfold halfDown halfUp; omega
  have hp : 0 < (a - 1) * halfUp n := Int.mul_pos (by omega) hu
  unfold loopDelay
  omega

/-- Restated CASPER-283 witness: the generic helper's zero cleanup is
unreachable through the fixed auto_tap public loop configuration. -/
theorem bram_zero_before_error (n a b : Int) (hn : 0 < n) (ha : 2 ≤ a) :
    bramDisposition (loopDelay n a) b ≠ "empty" := by
  have hd := loop_delay_positive n a hn ha
  unfold bramDisposition
  split
  · decide
  · simp only [show loopDelay n a ≠ 0 by omega, ite_false]
    split <;> decide

theorem bram_rejection (d b : Int) (hn : d ≠ 0) (h : d ≤ b + 1) :
    bramDisposition d b = "reject" := by simp [bramDisposition, hn, h]

theorem bram_generation (d b : Int) (hb : 1 ≤ b) (h : b + 1 < d)
    (bounds : d ≤ 2^53 ∧ b ≤ 2^53) :
    bramDisposition d b = "generate" := by
  unfold bramDisposition
  split
  · omega
  split
  · omega
  split
  · omega
  · rfl

theorem bram_boundary_witnesses :
    bramDisposition (-1) 2 = "reject" ∧ bramDisposition 3 2 = "reject" ∧
    bramDisposition 4 2 = "generate" ∧ bramDisposition 2 0 = "reject" ∧
    bramDisposition (2^53) (2^53 - 2) = "generate" ∧
    bramDisposition (2^53 + 1) 2 = "reject" ∧
    bramDisposition (2^54) (2^53 + 1) = "reject" := by decide

def canonicalChildNodes : List Casper.DualPolCmac.Source.Node :=
  [⟨815, "a1", "Inport", 0, 1⟩,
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
   ⟨844, "valid_out", "Outport", 1, 0⟩]

def canonicalChildWires : List Casper.DualPolCmac.Source.Wire :=
  [Casper.DualPolCmac.Source.wire 817 1 828 1,
   Casper.DualPolCmac.Source.wire 817 1 831 1,
   Casper.DualPolCmac.Source.wire 817 1 834 1,
   Casper.DualPolCmac.Source.wire 817 1 827 1,
   Casper.DualPolCmac.Source.wire 816 1 826 1,
   Casper.DualPolCmac.Source.wire 816 1 833 1,
   Casper.DualPolCmac.Source.wire 816 1 830 1,
   Casper.DualPolCmac.Source.wire 816 1 825 1,
   Casper.DualPolCmac.Source.wire 815 1 835 1,
   Casper.DualPolCmac.Source.wire 815 1 832 1,
   Casper.DualPolCmac.Source.wire 815 1 829 1,
   Casper.DualPolCmac.Source.wire 815 1 824 1,
   Casper.DualPolCmac.Source.wire 856 1 820 4,
   Casper.DualPolCmac.Source.wire 855 1 820 3,
   Casper.DualPolCmac.Source.wire 927 1 820 2,
   Casper.DualPolCmac.Source.wire 858 1 820 1,
   Casper.DualPolCmac.Source.wire 856 2 844 1,
   Casper.DualPolCmac.Source.wire 855 2 838 1,
   Casper.DualPolCmac.Source.wire 927 2 837 1,
   Casper.DualPolCmac.Source.wire 818 1 856 4,
   Casper.DualPolCmac.Source.wire 818 1 855 4,
   Casper.DualPolCmac.Source.wire 818 1 927 4,
   Casper.DualPolCmac.Source.wire 818 1 858 4,
   Casper.DualPolCmac.Source.wire 827 1 856 3,
   Casper.DualPolCmac.Source.wire 826 1 856 2,
   Casper.DualPolCmac.Source.wire 835 1 856 1,
   Casper.DualPolCmac.Source.wire 823 1 855 5,
   Casper.DualPolCmac.Source.wire 834 1 855 3,
   Casper.DualPolCmac.Source.wire 833 1 855 2,
   Casper.DualPolCmac.Source.wire 832 1 855 1,
   Casper.DualPolCmac.Source.wire 821 1 927 5,
   Casper.DualPolCmac.Source.wire 858 2 836 1,
   Casper.DualPolCmac.Source.wire 819 1 856 5,
   Casper.DualPolCmac.Source.wire 820 1 843 1,
   Casper.DualPolCmac.Source.wire 831 1 927 3,
   Casper.DualPolCmac.Source.wire 830 1 927 2,
   Casper.DualPolCmac.Source.wire 829 1 927 1,
   Casper.DualPolCmac.Source.wire 828 1 858 3,
   Casper.DualPolCmac.Source.wire 825 1 858 2,
   Casper.DualPolCmac.Source.wire 824 1 858 1,
   Casper.DualPolCmac.Source.wire 822 1 858 5]

/-! ## The active fixed generator

The saved BRAM XML above and the generated synchronous graph have the same
ports and wiring. Their parameter text differs: the fixed generator normalizes
numeric classes before doing address and latency arithmetic. SLR node IDs below
are stable structural names, since fresh Simulink allocation does not preserve
the saved BRAM instance's numeric IDs.
-/

def generatedBramSettings : List (String × String × String) :=
  [("counter", "cnt_to", "double(DelayLen) - double(bram_latency) - 1"),
   ("counter", "start_count", "0"),
   ("counter", "rst", "off"),
   ("counter", "load_pin", "off"),
   ("counter", "en", "off"),
   ("ram", "initVector", "0"),
   ("ram", "write_mode", "Read Before Write"),
   ("ram", "latency", "double(bram_latency)"),
   ("ram", "en", "off"),
   ("constant", "const", "1")]

def loopSlrNodes : List Node :=
  [⟨"1:7:1", "din", "Inport", 0, 1⟩,
   ⟨"1:7:slr", "dly", "Delay", 1, 1⟩,
   ⟨"1:7:5", "dout", "Outport", 1, 0⟩]

def loopSlrWires : List Wire :=
  [wire "1:7:1" 1 "1:7:slr" 1,
   wire "1:7:slr" 1 "1:7:5" 1]

def generatedSlrSettings : List (String × String × String) :=
  [("dly", "latency", "double(DelayLen)"), ("dly", "en", "off"),
   ("dly", "reg_retiming", "on")]

/-- Positive-depth branch selected by the fixed parent. -/
def generatedLoopNodes (useBram : Bool) : List Node :=
  if useBram then loopBramNodes else loopSlrNodes

def generatedLoopWires (useBram : Bool) : List Wire :=
  if useBram then loopBramWires else loopSlrWires

/-- Flattening keeps subsystem port blocks as explicit 1→1 boundary aliases.
The parent edge drives the input alias, and the output alias drives the parent
output. This connects the internal graph instead of treating a child output as
an unconditionally available source. -/
def boundaryNode (n : Node) : Node :=
  if n.kind = "Inport" ∨ n.kind = "Outport" then
    { n with kind := "Boundary", inputs := 1, outputs := 1 }
  else n

def childKernelIds : List Nat := [858, 927, 855, 856]

def kernelInputName (port : Nat) : String :=
  match port with
  | 1 => "a+bi"
  | 2 => "c+di"
  | 3 => "acc_in"
  | 4 => "sync"
  | 5 => "valid_in"
  | _ => "invalid"

def kernelOutputName (port : Nat) : String :=
  match port with
  | 1 => "acc_out"
  | 2 => "valid_out"
  | _ => "invalid"

def childSid (sid : Nat) : String := "cmac:" ++ toString sid
def kernelSid (sid : Nat) (name : String) : String := childSid sid ++ "/" ++ name

def childEndpoint (e : Casper.DualPolCmac.Source.Endpoint) (isOutput : Bool) : Endpoint :=
  if childKernelIds.contains e.sid then
    endpoint (kernelSid e.sid (if isOutput then kernelOutputName e.port
      else kernelInputName e.port)) 1
  else endpoint (childSid e.sid) e.port

def kernelNodes (sid : Nat) (g : Casper.DualPolCmac.Source.ChildTemplate) : List Node :=
  g.nodes.map fun n => boundaryNode ⟨kernelSid sid n.name, n.name, n.kind, n.inputs, n.outputs⟩

def kernelWires (sid : Nat) (g : Casper.DualPolCmac.Source.ChildTemplate) : List Wire :=
  g.wires.map fun w => wire (kernelSid sid w.src.name) w.src.port
    (kernelSid sid w.dst.name) w.dst.port

/-- All four independently snapshotted CMAC templates are expanded. The
remaining arithmetic/storage primitives are the accepted CMAC semantic
boundary, with every primitive input still required to have a wire. -/
def generatedChildNodes : List Node :=
  ((canonicalChildNodes.filter fun n => !childKernelIds.contains n.sid).map fun n =>
    boundaryNode ⟨childSid n.sid, n.name, n.kind, n.inputs, n.outputs⟩) ++
  kernelNodes 858 Casper.DualPolCmac.Source.childHH ++
  kernelNodes 927 Casper.DualPolCmac.Source.childLL ++
  kernelNodes 855 Casper.DualPolCmac.Source.childHL ++
  kernelNodes 856 Casper.DualPolCmac.Source.childLH

def generatedChildWires : List Wire :=
  (canonicalChildWires.map fun w => ⟨childEndpoint w.src true, childEndpoint w.dst false⟩) ++
  kernelWires 858 Casper.DualPolCmac.Source.childHH ++
  kernelWires 927 Casper.DualPolCmac.Source.childLL ++
  kernelWires 855 Casper.DualPolCmac.Source.childHL ++
  kernelWires 856 Casper.DualPolCmac.Source.childLH

def parentInputEndpoint (e : Endpoint) : Endpoint :=
  if e.sid = "1:7" then endpoint "1:7:1" e.port
  else if e.sid = "1:9" then endpoint "237:1" e.port
  else if e.sid = "1:21" then endpoint (childSid (814 + e.port)) 1
  else e

def parentOutputEndpoint (e : Endpoint) : Endpoint :=
  if e.sid = "1:7" then endpoint "1:7:5" e.port
  else if e.sid = "1:9" then endpoint "237:13" e.port
  else if e.sid = "1:21" then
    endpoint (childSid (if e.port = 1 then 843 else 844)) 1
  else e

/-- Full generated structure after resolving the two legal loop implementations.
All outer public ports, child ports, constants, muxes and terminators remain in
the graph. There are no conditional public sideband ports in auto_tap. -/
def generatedNodes (useBram : Bool) : List Node :=
  (parentNodes.filter fun n => !(n.sid == "1:7" || n.sid == "1:9" || n.sid == "1:21")) ++
  (generatedLoopNodes useBram).map boundaryNode ++ syncNodes.map boundaryNode ++
  generatedChildNodes

def generatedWires (useBram : Bool) : List Wire :=
  (parentWires.map fun w => ⟨parentOutputEndpoint w.src, parentInputEndpoint w.dst⟩) ++
  generatedLoopWires useBram ++ syncWires ++ generatedChildWires

def publicDriver (output : String) : Endpoint :=
  match output with
  | "1:10" => endpoint "1:1" 1
  | "1:11" => endpoint "1:2" 1
  | "1:12" => endpoint "1:7:5" 1
  | "1:13" => endpoint "cmac:843" 1
  | "1:14" => endpoint "cmac:844" 1
  | "1:15" => endpoint "1:6" 1
  | "1:16" => endpoint "237:13" 1
  | _ => endpoint "invalid" 0

/-- A concrete path consists of actual wires, joins at internal nodes, and ends
at the named public output. Its nonempty requirement is checked separately. -/
def followsWires (edges : List Wire) (target : String) : String → List Wire → Bool
  | source, [] => source == target
  | source, w :: ws => w.src.sid == source && edges.contains w &&
      followsWires edges target w.dst.sid ws

def concreteRoute (edges : List Wire) (source target : String) (route : List Wire) : Bool :=
  !route.isEmpty && followsWires edges target source route

def publicPathStart (output : String) : String :=
  match output with
  | "1:10" => "1:1"
  | "1:11" => "1:2"
  | "1:12" => "1:3"
  | "1:13" => "1:1"
  | "1:14" => "1:5"
  | "1:15" => "1:6"
  | "1:16" => "1:6"
  | _ => "invalid"

/-- Explicit source-to-output witnesses include RAM/SLR storage, the sync
counter/detector/mux, and the CMAC arithmetic/valid paths. -/
def publicPath (useBram : Bool) (output : String) : List Wire :=
  match output with
  | "1:10" => [wire "1:1" 1 "1:10" 1]
  | "1:11" => [wire "1:2" 1 "1:11" 1]
  | "1:12" =>
      [wire "1:3" 1 "1:7:1" 1] ++
      (if useBram then
        [wire "1:7:1" 1 "1:7:4" 2, wire "1:7:4" 1 "1:7:5" 1]
       else [wire "1:7:1" 1 "1:7:slr" 1, wire "1:7:slr" 1 "1:7:5" 1]) ++
      [wire "1:7:5" 1 "1:12" 1]
  | "1:13" =>
      [wire "1:1" 1 "cmac:815" 1,
       wire "cmac:815" 1 "cmac:824" 1,
       wire "cmac:824" 1 "cmac:858/a+bi" 1,
       wire "cmac:858/a+bi" 1 "cmac:858/cmult*" 1,
       wire "cmac:858/cmult*" 1 "cmac:858/c_to_ri1" 1,
       wire "cmac:858/c_to_ri1" 1 "cmac:858/acc" 2,
       wire "cmac:858/acc" 1 "cmac:858/ri_to_c" 1,
       wire "cmac:858/ri_to_c" 1 "cmac:858/acc_out" 1,
       wire "cmac:858/acc_out" 1 "cmac:820" 1,
       wire "cmac:820" 1 "cmac:843" 1,
       wire "cmac:843" 1 "1:13" 1]
  | "1:14" =>
      [wire "1:5" 1 "cmac:819" 1,
       wire "cmac:819" 1 "cmac:856/valid_in" 1,
       wire "cmac:856/valid_in" 1 "cmac:856/acc1" 4,
       wire "cmac:856/acc1" 2 "cmac:856/valid_out" 1,
       wire "cmac:856/valid_out" 1 "cmac:844" 1,
       wire "cmac:844" 1 "1:14" 1]
  | "1:15" => [wire "1:6" 1 "1:15" 1]
  | "1:16" =>
      [wire "1:6" 1 "237:1" 1,
       wire "237:1" 1 "237:6" 1,
       wire "237:6" 1 "237:9" 2,
       wire "237:9" 1 "237:8" 3,
       wire "237:8" 1 "237:13" 1,
       wire "237:13" 1 "1:16" 1]
  | _ => []

theorem generated_loop_nonempty (useBram : Bool) :
    (generatedLoopNodes useBram).isEmpty = false ∧
    (generatedLoopWires useBram).isEmpty = false ∧
    allInputsDriven (generatedLoopNodes useBram) (generatedLoopWires useBram) = true := by
  cases useBram <;> decide

/-- Public-output shape, every generated endpoint, every primitive input,
concrete public drivers and nonempty source paths form one structural contract.
Its proof is compiled unchanged by the disconnection mutation suite. -/
def GeneratedStructuralContract (useBram : Bool) : Prop :=
  publicOutputs.map (·.1) = ["1:10", "1:11", "1:12", "1:13", "1:14", "1:15", "1:16"] ∧
  (generatedWires useBram).all (fun w =>
    endpointExists (generatedNodes useBram) w.src false &&
    endpointExists (generatedNodes useBram) w.dst true) = true ∧
  allInputsDriven (generatedNodes useBram) (generatedWires useBram) = true ∧
  publicOutputs.all (fun p =>
    decide (incoming (generatedWires useBram) (endpoint p.1 1) = [publicDriver p.1]) &&
    endpointExists (generatedNodes useBram) (publicDriver p.1) false &&
    endpointExists (generatedNodes useBram) (endpoint p.1 1) true) = true ∧
  publicOutputs.all (fun p =>
    (publicInputs.map (·.1)).contains (publicPathStart p.1) &&
    concreteRoute (generatedWires useBram) (publicPathStart p.1) p.1
      (publicPath useBram p.1)) = true

theorem generated_structural_contract (useBram : Bool) :
    GeneratedStructuralContract useBram := by
  unfold GeneratedStructuralContract
  cases useBram <;> decide +kernel

theorem generated_ports_well_formed (useBram : Bool) :
    (generatedWires useBram).all (fun w =>
      endpointExists (generatedNodes useBram) w.src false &&
      endpointExists (generatedNodes useBram) w.dst true) = true := by
  exact (generated_structural_contract useBram).2.1

/-- Universal, pointwise endpoint completeness, not merely a finite inventory
count. The graph parameter ranges over both generated loop implementations. -/
theorem generated_endpoints_exist (useBram : Bool) (w : Wire)
    (hw : w ∈ generatedWires useBram) :
    endpointExists (generatedNodes useBram) w.src false = true ∧
    endpointExists (generatedNodes useBram) w.dst true = true := by
  simpa only [Bool.and_eq_true] using
    ((List.all_eq_true.mp (generated_ports_well_formed useBram)) w hw)

theorem generated_unique_nodes (useBram : Bool) :
    ((generatedNodes useBram).map (·.sid)).Nodup := by
  cases useBram <;> decide +kernel

theorem generated_unique_drivers (useBram : Bool) :
    ((generatedWires useBram).map (·.dst)).Nodup := by
  cases useBram <;> decide +kernel

theorem generated_all_inputs_driven (useBram : Bool) :
    allInputsDriven (generatedNodes useBram) (generatedWires useBram) = true := by
  exact (generated_structural_contract useBram).2.2.1

/-- Each fixed public output has its specified concrete driver, and both driver
and output endpoints exist. This cannot be true of an empty node or wire list. -/
theorem generated_public_outputs_driven (useBram : Bool) :
    publicOutputs.all (fun p =>
      decide (incoming (generatedWires useBram) (endpoint p.1 1) = [publicDriver p.1]) &&
      endpointExists (generatedNodes useBram) (publicDriver p.1) false &&
      endpointExists (generatedNodes useBram) (endpoint p.1 1) true) = true := by
  exact (generated_structural_contract useBram).2.2.2.1

theorem generated_public_paths (useBram : Bool) :
    publicOutputs.all (fun p =>
      (publicInputs.map (·.1)).contains (publicPathStart p.1) &&
      concreteRoute (generatedWires useBram) (publicPathStart p.1) p.1
        (publicPath useBram p.1)) = true := by
  exact (generated_structural_contract useBram).2.2.2.2

/-- A pointwise non-vacuous public driver and a nonempty path from a public
input, for each advertised data or sideband output. -/
theorem every_public_output_connected (useBram : Bool) (p : String × String × Nat)
    (hp : p ∈ publicOutputs) :
    incoming (generatedWires useBram) (endpoint p.1 1) = [publicDriver p.1] ∧
    endpointExists (generatedNodes useBram) (publicDriver p.1) false = true ∧
    endpointExists (generatedNodes useBram) (endpoint p.1 1) true = true ∧
    (publicInputs.map (·.1)).contains (publicPathStart p.1) = true ∧
    concreteRoute (generatedWires useBram) (publicPathStart p.1) p.1
      (publicPath useBram p.1) = true := by
  have hd := (List.all_eq_true.mp (generated_public_outputs_driven useBram)) p hp
  have hr := (List.all_eq_true.mp (generated_public_paths useBram)) p hp
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using And.intro hd hr

/-- Restated CASPER-283 contract: the parent route is backed by a positive-depth,
nonempty, internally driven loop graph and a concrete public-to-public path. -/
theorem loop_data_route (useBram : Bool) (n a : Int) (hn : 0 < n) (ha : 2 ≤ a) :
    0 < loopDelay n a ∧
    incoming parentWires (endpoint "1:7" 1) = [endpoint "1:3" 1] ∧
    incoming parentWires (endpoint "1:12" 1) = [endpoint "1:7" 1] ∧
    (generatedLoopNodes useBram).isEmpty = false ∧
    (generatedLoopWires useBram).isEmpty = false ∧
    allInputsDriven (generatedLoopNodes useBram) (generatedLoopWires useBram) = true ∧
    concreteRoute (generatedWires useBram) "1:3" "1:12"
      (publicPath useBram "1:12") = true := by
  refine ⟨loop_delay_positive n a hn ha, by decide, by decide,
    (generated_loop_nonempty useBram).1, (generated_loop_nonempty useBram).2.1,
    (generated_loop_nonempty useBram).2.2, ?_⟩
  cases useBram <;> decide

/-- The exact referenced library graph agrees with the accepted child graph.
The reference target and overridden instance parameters are externally checked
from pinned XML/MATLAB bytes; no child-output equality is an assumption. -/
theorem accepted_child_template_bridge :
    canonicalChildNodes = Casper.DualPolCmac.Source.parentNodes ∧
    canonicalChildWires = Casper.DualPolCmac.Source.parentWires := by decide

theorem structural_contract :
    parentNodes.length = 16 ∧ parentWires.length = 14 ∧
    (parentNodes.map (·.sid)).Nodup ∧ (parentWires.map (·.dst)).Nodup ∧
    allInputsDriven parentNodes parentWires = true ∧
    canonicalChildNodes = Casper.DualPolCmac.Source.parentNodes ∧
    canonicalChildWires = Casper.DualPolCmac.Source.parentWires := by
  exact ⟨parent_inventory.1, parent_inventory.2.1, parent_unique_nodes,
    parent_unique_drivers, parent_all_inputs_driven, accepted_child_template_bridge⟩

end Casper.AutoTap.Source
