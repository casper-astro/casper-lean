import CasperLean.Blocks.TapAsyncConfig
import CasperLean.Blocks.TapAsyncMemory

/-! Exact pinned parent topology and its represented resolved compilation.
The source checker compares these literals with the retained SLX XML; Lean does not
parse MATLAB/SLX. Primitive timing/type semantics are specified separately. -/
namespace CasperLean.TapAsync

structure Node where
  name : String
  primitive : String
  inputs : Nat
  outputs : Nat
  deriving DecidableEq, Repr

abbrev Wire := String × Nat × String × Nat

def sourceNodes : List Node :=
  [⟨"din", "Inport", 0, 1⟩,
   ⟨"sync", "Inport", 0, 1⟩,
   ⟨"coeffs", "Inport", 0, 1⟩,
   ⟨"dvin", "Inport", 0, 1⟩,
   ⟨"Delay1", "xbsIndex_r4/Delay", 1, 1⟩,
   ⟨"Delay2", "xbsIndex_r4/Delay", 1, 1⟩,
   ⟨"Mult", "xbsIndex_r4/Mult", 2, 1⟩,
   ⟨"Mult1", "xbsIndex_r4/Mult", 2, 1⟩,
   ⟨"Single Port RAM", "xbsIndex_r4/Single Port RAM", 3, 1⟩,
   ⟨"Slice", "xbsIndex_r4/Slice", 1, 1⟩,
   ⟨"Slice1", "xbsIndex_r4/Slice", 1, 1⟩,
   ⟨"addr_ctr", "xbsIndex_r4/Counter", 0, 1⟩,
   ⟨"interpret_coeff", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"ri_to_c", "SubSystem", 2, 1⟩,
   ⟨"split_data", "SubSystem", 1, 2⟩,
   ⟨"sync_delay", "casper_library_delays/sync_delay", 1, 1⟩,
   ⟨"tapout_delay", "xbsIndex_r4/Delay", 1, 1⟩,
   ⟨"dout", "Outport", 1, 0⟩,
   ⟨"sync_out", "Outport", 1, 0⟩,
   ⟨"coeff_out", "Outport", 1, 0⟩,
   ⟨"dv_out", "Outport", 1, 0⟩,
   ⟨"taps_out", "Outport", 1, 0⟩]

def sourceWires : List Wire :=
  [("coeffs", 1, "Slice1", 1),
   ("coeffs", 1, "Slice", 1),
   ("Mult", 1, "ri_to_c", 2),
   ("Mult1", 1, "ri_to_c", 1),
   ("split_data", 2, "Mult", 1),
   ("split_data", 1, "Mult1", 1),
   ("sync", 1, "sync_delay", 1),
   ("din", 1, "split_data", 1),
   ("din", 1, "Single Port RAM", 2),
   ("sync_delay", 1, "sync_out", 1),
   ("Slice1", 1, "Delay1", 1),
   ("Slice", 1, "interpret_coeff", 1),
   ("interpret_coeff", 1, "Mult1", 2),
   ("interpret_coeff", 1, "Mult", 2),
   ("addr_ctr", 1, "Single Port RAM", 1),
   ("Single Port RAM", 1, "dout", 1),
   ("ri_to_c", 1, "tapout_delay", 1),
   ("dvin", 1, "Single Port RAM", 3),
   ("dvin", 1, "Delay2", 1),
   ("Delay1", 1, "coeff_out", 1),
   ("Delay2", 1, "dv_out", 1),
   ("tapout_delay", 1, "taps_out", 1)]

def sourceSettings : List (String × String × String) :=
  [("Delay1", "latency", "bram_latency"),
   ("Delay1", "en", "off"),
   ("Delay1", "rst", "off"),
   ("Delay2", "latency", "bram_latency"),
   ("Delay2", "en", "off"),
   ("Delay2", "rst", "off"),
   ("Mult", "precision", "Full"),
   ("Mult", "latency", "mult_latency"),
   ("Mult", "en", "off"),
   ("Mult", "use_behavioral_HDL", "on"),
   ("Mult", "use_embedded", "off"),
   ("Mult", "pipeline", "on"),
   ("Mult", "optimum_pipeline", "off"),
   ("Mult1", "precision", "Full"),
   ("Mult1", "latency", "mult_latency"),
   ("Mult1", "en", "off"),
   ("Mult1", "use_behavioral_HDL", "on"),
   ("Mult1", "use_embedded", "off"),
   ("Mult1", "pipeline", "on"),
   ("Mult1", "optimum_pipeline", "off"),
   ("Single Port RAM", "depth", "2^(pfb_bits - simul_bits)"),
   ("Single Port RAM", "initVector", "0"),
   ("Single Port RAM", "write_mode", "Read Before Write"),
   ("Single Port RAM", "rst", "off"),
   ("Single Port RAM", "init_reg", "0"),
   ("Single Port RAM", "en", "off"),
   ("Single Port RAM", "latency", "bram_latency"),
   ("Slice", "nbits", "coeff_bits"),
   ("Slice", "mode", "Lower Bit Location + Width"),
   ("Slice", "bit0", "0"),
   ("Slice", "base0", "LSB of Input"),
   ("Slice1", "mode", "Two Bit Locations"),
   ("Slice1", "bit1", "0"),
   ("Slice1", "base1", "MSB of Input"),
   ("Slice1", "bit0", "coeff_bits"),
   ("Slice1", "base0", "LSB of Input"),
   ("Slice1", "nbits", "coeff_bits * (total_taps - 1)"),
   ("addr_ctr", "cnt_type", "Free Running"),
   ("addr_ctr", "operation", "Up"),
   ("addr_ctr", "start_count", "0"),
   ("addr_ctr", "cnt_by_val", "1"),
   ("addr_ctr", "arith_type", "Unsigned"),
   ("addr_ctr", "n_bits", "pfb_bits - simul_bits"),
   ("addr_ctr", "bin_pt", "0"),
   ("addr_ctr", "load_pin", "off"),
   ("addr_ctr", "rst", "off"),
   ("addr_ctr", "en", "off"),
   ("interpret_coeff", "force_arith_type", "on"),
   ("interpret_coeff", "arith_type", "Signed  (2's comp)"),
   ("interpret_coeff", "force_bin_pt", "on"),
   ("interpret_coeff", "bin_pt", "coeff_bits - 1"),
   ("sync_delay", "DelayLen", "2^(pfb_bits - simul_bits)"),
   ("tapout_delay", "latency", "bram_latency * (total_taps - this_tap)"),
   ("tapout_delay", "en", "off"),
   ("tapout_delay", "rst", "off")]


abbrev Setting := String × String × String

structure Drawing where
  nodes : List Node
  wires : List Wire
  settings : List Setting
  deriving DecidableEq, Repr

def join (a b : Drawing) : Drawing :=
  ⟨a.nodes ++ b.nodes, a.wires ++ b.wires, a.settings ++ b.settings⟩

def device (name kind : String) (inputs : List String) (params : List (String × String)) : Drawing :=
  ⟨[⟨name, kind, inputs.length, 1⟩],
   inputs.zipIdx.map (fun (src,k) => (src,1,name,k+1)),
   params.map (fun (key,v) => (name,key,v))⟩


def pairDrawing  : Drawing :=
  join ⟨[⟨"re", "Inport", 0, 1⟩],
    [],
    [("re", "Port", "1")]⟩ (join ⟨[⟨"im", "Inport", 0, 1⟩],
    [],
    [("im", "Port", "2")]⟩ (join (device "Reinterpret" "xbsIndex_r4/Reinterpret" ["re"] [("force_arith_type", "on"),
    ("arith_type", "Unsigned"),
    ("force_bin_pt", "on"),
    ("bin_pt", "0")]) (join (device "Reinterpret1" "xbsIndex_r4/Reinterpret" ["im"] [("force_arith_type", "on"),
    ("arith_type", "Unsigned"),
    ("force_bin_pt", "on"),
    ("bin_pt", "0")]) (join (device "Concat" "xbsIndex_r4/Concat" ["Reinterpret","Reinterpret1"] [("num_inputs", "2")]) ⟨[⟨"c", "Outport", 1, 0⟩],
    [("Concat", 1, "c", 1)],
    [("c", "Port", "1")]⟩))))

theorem pairDrawing_contract  :
    pairDrawing  =
    ⟨[⟨"re", "Inport", 0, 1⟩,
    ⟨"im", "Inport", 0, 1⟩,
    ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", 1, 1⟩,
    ⟨"Reinterpret1", "xbsIndex_r4/Reinterpret", 1, 1⟩,
    ⟨"Concat", "xbsIndex_r4/Concat", 2, 1⟩,
    ⟨"c", "Outport", 1, 0⟩],
    [("re", 1, "Reinterpret", 1),
    ("im", 1, "Reinterpret1", 1),
    ("Reinterpret", 1, "Concat", 1),
    ("Reinterpret1", 1, "Concat", 2),
    ("Concat", 1, "c", 1)],
    [("re", "Port", "1"),
    ("im", "Port", "2"),
    ("Reinterpret", "force_arith_type", "on"),
    ("Reinterpret", "arith_type", "Unsigned"),
    ("Reinterpret", "force_bin_pt", "on"),
    ("Reinterpret", "bin_pt", "0"),
    ("Reinterpret1", "force_arith_type", "on"),
    ("Reinterpret1", "arith_type", "Unsigned"),
    ("Reinterpret1", "force_bin_pt", "on"),
    ("Reinterpret1", "bin_pt", "0"),
    ("Concat", "num_inputs", "2"),
    ("c", "Port", "1")]⟩ := rfl

def sliceOffset (w : Nat) :=
  if w = 0 then "0" else String.ofList (['-'] ++ Nat.toDigits 10 w)
theorem slice_offset (w : Nat) : sliceOffset w = toString (-(w : Int)) := by
  cases w with
  | zero => rfl
  | succ n =>
    unfold sliceOffset
    rw [ite_eq_right (Nat.succ_ne_zero n),String.ofList_append]
    rfl

def splitDrawing (w : Nat) (debug : Bool) : Drawing :=
  join ⟨[⟨"bus_in", "Inport", 0, 1⟩],
    [],
    [("bus_in", "Port", "1")]⟩ (join (device "slice2" "xbsIndex_r4/Slice" ["bus_in"] [("boolean_output", "off"),
    ("nbits", toString w),
    ("bit1", "0"),
    ("mode", "Upper Bit Location + Width"),
    ("base1", "MSB of Input")]) (join (device "reinterpret2" "xbsIndex_r4/Reinterpret" ["slice2"] [("force_arith_type", "on"),
    ("arith_type", if debug then "Unsigned" else "Signed  (2's comp)"),
    ("force_bin_pt", "on"),
    ("bin_pt", if debug then "0" else toString (w-1))]) (join ⟨[⟨"msb_out2", "Outport", 1, 0⟩],
    [("reinterpret2", 1, "msb_out2", 1)],
    [("msb_out2", "Port", "1")]⟩ (join (device "slice1" "xbsIndex_r4/Slice" ["bus_in"] [("boolean_output", "off"),
    ("nbits", toString w),
    ("bit1", sliceOffset w),
    ("mode", "Upper Bit Location + Width"),
    ("base1", "MSB of Input")]) (join (device "reinterpret1" "xbsIndex_r4/Reinterpret" ["slice1"] [("force_arith_type", "on"),
    ("arith_type", if debug then "Unsigned" else "Signed  (2's comp)"),
    ("force_bin_pt", "on"),
    ("bin_pt", if debug then "0" else toString (w-1))]) ⟨[⟨"lsb_out1", "Outport", 1, 0⟩],
    [("reinterpret1", 1, "lsb_out1", 1)],
    [("lsb_out1", "Port", "2")]⟩)))))

theorem splitDrawing_contract (w : Nat) (debug : Bool) :
    splitDrawing w debug =
    ⟨[⟨"bus_in", "Inport", 0, 1⟩,
    ⟨"slice2", "xbsIndex_r4/Slice", 1, 1⟩,
    ⟨"reinterpret2", "xbsIndex_r4/Reinterpret", 1, 1⟩,
    ⟨"msb_out2", "Outport", 1, 0⟩,
    ⟨"slice1", "xbsIndex_r4/Slice", 1, 1⟩,
    ⟨"reinterpret1", "xbsIndex_r4/Reinterpret", 1, 1⟩,
    ⟨"lsb_out1", "Outport", 1, 0⟩],
    [("bus_in", 1, "slice2", 1),
    ("slice2", 1, "reinterpret2", 1),
    ("reinterpret2", 1, "msb_out2", 1),
    ("bus_in", 1, "slice1", 1),
    ("slice1", 1, "reinterpret1", 1),
    ("reinterpret1", 1, "lsb_out1", 1)],
    [("bus_in", "Port", "1"),
    ("slice2", "boolean_output", "off"),
    ("slice2", "nbits", toString w),
    ("slice2", "bit1", "0"),
    ("slice2", "mode", "Upper Bit Location + Width"),
    ("slice2", "base1", "MSB of Input"),
    ("reinterpret2", "force_arith_type", "on"),
    ("reinterpret2", "arith_type", if debug then "Unsigned" else "Signed  (2's comp)"),
    ("reinterpret2", "force_bin_pt", "on"),
    ("reinterpret2", "bin_pt", if debug then "0" else toString (w-1)),
    ("msb_out2", "Port", "1"),
    ("slice1", "boolean_output", "off"),
    ("slice1", "nbits", toString w),
    ("slice1", "bit1", toString (-(w : Int))),
    ("slice1", "mode", "Upper Bit Location + Width"),
    ("slice1", "base1", "MSB of Input"),
    ("reinterpret1", "force_arith_type", "on"),
    ("reinterpret1", "arith_type", if debug then "Unsigned" else "Signed  (2's comp)"),
    ("reinterpret1", "force_bin_pt", "on"),
    ("reinterpret1", "bin_pt", if debug then "0" else toString (w-1)),
    ("lsb_out1", "Port", "2")]⟩ := by
  unfold splitDrawing
  rw [slice_offset]
  rfl

def shallowCore (b : Nat) : Drawing :=
  join ⟨[⟨"mark", "Inport", 0, 1⟩],
    [],
    [("mark", "Port", "1")]⟩ (join ⟨[⟨"valid", "Inport", 0, 1⟩],
    [],
    [("valid", "Port", "2")]⟩ (join ⟨[⟨"out", "Outport", 1, 0⟩],
    [("marked_return", 1, "out", 1)],
    [("out", "Port", "1")]⟩ (join (device "started" "xbsIndex_r4/Delay" ["valid","valid"] [("latency", "1"),
    ("en", "on")]) (join (device "invalid" "xbsIndex_r4/Inverter" ["valid"] [("latency", "0")]) (join (device "bubble" "xbsIndex_r4/Logical" ["started","invalid"] [("logical_function", "AND"),
    ("latency", "0")]) (join (device "input_slot" "xbsIndex_r4/Inverter" ["bubble"] [("latency", "0")]) (join (device "return_bubble" "xbsIndex_r4/Delay" ["bubble"] [("latency", toString b)]) (join (device "return_slot" "xbsIndex_r4/Inverter" ["return_bubble"] [("latency", "0")]) (join (device "bubbles_in" "xbsIndex_r4/Counter" ["bubble"] [("cnt_type", "Free Running"),
    ("operation", "Up"),
    ("cnt_by_val", "1"),
    ("arith_type", "Unsigned"),
    ("n_bits", toString (Sync.bits b)),
    ("bin_pt", "0"),
    ("en", "on"),
    ("start_count", "0")]) (join (device "bubbles_out" "xbsIndex_r4/Counter" ["return_bubble"] [("cnt_type", "Free Running"),
    ("operation", "Up"),
    ("cnt_by_val", "1"),
    ("arith_type", "Unsigned"),
    ("n_bits", toString (Sync.bits b)),
    ("bin_pt", "0"),
    ("en", "on"),
    ("start_count", "0")]) (join (device "bubble_count" "xbsIndex_r4/AddSub" ["bubbles_in","bubbles_out"] [("mode", "Subtraction"),
    ("latency", "0"),
    ("en", "off"),
    ("precision", "User Defined"),
    ("arith_type", "Unsigned"),
    ("n_bits", toString (Sync.bits b)),
    ("bin_pt", "0"),
    ("overflow", "Wrap"),
    ("use_behavioral_HDL", "on")]) (join (device "next_serial" "xbsIndex_r4/Counter" ["mark"] [("cnt_type", "Free Running"),
    ("operation", "Up"),
    ("cnt_by_val", "1"),
    ("arith_type", "Unsigned"),
    ("n_bits", toString (Sync.bits b)),
    ("bin_pt", "0"),
    ("en", "on"),
    ("start_count", "1")]) (join (device "received" "xbsIndex_r4/Delay" ["next_serial","mark"] [("latency", "1"),
    ("en", "on")]) (join (device "through_input" "xbsIndex_r4/Mux" ["mark","received","next_serial"] [("inputs", "2"),
    ("latency", "0")]) (join (device "emitted" "xbsIndex_r4/Counter" ["marked_return"] [("cnt_type", "Free Running"),
    ("operation", "Up"),
    ("cnt_by_val", "1"),
    ("arith_type", "Unsigned"),
    ("n_bits", toString (Sync.bits b)),
    ("bin_pt", "0"),
    ("en", "on"),
    ("start_count", "0")]) (join (device "outstanding" "xbsIndex_r4/Relational" ["due","emitted"] [("mode", "a!=b"),
    ("latency", "0")]) (device "marked_return" "xbsIndex_r4/Logical" ["outstanding","return_slot"] [("logical_function", "AND"),
    ("latency", "0")])))))))))))))))))

theorem shallowCore_contract (b : Nat) :
    shallowCore b =
    ⟨[⟨"mark", "Inport", 0, 1⟩,
    ⟨"valid", "Inport", 0, 1⟩,
    ⟨"out", "Outport", 1, 0⟩,
    ⟨"started", "xbsIndex_r4/Delay", 2, 1⟩,
    ⟨"invalid", "xbsIndex_r4/Inverter", 1, 1⟩,
    ⟨"bubble", "xbsIndex_r4/Logical", 2, 1⟩,
    ⟨"input_slot", "xbsIndex_r4/Inverter", 1, 1⟩,
    ⟨"return_bubble", "xbsIndex_r4/Delay", 1, 1⟩,
    ⟨"return_slot", "xbsIndex_r4/Inverter", 1, 1⟩,
    ⟨"bubbles_in", "xbsIndex_r4/Counter", 1, 1⟩,
    ⟨"bubbles_out", "xbsIndex_r4/Counter", 1, 1⟩,
    ⟨"bubble_count", "xbsIndex_r4/AddSub", 2, 1⟩,
    ⟨"next_serial", "xbsIndex_r4/Counter", 1, 1⟩,
    ⟨"received", "xbsIndex_r4/Delay", 2, 1⟩,
    ⟨"through_input", "xbsIndex_r4/Mux", 3, 1⟩,
    ⟨"emitted", "xbsIndex_r4/Counter", 1, 1⟩,
    ⟨"outstanding", "xbsIndex_r4/Relational", 2, 1⟩,
    ⟨"marked_return", "xbsIndex_r4/Logical", 2, 1⟩],
    [("marked_return", 1, "out", 1),
    ("valid", 1, "started", 1),
    ("valid", 1, "started", 2),
    ("valid", 1, "invalid", 1),
    ("started", 1, "bubble", 1),
    ("invalid", 1, "bubble", 2),
    ("bubble", 1, "input_slot", 1),
    ("bubble", 1, "return_bubble", 1),
    ("return_bubble", 1, "return_slot", 1),
    ("bubble", 1, "bubbles_in", 1),
    ("return_bubble", 1, "bubbles_out", 1),
    ("bubbles_in", 1, "bubble_count", 1),
    ("bubbles_out", 1, "bubble_count", 2),
    ("mark", 1, "next_serial", 1),
    ("next_serial", 1, "received", 1),
    ("mark", 1, "received", 2),
    ("mark", 1, "through_input", 1),
    ("received", 1, "through_input", 2),
    ("next_serial", 1, "through_input", 3),
    ("marked_return", 1, "emitted", 1),
    ("due", 1, "outstanding", 1),
    ("emitted", 1, "outstanding", 2),
    ("outstanding", 1, "marked_return", 1),
    ("return_slot", 1, "marked_return", 2)],
    [("mark", "Port", "1"),
    ("valid", "Port", "2"),
    ("out", "Port", "1"),
    ("started", "latency", "1"),
    ("started", "en", "on"),
    ("invalid", "latency", "0"),
    ("bubble", "logical_function", "AND"),
    ("bubble", "latency", "0"),
    ("input_slot", "latency", "0"),
    ("return_bubble", "latency", toString b),
    ("return_slot", "latency", "0"),
    ("bubbles_in", "cnt_type", "Free Running"),
    ("bubbles_in", "operation", "Up"),
    ("bubbles_in", "cnt_by_val", "1"),
    ("bubbles_in", "arith_type", "Unsigned"),
    ("bubbles_in", "n_bits", toString (b.log2+1)),
    ("bubbles_in", "bin_pt", "0"),
    ("bubbles_in", "en", "on"),
    ("bubbles_in", "start_count", "0"),
    ("bubbles_out", "cnt_type", "Free Running"),
    ("bubbles_out", "operation", "Up"),
    ("bubbles_out", "cnt_by_val", "1"),
    ("bubbles_out", "arith_type", "Unsigned"),
    ("bubbles_out", "n_bits", toString (b.log2+1)),
    ("bubbles_out", "bin_pt", "0"),
    ("bubbles_out", "en", "on"),
    ("bubbles_out", "start_count", "0"),
    ("bubble_count", "mode", "Subtraction"),
    ("bubble_count", "latency", "0"),
    ("bubble_count", "en", "off"),
    ("bubble_count", "precision", "User Defined"),
    ("bubble_count", "arith_type", "Unsigned"),
    ("bubble_count", "n_bits", toString (b.log2+1)),
    ("bubble_count", "bin_pt", "0"),
    ("bubble_count", "overflow", "Wrap"),
    ("bubble_count", "use_behavioral_HDL", "on"),
    ("next_serial", "cnt_type", "Free Running"),
    ("next_serial", "operation", "Up"),
    ("next_serial", "cnt_by_val", "1"),
    ("next_serial", "arith_type", "Unsigned"),
    ("next_serial", "n_bits", toString (b.log2+1)),
    ("next_serial", "bin_pt", "0"),
    ("next_serial", "en", "on"),
    ("next_serial", "start_count", "1"),
    ("received", "latency", "1"),
    ("received", "en", "on"),
    ("through_input", "inputs", "2"),
    ("through_input", "latency", "0"),
    ("emitted", "cnt_type", "Free Running"),
    ("emitted", "operation", "Up"),
    ("emitted", "cnt_by_val", "1"),
    ("emitted", "arith_type", "Unsigned"),
    ("emitted", "n_bits", toString (b.log2+1)),
    ("emitted", "bin_pt", "0"),
    ("emitted", "en", "on"),
    ("emitted", "start_count", "0"),
    ("outstanding", "mode", "a!=b"),
    ("outstanding", "latency", "0"),
    ("marked_return", "logical_function", "AND"),
    ("marked_return", "latency", "0")]⟩ := rfl


/-- Build the stage name in one UTF-8 encoding pass. -/
def historyName (age : Nat) :=
  if age = 0 then "through_input"
  else String.ofList (['c','o','u','n','t','_'] ++ Nat.toDigits 10 age)

theorem history_name (age : Nat) :
    historyName age = if age = 0 then "through_input" else "count_" ++ toString age := by
  unfold historyName
  rw [String.ofList_append]
  rfl

def historyDrawing (d : Nat) : Drawing :=
  ⟨(List.range d).map fun k => ⟨historyName (k+1),"xbsIndex_r4/Delay",2,1⟩,
   (List.range d).flatMap fun k =>
     [(historyName k,1,historyName (k+1),1),("input_slot",1,historyName (k+1),2)],
   (List.range d).flatMap fun k =>
     [(historyName (k+1),"latency","1"),(historyName (k+1),"en","on")]⟩

def dueDrawing (d b : Nat) : Drawing :=
  ⟨[⟨"due","xbsIndex_r4/Mux",b+2,1⟩],
   ("bubble_count",1,"due",1) :: (List.range (b+1)).map (fun k => (historyName (d-k),1,"due",k+2)),
   [("due","inputs",toString (b+1)),("due","latency","0")]⟩

def shallowDrawing (d b : Nat) := join (shallowCore b) (join (historyDrawing d) (dueDrawing d b))

theorem shallow_inventory (d b : Nat) :
    shallowDrawing d b =
      let reg := fun k => "count_" ++ toString (k+1 : Nat)
      let tap := fun k => if k = 0 then "through_input" else "count_" ++ toString (k : Nat)
      let stages := List.range d
      let mux := List.range (b+1)
      let base := shallowCore b
      ⟨base.nodes ++ (stages.map (fun k => ⟨reg k,"xbsIndex_r4/Delay",2,1⟩) ++
         [⟨"due","xbsIndex_r4/Mux",b+2,1⟩]),
       base.wires ++ (stages.flatMap (fun k =>
         [(tap k,1,reg k,1),("input_slot",1,reg k,2)]) ++
         (("bubble_count",1,"due",1) :: mux.map (fun k => (tap (d-k),1,"due",k+2)))),
       base.settings ++ (stages.flatMap (fun k => [(reg k,"latency","1"),(reg k,"en","on")]) ++
         [("due","inputs",toString (b+1)),("due","latency","0")])⟩ := by
  have hs (k : Nat) : historyName (k+1) = "count_" ++ toString (k+1) := by simp [history_name]
  simp only [shallowDrawing,join,historyDrawing,dueDrawing,hs,history_name]


/-- Bind the complete saved drawing, including every endpoint that the redraw
disconnects and the original input count of the free-running counter. -/
theorem template_nodes : sourceNodes =
  [⟨"din", "Inport", 0, 1⟩,
   ⟨"sync", "Inport", 0, 1⟩,
   ⟨"coeffs", "Inport", 0, 1⟩,
   ⟨"dvin", "Inport", 0, 1⟩,
   ⟨"Delay1", "xbsIndex_r4/Delay", 1, 1⟩,
   ⟨"Delay2", "xbsIndex_r4/Delay", 1, 1⟩,
   ⟨"Mult", "xbsIndex_r4/Mult", 2, 1⟩,
   ⟨"Mult1", "xbsIndex_r4/Mult", 2, 1⟩,
   ⟨"Single Port RAM", "xbsIndex_r4/Single Port RAM", 3, 1⟩,
   ⟨"Slice", "xbsIndex_r4/Slice", 1, 1⟩,
   ⟨"Slice1", "xbsIndex_r4/Slice", 1, 1⟩,
   ⟨"addr_ctr", "xbsIndex_r4/Counter", 0, 1⟩,
   ⟨"interpret_coeff", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"ri_to_c", "SubSystem", 2, 1⟩,
   ⟨"split_data", "SubSystem", 1, 2⟩,
   ⟨"sync_delay", "casper_library_delays/sync_delay", 1, 1⟩,
   ⟨"tapout_delay", "xbsIndex_r4/Delay", 1, 1⟩,
   ⟨"dout", "Outport", 1, 0⟩,
   ⟨"sync_out", "Outport", 1, 0⟩,
   ⟨"coeff_out", "Outport", 1, 0⟩,
   ⟨"dv_out", "Outport", 1, 0⟩,
   ⟨"taps_out", "Outport", 1, 0⟩] := rfl

theorem template_wires : sourceWires =
  [("coeffs", 1, "Slice1", 1),
   ("coeffs", 1, "Slice", 1),
   ("Mult", 1, "ri_to_c", 2),
   ("Mult1", 1, "ri_to_c", 1),
   ("split_data", 2, "Mult", 1),
   ("split_data", 1, "Mult1", 1),
   ("sync", 1, "sync_delay", 1),
   ("din", 1, "split_data", 1),
   ("din", 1, "Single Port RAM", 2),
   ("sync_delay", 1, "sync_out", 1),
   ("Slice1", 1, "Delay1", 1),
   ("Slice", 1, "interpret_coeff", 1),
   ("interpret_coeff", 1, "Mult1", 2),
   ("interpret_coeff", 1, "Mult", 2),
   ("addr_ctr", 1, "Single Port RAM", 1),
   ("Single Port RAM", 1, "dout", 1),
   ("ri_to_c", 1, "tapout_delay", 1),
   ("dvin", 1, "Single Port RAM", 3),
   ("dvin", 1, "Delay2", 1),
   ("Delay1", 1, "coeff_out", 1),
   ("Delay2", 1, "dv_out", 1),
   ("tapout_delay", 1, "taps_out", 1)] := rfl

def retainedNodes : List Node :=
  (sourceNodes.filter fun n => n.name != "sync_delay").map fun n =>
    if n.name = "addr_ctr" then {n with inputs := 1} else n

def retainedWires : List Wire :=
  sourceWires.filter fun (src,_,dst,_) =>
    src != "sync_delay" && dst != "sync_delay" && dst != "taps_out"

def generatedNodes (interior deep shallow : Bool) : List Node :=
  (retainedNodes) ++
    (if interior then [⟨"taps_in", "Inport", 0, 1⟩,
    ⟨"tapcat", "xbsIndex_r4/Concat", 2, 1⟩] else [⟨"sync_request", "xbsIndex_r4/Logical", 2, 1⟩,
    ⟨"sync_pending", "xbsIndex_r4/Delay", 2, 1⟩,
    ⟨"input_sync", "xbsIndex_r4/Logical", 2, 1⟩]) ++
    (if deep then [⟨"sync_history", "xbsIndex_r4/Delay", 2, 1⟩,
    ⟨"sync_read", "xbsIndex_r4/Logical", 2, 1⟩] else []) ++
    (if shallow then [⟨"shallow_sync", "SubSystem", 2, 1⟩] else [⟨"sync_ram_delay", "xbsIndex_r4/Delay", 1, 1⟩])

theorem generatedNodes_contract (interior deep shallow : Bool) :
    generatedNodes interior deep shallow =
    [⟨"din", "Inport", 0, 1⟩,
    ⟨"sync", "Inport", 0, 1⟩,
    ⟨"coeffs", "Inport", 0, 1⟩,
    ⟨"dvin", "Inport", 0, 1⟩,
    ⟨"Delay1", "xbsIndex_r4/Delay", 1, 1⟩,
    ⟨"Delay2", "xbsIndex_r4/Delay", 1, 1⟩,
    ⟨"Mult", "xbsIndex_r4/Mult", 2, 1⟩,
    ⟨"Mult1", "xbsIndex_r4/Mult", 2, 1⟩,
    ⟨"Single Port RAM", "xbsIndex_r4/Single Port RAM", 3, 1⟩,
    ⟨"Slice", "xbsIndex_r4/Slice", 1, 1⟩,
    ⟨"Slice1", "xbsIndex_r4/Slice", 1, 1⟩,
    ⟨"addr_ctr", "xbsIndex_r4/Counter", 1, 1⟩,
    ⟨"interpret_coeff", "xbsIndex_r4/Reinterpret", 1, 1⟩,
    ⟨"ri_to_c", "SubSystem", 2, 1⟩,
    ⟨"split_data", "SubSystem", 1, 2⟩,
    ⟨"tapout_delay", "xbsIndex_r4/Delay", 1, 1⟩,
    ⟨"dout", "Outport", 1, 0⟩,
    ⟨"sync_out", "Outport", 1, 0⟩,
    ⟨"coeff_out", "Outport", 1, 0⟩,
    ⟨"dv_out", "Outport", 1, 0⟩,
    ⟨"taps_out", "Outport", 1, 0⟩] ++
    (if interior then [⟨"taps_in", "Inport", 0, 1⟩,
    ⟨"tapcat", "xbsIndex_r4/Concat", 2, 1⟩] else [⟨"sync_request", "xbsIndex_r4/Logical", 2, 1⟩,
    ⟨"sync_pending", "xbsIndex_r4/Delay", 2, 1⟩,
    ⟨"input_sync", "xbsIndex_r4/Logical", 2, 1⟩]) ++
    (if deep then [⟨"sync_history", "xbsIndex_r4/Delay", 2, 1⟩,
    ⟨"sync_read", "xbsIndex_r4/Logical", 2, 1⟩] else []) ++
    (if shallow then [⟨"shallow_sync", "SubSystem", 2, 1⟩] else [⟨"sync_ram_delay", "xbsIndex_r4/Delay", 1, 1⟩]) := rfl

def generatedWires (interior deep shallow : Bool) : List Wire :=
  let marker := if interior then "sync" else "input_sync"
  (retainedWires ++ [("dvin",1,"addr_ctr",1)]) ++
    (if interior then [("tapout_delay", 1, "tapcat", 1),
    ("taps_in", 1, "tapcat", 2),
    ("tapcat", 1, "taps_out", 1)] else [("sync", 1, "sync_request", 1),
    ("sync_pending", 1, "sync_request", 2),
    ("sync_request", 1, "sync_pending", 1),
    ("dvin", 1, "sync_pending", 2),
    ("sync_request", 1, "input_sync", 1),
    ("dvin", 1, "input_sync", 2),
    ("tapout_delay", 1, "taps_out", 1)]) ++
    (if deep then [(marker, 1, "sync_history", 1),
    ("dvin", 1, "sync_history", 2),
    ("sync_history", 1, "sync_read", 1),
    ("dvin", 1, "sync_read", 2)] else []) ++
    (if shallow then [(marker, 1, "shallow_sync", 1),
    ("dvin", 1, "shallow_sync", 2),
    ("shallow_sync", 1, "sync_out", 1)] else [(if deep then "sync_read" else marker, 1, "sync_ram_delay", 1),
    ("sync_ram_delay", 1, "sync_out", 1)])

theorem generatedWires_contract (interior deep shallow : Bool) :
    generatedWires interior deep shallow =
    let marker := if interior then "sync" else "input_sync"
  ([("coeffs", 1, "Slice1", 1),
    ("coeffs", 1, "Slice", 1),
    ("Mult", 1, "ri_to_c", 2),
    ("Mult1", 1, "ri_to_c", 1),
    ("split_data", 2, "Mult", 1),
    ("split_data", 1, "Mult1", 1),
    ("din", 1, "split_data", 1),
    ("din", 1, "Single Port RAM", 2),
    ("Slice1", 1, "Delay1", 1),
    ("Slice", 1, "interpret_coeff", 1),
    ("interpret_coeff", 1, "Mult1", 2),
    ("interpret_coeff", 1, "Mult", 2),
    ("addr_ctr", 1, "Single Port RAM", 1),
    ("Single Port RAM", 1, "dout", 1),
    ("ri_to_c", 1, "tapout_delay", 1),
    ("dvin", 1, "Single Port RAM", 3),
    ("dvin", 1, "Delay2", 1),
    ("Delay1", 1, "coeff_out", 1),
    ("Delay2", 1, "dv_out", 1)] ++ [("dvin",1,"addr_ctr",1)]) ++
    (if interior then [("tapout_delay", 1, "tapcat", 1),
    ("taps_in", 1, "tapcat", 2),
    ("tapcat", 1, "taps_out", 1)] else [("sync", 1, "sync_request", 1),
    ("sync_pending", 1, "sync_request", 2),
    ("sync_request", 1, "sync_pending", 1),
    ("dvin", 1, "sync_pending", 2),
    ("sync_request", 1, "input_sync", 1),
    ("dvin", 1, "input_sync", 2),
    ("tapout_delay", 1, "taps_out", 1)]) ++
    (if deep then [(marker, 1, "sync_history", 1),
    ("dvin", 1, "sync_history", 2),
    ("sync_history", 1, "sync_read", 1),
    ("dvin", 1, "sync_read", 2)] else []) ++
    (if shallow then [(marker, 1, "shallow_sync", 1),
    ("dvin", 1, "shallow_sync", 2),
    ("shallow_sync", 1, "sync_out", 1)] else [(if deep then "sync_read" else marker, 1, "sync_ram_delay", 1),
    ("sync_ram_delay", 1, "sync_out", 1)]) := rfl

theorem template_settings : sourceSettings =
[("Delay1", "latency", "bram_latency"),
   ("Delay1", "en", "off"),
   ("Delay1", "rst", "off"),
   ("Delay2", "latency", "bram_latency"),
   ("Delay2", "en", "off"),
   ("Delay2", "rst", "off"),
   ("Mult", "precision", "Full"),
   ("Mult", "latency", "mult_latency"),
   ("Mult", "en", "off"),
   ("Mult", "use_behavioral_HDL", "on"),
   ("Mult", "use_embedded", "off"),
   ("Mult", "pipeline", "on"),
   ("Mult", "optimum_pipeline", "off"),
   ("Mult1", "precision", "Full"),
   ("Mult1", "latency", "mult_latency"),
   ("Mult1", "en", "off"),
   ("Mult1", "use_behavioral_HDL", "on"),
   ("Mult1", "use_embedded", "off"),
   ("Mult1", "pipeline", "on"),
   ("Mult1", "optimum_pipeline", "off"),
   ("Single Port RAM", "depth", "2^(pfb_bits - simul_bits)"),
   ("Single Port RAM", "initVector", "0"),
   ("Single Port RAM", "write_mode", "Read Before Write"),
   ("Single Port RAM", "rst", "off"),
   ("Single Port RAM", "init_reg", "0"),
   ("Single Port RAM", "en", "off"),
   ("Single Port RAM", "latency", "bram_latency"),
   ("Slice", "nbits", "coeff_bits"),
   ("Slice", "mode", "Lower Bit Location + Width"),
   ("Slice", "bit0", "0"),
   ("Slice", "base0", "LSB of Input"),
   ("Slice1", "mode", "Two Bit Locations"),
   ("Slice1", "bit1", "0"),
   ("Slice1", "base1", "MSB of Input"),
   ("Slice1", "bit0", "coeff_bits"),
   ("Slice1", "base0", "LSB of Input"),
   ("Slice1", "nbits", "coeff_bits * (total_taps - 1)"),
   ("addr_ctr", "cnt_type", "Free Running"),
   ("addr_ctr", "operation", "Up"),
   ("addr_ctr", "start_count", "0"),
   ("addr_ctr", "cnt_by_val", "1"),
   ("addr_ctr", "arith_type", "Unsigned"),
   ("addr_ctr", "n_bits", "pfb_bits - simul_bits"),
   ("addr_ctr", "bin_pt", "0"),
   ("addr_ctr", "load_pin", "off"),
   ("addr_ctr", "rst", "off"),
   ("addr_ctr", "en", "off"),
   ("interpret_coeff", "force_arith_type", "on"),
   ("interpret_coeff", "arith_type", "Signed  (2's comp)"),
   ("interpret_coeff", "force_bin_pt", "on"),
   ("interpret_coeff", "bin_pt", "coeff_bits - 1"),
   ("sync_delay", "DelayLen", "2^(pfb_bits - simul_bits)"),
   ("tapout_delay", "latency", "bram_latency * (total_taps - this_tap)"),
   ("tapout_delay", "en", "off"),
   ("tapout_delay", "rst", "off")] := rfl

def overrideSettings (r : RawConfig) : List Setting :=
  let k := (r.pfbBits - r.simulBits).toNat
  let d := 2^k
  let b := r.bramLatency.toNat
  [("addr_ctr","en","on"),("addr_ctr","n_bits",toString k),
   ("Single Port RAM","depth",toString d),
   ("Single Port RAM","latency",toString b),("Single Port RAM","en","off"),
   ("Delay1","latency",toString b),("Delay1","en","off"),
   ("Delay2","latency",toString b),("Delay2","en","off"),
   ("tapout_delay","latency",toString (b*(r.totalTaps-r.thisTap).toNat)),
   ("tapout_delay","en","off")] ++
  (if 1 < r.thisTap then [("taps_in", "Port", "5"),
    ("tapcat", "num_inputs", "2")] else [("sync_request", "logical_function", "OR"),
    ("sync_request", "inputs", "2"),
    ("sync_request", "latency", "0"),
    ("sync_pending", "latency", "1"),
    ("sync_pending", "rst", "on"),
    ("sync_pending", "en", "off"),
    ("input_sync", "logical_function", "AND"),
    ("input_sync", "inputs", "2"),
    ("input_sync", "latency", "0")]) ++
  (if b < d then [("sync_history", "latency", toString (d-b)),
    ("sync_history", "en", "on"),
    ("sync_read", "logical_function", "AND"),
    ("sync_read", "inputs", "2"),
    ("sync_read", "latency", "0")] else []) ++
  (if d < b then [] else [("sync_ram_delay","latency",toString b)]) ++
  [("split_data", "outputWidth", "data_in_bits"),
   ("split_data", "outputBinaryPt", if r.debugMode then "0" else "double(data_in_bits) - 1"),
   ("split_data", "outputArithmeticType", if r.debugMode then "0" else "1"),
   ("interpret_coeff", "arith_type", if r.debugMode then "Unsigned" else "Signed  (2's comp)"),
   ("interpret_coeff", "bin_pt", if r.debugMode then "0" else "double(coeff_bits) - 1"),
   ("Mult", "use_embedded", if r.useEmbedded then "on" else "off"),
   ("Mult", "use_behavioral_HDL", if r.useHDL then "on" else "off"),
   ("Mult1", "use_embedded", if r.useEmbedded then "on" else "off"),
   ("Mult1", "use_behavioral_HDL", if r.useHDL then "on" else "off")]

theorem overrideSettings_contract (r : RawConfig) :
    overrideSettings r =
    let k := (r.pfbBits - r.simulBits).toNat
  let d := 2^k
  let b := r.bramLatency.toNat
  [("addr_ctr","en","on"),("addr_ctr","n_bits",toString k),
   ("Single Port RAM","depth",toString d),
   ("Single Port RAM","latency",toString b),("Single Port RAM","en","off"),
   ("Delay1","latency",toString b),("Delay1","en","off"),
   ("Delay2","latency",toString b),("Delay2","en","off"),
   ("tapout_delay","latency",toString (b*(r.totalTaps-r.thisTap).toNat)),
   ("tapout_delay","en","off")] ++
  (if 1 < r.thisTap then [("taps_in", "Port", "5"),
    ("tapcat", "num_inputs", "2")] else [("sync_request", "logical_function", "OR"),
    ("sync_request", "inputs", "2"),
    ("sync_request", "latency", "0"),
    ("sync_pending", "latency", "1"),
    ("sync_pending", "rst", "on"),
    ("sync_pending", "en", "off"),
    ("input_sync", "logical_function", "AND"),
    ("input_sync", "inputs", "2"),
    ("input_sync", "latency", "0")]) ++
  (if b < d then [("sync_history", "latency", toString (d-b)),
    ("sync_history", "en", "on"),
    ("sync_read", "logical_function", "AND"),
    ("sync_read", "inputs", "2"),
    ("sync_read", "latency", "0")] else []) ++
  (if d < b then [] else [("sync_ram_delay","latency",toString b)]) ++
  [("split_data", "outputWidth", "data_in_bits"),
   ("split_data", "outputBinaryPt", if r.debugMode then "0" else "double(data_in_bits) - 1"),
   ("split_data", "outputArithmeticType", if r.debugMode then "0" else "1"),
   ("interpret_coeff", "arith_type", if r.debugMode then "Unsigned" else "Signed  (2's comp)"),
   ("interpret_coeff", "bin_pt", if r.debugMode then "0" else "double(coeff_bits) - 1"),
   ("Mult", "use_embedded", if r.useEmbedded then "on" else "off"),
   ("Mult", "use_behavioral_HDL", if r.useHDL then "on" else "off"),
   ("Mult1", "use_embedded", if r.useEmbedded then "on" else "off"),
   ("Mult1", "use_behavioral_HDL", if r.useHDL then "on" else "off")] := rfl

def inputPorts (interior : Bool) : List String :=
  ["din", "sync", "coeffs", "dvin"] ++ if interior then ["taps_in"] else []

def outputPorts : List String := ["dout", "sync_out", "coeff_out", "dv_out", "taps_out"]


structure Graph where
  raw : RawConfig
  nodes : List Node
  wires : List Wire
  settings : List Setting
  overrides : List Setting
  pair : Drawing
  split : Drawing
  shallow : Option Drawing
  deriving DecidableEq, Repr

/-- settings is the inherited layer, overrides is the ordered edit log.
The obsolete child and its parameter are absent from both layers. -/
def sourceGraph (r : RawConfig) : Graph :=
  let d := 2 ^ (r.pfbBits-r.simulBits).toNat
  let b := r.bramLatency.toNat
  let i := decide (1 < r.thisTap)
  ⟨r,generatedNodes i (decide (b < d)) (decide (d < b)),
   generatedWires i (decide (b < d)) (decide (d < b)),
   sourceSettings.filter (fun p => p.1 != "sync_delay"), overrideSettings r,
   pairDrawing,splitDrawing r.dataWidth.toNat r.debugMode,
   if d < b then some (shallowDrawing d b) else none⟩

theorem source_structure (c : Config) :
    sourceGraph c.raw =
    ⟨c.raw,generatedNodes c.interior (decide (c.bramLatency < c.capacity)) (decide (c.capacity < c.bramLatency)),
     generatedWires c.interior (decide (c.bramLatency < c.capacity)) (decide (c.capacity < c.bramLatency)),
     sourceSettings.filter (fun p => p.1 != "sync_delay"), overrideSettings c.raw,
     pairDrawing, splitDrawing c.dataWidth c.raw.debugMode,
     if c.capacity < c.bramLatency then some (shallowDrawing c.capacity c.bramLatency) else none⟩ := rfl

def wellRouted (g : Graph) : Bool :=
  g.wires.all fun (src, sp, dst, dp) =>
    g.nodes.any (fun n => n.name == src && 0 < sp && sp ≤ n.outputs) &&
    g.nodes.any (fun n => n.name == dst && 0 < dp && dp ≤ n.inputs)


theorem routed (c : Config) : wellRouted (sourceGraph c.raw) = true := by
  let test := fun (i d s : Bool) =>
    (generatedWires i d s).all fun (src,sp,dst,dp) =>
      (generatedNodes i d s).any (fun n => n.name == src && 0 < sp && sp ≤ n.outputs) &&
      (generatedNodes i d s).any (fun n => n.name == dst && 0 < dp && dp ≤ n.inputs)
  have all : ∀ i d s, test i d s = true := by decide +revert +kernel
  exact all c.interior (decide (c.bramLatency < c.capacity)) (decide (c.capacity < c.bramLatency))

theorem public_interface (interior : Bool) :
    inputPorts interior = ["din", "sync", "coeffs", "dvin"] ++
      (if interior then ["taps_in"] else []) ∧
    (inputPorts interior).length = (if interior then 5 else 4) ∧
    outputPorts = ["dout", "sync_out", "coeff_out", "dv_out", "taps_out"] ∧
    outputPorts.length = 5 := by cases interior <;> decide

theorem first_product_direct (d s : Bool) :
    ("tapout_delay", 1, "taps_out", 1) ∈ generatedWires false d s ∧
    ¬("taps_in", 1, "tapcat", 2) ∈ generatedWires false d s := by cases d <;> cases s <;> decide

theorem interior_product_high_prior_low (d s : Bool) :
    ("tapout_delay", 1, "tapcat", 1) ∈ generatedWires true d s ∧
    ("taps_in", 1, "tapcat", 2) ∈ generatedWires true d s ∧
    ("tapcat", 1, "taps_out", 1) ∈ generatedWires true d s ∧
    ¬("tapout_delay", 1, "taps_out", 1) ∈ generatedWires true d s := by cases d <;> cases s <;> decide


def compileGraph (g : Graph) : Option Config :=
  if g = sourceGraph g.raw then
    match resolve g.raw with
    | .ready c => some c
    | _ => none
  else none

theorem compile_source (c : Config) : compileGraph (sourceGraph c.raw) = some c := by
  have he : (sourceGraph c.raw).raw = c.raw := rfl
  unfold compileGraph
  rw [he,ite_eq_left rfl,resolve_ready]

theorem reject_any_edit (g : Graph) (h : g ≠ sourceGraph g.raw) :
    compileGraph g = none := by rw [compileGraph,ite_eq_right h]

theorem compile_source_error (r : RawConfig)
    (h : r.thisTap ≤ 0 ∨ r.totalTaps ≤ r.thisTap) :
    compileGraph (sourceGraph r) = none := by
  have he : (sourceGraph r).raw = r := rfl
  unfold compileGraph
  rw [he,ite_eq_left rfl,source_error_priority r h]

/-- Concrete primitive parameters supplied to the represented clock interpreter. -/
structure PrimitivePlan where
  addressWidth : Nat
  ramDepth : Nat
  ramLatency : Nat
  readBeforeWrite : Bool
  writeGate : String
  addressEnable : Bool
  resetPort : Bool
  dataSliceWidth : Nat
  realShift : Nat
  imagShift : Nat
  coefficientWidth : Nat
  coefficientTailWidth : Nat
  unsignedArithmetic : Bool
  dataBinPt : Nat
  coefficientBinPt : Nat
  productWidth : Nat
  productBinPt : Nat
  multiplierLatency : Nat
  multiplierEnable : Bool
  productAlignmentLatency : Nat
  coefficientLatency : Nat
  validLatency : Nat
  syncDepth : Nat
  priorTapsLatency : Nat
  deriving DecidableEq, Repr

def primitivePlan (c : Config) : PrimitivePlan :=
  { addressWidth := c.addressWidth
    ramDepth := c.capacity
    ramLatency := c.bramLatency
    readBeforeWrite := true
    writeGate := "dvin"
    addressEnable := true
    resetPort := false
    dataSliceWidth := c.dataWidth
    realShift := c.dinWidth - c.dataWidth
    imagShift := c.dinWidth - 2 * c.dataWidth
    coefficientWidth := c.coeffWidth
    coefficientTailWidth := c.coeffOutWidth
    unsignedArithmetic := c.raw.debugMode
    dataBinPt := if c.raw.debugMode then 0 else c.dataWidth - 1
    coefficientBinPt := if c.raw.debugMode then 0 else c.coeffWidth - 1
    productWidth := c.productWidth
    productBinPt := c.productBinPt
    multiplierLatency := c.multLatency
    multiplierEnable := false
    productAlignmentLatency := c.alignmentLatency
    coefficientLatency := c.bramLatency
    validLatency := c.bramLatency
    syncDepth := c.capacity
    priorTapsLatency := 0 }

theorem plan_fields (c : Config) :
    primitivePlan c = ⟨c.addressWidth,c.capacity,c.bramLatency,true,"dvin",true,false,
      c.dataWidth,c.dinWidth-c.dataWidth,c.dinWidth-2*c.dataWidth,c.coeffWidth,c.coeffOutWidth,
      c.raw.debugMode,if c.raw.debugMode then 0 else c.dataWidth-1,
      if c.raw.debugMode then 0 else c.coeffWidth-1,c.productWidth,c.productBinPt,c.multLatency,
      false,c.alignmentLatency,c.bramLatency,c.bramLatency,c.capacity,0⟩ := rfl

theorem primitive_plan_timing (c : Config) :
    (primitivePlan c).ramLatency = c.bramLatency ∧
    (primitivePlan c).coefficientLatency = c.bramLatency ∧
    (primitivePlan c).validLatency = c.bramLatency ∧
    (primitivePlan c).multiplierLatency + (primitivePlan c).productAlignmentLatency = c.latency ∧
    (primitivePlan c).syncDepth = c.capacity ∧
    (primitivePlan c).priorTapsLatency = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem primitive_plan_controls (c : Config) :
    (primitivePlan c).writeGate = "dvin" ∧
    (primitivePlan c).readBeforeWrite = true ∧
    (primitivePlan c).addressEnable = true ∧
    (primitivePlan c).resetPort = false ∧
    (primitivePlan c).multiplierEnable = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem primitive_plan_widths (c : Config) :
    (primitivePlan c).dataSliceWidth = c.dataWidth ∧
    (primitivePlan c).realShift + c.dataWidth = c.dinWidth ∧
    (primitivePlan c).imagShift + 2 * c.dataWidth = c.dinWidth ∧
    (primitivePlan c).coefficientTailWidth + c.coeffWidth = c.coeffBusWidth ∧
    (primitivePlan c).productWidth = c.dataWidth + c.coeffWidth := by
  have h := c.dimensions
  refine ⟨rfl, ?_, ?_, ?_, rfl⟩
  · change c.dinWidth - c.dataWidth + c.dataWidth = c.dinWidth
    omega
  · change c.dinWidth - 2 * c.dataWidth + 2 * c.dataWidth = c.dinWidth
    omega
  · change c.coeffBusWidth - c.coeffWidth + c.coeffWidth = c.coeffBusWidth
    omega

theorem ignored_flags_preserve_plan (c : Config) (h e a : Bool) (f : Int) :
    primitivePlan (c.withFlags h e a f) = primitivePlan c := rfl

theorem ignored_flags_preserve_topology (c : Config) (h e a : Bool) (f : Int) :
    (sourceGraph (c.withFlags h e a f).raw).nodes = (sourceGraph c.raw).nodes ∧
    (sourceGraph (c.withFlags h e a f).raw).wires = (sourceGraph c.raw).wires := by
  exact ⟨rfl, rfl⟩

/-! The following metadata belongs to the represented primitive interpretation.
The saved full-precision multiplier fields select operand-inferred widths and scales;
its inactive manual `n_bits`, `bin_pt`, quantization and overflow fields do not override
these formats. Equality with a particular System Generator type-inference execution
remains an external correspondence boundary. -/
namespace Metadata

structure WordFormat where
  width : Nat
  signed : Bool
  binaryPoint : Nat
  deriving DecidableEq, Repr

/-- Type override on each high-to-low input slice, not on the original din bus. -/
def dataInterpretation (c : Config) : WordFormat :=
  ⟨c.dataWidth, !c.raw.debugMode, if c.raw.debugMode then 0 else c.dataWidth - 1⟩

def coefficientInterpretation (c : Config) : WordFormat :=
  ⟨c.coeffWidth, !c.raw.debugMode, if c.raw.debugMode then 0 else c.coeffWidth - 1⟩

/-- Full precision supplies exact bit growth and sums operand binary points. -/
def multiplier (c : Config) : WordFormat :=
  ⟨c.productWidth, !c.raw.debugMode,
    (dataInterpretation c).binaryPoint + (coefficientInterpretation c).binaryPoint⟩

/-- ri_to_c explicitly changes both product tags without changing their bits. -/
def reinterpretAsBits (f : WordFormat) : WordFormat := ⟨f.width, false, 0⟩

/-- Bit concatenation yields an unsigned integer independently of both input tags. -/
def concatenate (high low : WordFormat) : WordFormat :=
  ⟨high.width + low.width, false, 0⟩

def packedProduct (c : Config) : WordFormat :=
  concatenate (reinterpretAsBits (multiplier c)) (reinterpretAsBits (multiplier c))

/-- The incoming taps' signedness and scale need not be invented or restricted. -/
def tapsOutput (c : Config) (priorSigned : Bool) (priorBinaryPoint : Nat) : WordFormat :=
  concatenate (packedProduct c) ⟨c.tapsWidth, priorSigned, priorBinaryPoint⟩

def coefficientOutput (c : Config) : WordFormat := ⟨c.coeffOutWidth, false, 0⟩

/-- The RAM does not reinterpret din. Its otherwise unspecified input type is preserved. -/
def ramOutput (input : WordFormat) : WordFormat := input

theorem multiplier_format (c : Config) :
    (multiplier c).width = c.dataWidth + c.coeffWidth ∧
    (multiplier c).signed = !c.raw.debugMode ∧
    (multiplier c).binaryPoint = c.productBinPt := by
  cases h : c.raw.debugMode <;>
    simp [multiplier, dataInterpretation, coefficientInterpretation,
      Config.productWidth, Config.productBinPt, h]

theorem multiplier_scale_exact (c : Config) :
    ((multiplier c).binaryPoint : Int) =
      if c.raw.debugMode then 0 else c.raw.dataWidth + c.raw.coeffWidth - 2 := by
  rw [(multiplier_format c).2.2]
  exact c.product_scale

theorem reinterpret_format (f : WordFormat) :
    (reinterpretAsBits f).width = f.width ∧
    (reinterpretAsBits f).signed = false ∧
    (reinterpretAsBits f).binaryPoint = 0 := ⟨rfl, rfl, rfl⟩

theorem concat_format (high low : WordFormat) :
    (concatenate high low).width = high.width + low.width ∧
    (concatenate high low).signed = false ∧
    (concatenate high low).binaryPoint = 0 := ⟨rfl, rfl, rfl⟩

theorem packed_product_format (c : Config) :
    (packedProduct c).width = 2 * c.productWidth ∧
    (packedProduct c).signed = false ∧
    (packedProduct c).binaryPoint = 0 := by
  constructor
  · change c.productWidth + c.productWidth = 2 * c.productWidth
    omega
  · exact ⟨rfl, rfl⟩

theorem public_taps_format (c : Config) (signed : Bool) (bp : Nat) :
    (tapsOutput c signed bp).width = c.tapsOutWidth ∧
    (tapsOutput c signed bp).signed = false ∧
    (tapsOutput c signed bp).binaryPoint = 0 := by
  constructor
  · change (c.productWidth + c.productWidth) + c.tapsWidth =
      2 * c.productWidth + c.tapsWidth
    omega
  · exact ⟨rfl, rfl⟩

theorem prior_metadata_irrelevant (c : Config) (s₁ s₂ : Bool) (b₁ b₂ : Nat) :
    tapsOutput c s₁ b₁ = tapsOutput c s₂ b₂ := rfl

theorem first_tap_format (c : Config) (h : c.interior = false) (s : Bool) (b : Nat) :
    tapsOutput c s b = packedProduct c := by
  simp [tapsOutput, concatenate, packedProduct, reinterpretAsBits,
    multiplier, Config.tapsWidth, h]

theorem public_coefficient_format (c : Config) :
    (coefficientOutput c).width = c.coeffBusWidth - c.coeffWidth ∧
    (coefficientOutput c).signed = false ∧
    (coefficientOutput c).binaryPoint = 0 := ⟨rfl, rfl, rfl⟩

theorem ram_preserves_arbitrary_format (input : WordFormat) : ramOutput input = input := rfl

end Metadata

end CasperLean.TapAsync
