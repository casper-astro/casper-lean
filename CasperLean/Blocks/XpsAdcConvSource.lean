import CasperLean.Blocks.XpsAdcConvContract

namespace CasperLean.XpsAdcConv

/- The source checker regenerates the TSV and checks its exact line-table
   projection against immutable XML. That projection is an external source-check
   boundary. Lean checks the complete byte payload and parses the reviewed
   short rows into the exact interpreter routing. -/
def sourceGraphSnapshot : String :=
  include_str "../../certificates/sources/xps_adc_conv/graph.tsv"

def sourceGraphExpected : String := "catalog\txps_library/ADCs/conv\nparameter\tbit_width\t8\nnode\t258:259:260\tIn1\tInport\nnode\t258:259:261\tConcat\thdlBasic/Concat\nsetting\t258:259:261\tnum_inputs\t2\nnode\t258:259:262\tInverter\thdlBasic/Inverter\nsetting\t258:259:262\ten\toff\nsetting\t258:259:262\tlatency\t0\nnode\t258:259:263\tReinterpret\thdlBasic/Reinterpret\nsetting\t258:259:263\tforce_arith_type\ton\nsetting\t258:259:263\tarith_type\tSigned  (2's comp)\nsetting\t258:259:263\tforce_bin_pt\ton\nsetting\t258:259:263\tbin_pt\tbit_width-1\nnode\t258:259:264\tSlice\thdlBasic/Slice\nsetting\t258:259:264\tnbits\t1\nsetting\t258:259:264\tboolean_output\toff\nsetting\t258:259:264\tmode\tUpper Bit Location + Width\nsetting\t258:259:264\tbit1\t0\nsetting\t258:259:264\tbase1\tMSB of Input\nsetting\t258:259:264\tbit0\t0\nsetting\t258:259:264\tbase0\tLSB of Input\nnode\t258:259:265\tSlice1\thdlBasic/Slice\nsetting\t258:259:265\tnbits\tbit_width-1\nsetting\t258:259:265\tboolean_output\toff\nsetting\t258:259:265\tmode\tLower Bit Location + Width\nsetting\t258:259:265\tbit1\t0\nsetting\t258:259:265\tbase1\tMSB of Input\nsetting\t258:259:265\tbit0\t0\nsetting\t258:259:265\tbase0\tLSB of Input\nnode\t258:259:266\tOut1\tOutport\nwire\t258:259:260#out:1\t258:259:264#in:1\nwire\t258:259:260#out:1\t258:259:265#in:1\nwire\t258:259:261#out:1\t258:259:263#in:1\nwire\t258:259:262#out:1\t258:259:261#in:1\nwire\t258:259:263#out:1\t258:259:266#in:1\nwire\t258:259:264#out:1\t258:259:262#in:1\nwire\t258:259:265#out:1\t258:259:261#in:2\n"

def nodeSID : Node → String
  | .input => "258:259:260"
  | .concat => "258:259:261"
  | .inverter => "258:259:262"
  | .reinterpret => "258:259:263"
  | .sliceHi => "258:259:264"
  | .sliceLo => "258:259:265"
  | .output => "258:259:266"

def splitChars (separator : Char) : List Char → List (List Char)
  | [] => [[]]
  | ch :: tail =>
    if ch = separator then [] :: splitChars separator tail
    else match splitChars separator tail with
      | [] => [[ch]]
      | head :: rows => (ch :: head) :: rows

def splitFields (separator : Char) (text : String) : List String :=
  (splitChars separator text.toList).map String.ofList

def sourceGraphRows : List String :=
  ["catalog\txps_library/ADCs/conv",
   "parameter\tbit_width\t8",
   "node\t258:259:260\tIn1\tInport",
   "node\t258:259:261\tConcat\thdlBasic/Concat",
   "setting\t258:259:261\tnum_inputs\t2",
   "node\t258:259:262\tInverter\thdlBasic/Inverter",
   "setting\t258:259:262\ten\toff",
   "setting\t258:259:262\tlatency\t0",
   "node\t258:259:263\tReinterpret\thdlBasic/Reinterpret",
   "setting\t258:259:263\tforce_arith_type\ton",
   "setting\t258:259:263\tarith_type\tSigned  (2's comp)",
   "setting\t258:259:263\tforce_bin_pt\ton",
   "setting\t258:259:263\tbin_pt\tbit_width-1",
   "node\t258:259:264\tSlice\thdlBasic/Slice",
   "setting\t258:259:264\tnbits\t1",
   "setting\t258:259:264\tboolean_output\toff",
   "setting\t258:259:264\tmode\tUpper Bit Location + Width",
   "setting\t258:259:264\tbit1\t0",
   "setting\t258:259:264\tbase1\tMSB of Input",
   "setting\t258:259:264\tbit0\t0",
   "setting\t258:259:264\tbase0\tLSB of Input",
   "node\t258:259:265\tSlice1\thdlBasic/Slice",
   "setting\t258:259:265\tnbits\tbit_width-1",
   "setting\t258:259:265\tboolean_output\toff",
   "setting\t258:259:265\tmode\tLower Bit Location + Width",
   "setting\t258:259:265\tbit1\t0",
   "setting\t258:259:265\tbase1\tMSB of Input",
   "setting\t258:259:265\tbit0\t0",
   "setting\t258:259:265\tbase0\tLSB of Input",
   "node\t258:259:266\tOut1\tOutport",
   "wire\t258:259:260#out:1\t258:259:264#in:1",
   "wire\t258:259:260#out:1\t258:259:265#in:1",
   "wire\t258:259:261#out:1\t258:259:263#in:1",
   "wire\t258:259:262#out:1\t258:259:261#in:1",
   "wire\t258:259:263#out:1\t258:259:266#in:1",
   "wire\t258:259:264#out:1\t258:259:262#in:1",
   "wire\t258:259:265#out:1\t258:259:261#in:2"]

def sourceGraphRendered : String := String.intercalate "\n" sourceGraphRows ++ "\n"

def sourceWireRows : List (String × String) :=
  sourceGraphRows.filterMap fun line =>
    match splitFields '\t' line with
    | ["wire", fromPort, toPort] => some (fromPort, toPort)
    | _ => none

def reviewedDestinations : List (Node × Nat) :=
  [(.sliceHi, 1), (.sliceLo, 1), (.reinterpret, 1), (.concat, 1),
    (.output, 1), (.inverter, 1), (.concat, 2)]

def modelWireRows : List (String × String) :=
  reviewedDestinations.filterMap fun destination =>
    (source destination.1 destination.2).map fun previous =>
      (nodeSID previous ++ "#out:1",
        nodeSID destination.1 ++ "#in:" ++ toString destination.2)

theorem source_snapshot_exact : sourceGraphSnapshot = sourceGraphExpected := by
  rfl

theorem source_wiring_correspondence : sourceWireRows = modelWireRows := by
  decide +kernel

theorem source_graph_correspondence (c : Config) (u : Input c) :
    sourceGraphSnapshot = sourceGraphExpected ∧
    sourceWireRows = modelWireRows ∧
    run c u = reinterpret c.outputPred
      (concat (invert1 (msb (inputWord c u)))
        (lowSlice c.outputPred (inputWord c u))) := by
  exact ⟨source_snapshot_exact, source_wiring_correspondence, run_eq_composed c u⟩

end CasperLean.XpsAdcConv
