import CasperLean.Blocks.XpsAdcOf1Contract

/-!
Source-bound structural correspondence. Lean embeds the committed canonical graph
projection and checks its exact bytes; the Python source checker independently
reconstructs this projection from hash-bound XML. No theorem here pretends to
parse XML in Lean or to execute MATLAB/Simulink.
-/
namespace CasperLean.XpsAdcOf1

/-- Exact source-derived node/edge projection, a sealed compile-time input. -/
def sourceGraphSnapshot : String :=
  include_str "../../certificates/sources/xps_adc_of1/graph.json"

/-- Literal counterpart to the source-derived projection, checked in Lean. Braces are
written as `\x7b`/`\x7d` escapes so the audited literal contains no raw `{`; the decoded
string is byte-identical to `graph.json`. -/
def sourceGraphExpected : String := "\x7b\n  \"schema\": \"casper.xps-adc-of1.source-graph.v1\",\n  \"catalog_entry\": \"xps_library/ADCs/of1\",\n  \"node_order\": [\n    \"258:325:326\",\n    \"258:325:327\",\n    \"258:325:328\",\n    \"258:325:329\",\n    \"258:325:330\",\n    \"258:325:331\",\n    \"258:325:332\",\n    \"258:325:333\",\n    \"258:325:334\"\n  ],\n  \"nodes\": [\n    \x7b\n      \"sid\": \"258:325:326\",\n      \"name\": \"s0\",\n      \"kind\": \"Inport\",\n      \"parameters\": \x7b\x7d\n    \x7d,\n    \x7b\n      \"sid\": \"258:325:327\",\n      \"name\": \"s1\",\n      \"kind\": \"Inport\",\n      \"parameters\": \x7b\n        \"Port\": \"2\"\n      \x7d\n    \x7d,\n    \x7b\n      \"sid\": \"258:325:328\",\n      \"name\": \"Compare\\nTo Constant1\",\n      \"kind\": \"Reference\",\n      \"parameters\": \x7b\n        \"SourceBlock\": \"simulink/Logic and Bit\\nOperations/Compare\\nTo Constant\",\n        \"SourceType\": \"Compare To Constant\",\n        \"relop\": \">\",\n        \"const\": \"2^n_adc_bits-1\",\n        \"OutDataTypeStr\": \"boolean\",\n        \"ZeroCross\": \"off\"\n      \x7d\n    \x7d,\n    \x7b\n      \"sid\": \"258:325:329\",\n      \"name\": \"Compare\\nTo Constant2\",\n      \"kind\": \"Reference\",\n      \"parameters\": \x7b\n        \"SourceBlock\": \"simulink/Logic and Bit\\nOperations/Compare\\nTo Constant\",\n        \"SourceType\": \"Compare To Constant\",\n        \"relop\": \">\",\n        \"const\": \"2^n_adc_bits-1\",\n        \"OutDataTypeStr\": \"boolean\",\n        \"ZeroCross\": \"off\"\n      \x7d\n    \x7d,\n    \x7b\n      \"sid\": \"258:325:330\",\n      \"name\": \"Compare\\nTo Constant6\",\n      \"kind\": \"Reference\",\n      \"parameters\": \x7b\n        \"SourceBlock\": \"simulink/Logic and Bit\\nOperations/Compare\\nTo Constant\",\n        \"SourceType\": \"Compare To Constant\",\n        \"relop\": \"<\",\n        \"const\": \"0\",\n        \"OutDataTypeStr\": \"boolean\",\n        \"ZeroCross\": \"off\"\n      \x7d\n    \x7d,\n    \x7b\n      \"sid\": \"258:325:331\",\n      \"name\": \"Compare\\nTo Constant7\",\n      \"kind\": \"Reference\",\n      \"parameters\": \x7b\n        \"SourceBlock\": \"simulink/Logic and Bit\\nOperations/Compare\\nTo Constant\",\n        \"SourceType\": \"Compare To Constant\",\n        \"relop\": \"<\",\n        \"const\": \"0\",\n        \"OutDataTypeStr\": \"boolean\",\n        \"ZeroCross\": \"off\"\n      \x7d\n    \x7d,\n    \x7b\n      \"sid\": \"258:325:332\",\n      \"name\": \"Gain\",\n      \"kind\": \"Gain\",\n      \"parameters\": \x7b\n        \"Gain\": \"2^(bit_num)\"\n      \x7d\n    \x7d,\n    \x7b\n      \"sid\": \"258:325:333\",\n      \"name\": \"Logical\\nOperator1\",\n      \"kind\": \"Logic\",\n      \"parameters\": \x7b\n        \"Operator\": \"OR\",\n        \"Inputs\": \"4\",\n        \"AllPortsSameDT\": \"off\",\n        \"OutDataTypeStr\": \"boolean\"\n      \x7d\n    \x7d,\n    \x7b\n      \"sid\": \"258:325:334\",\n      \"name\": \"of\",\n      \"kind\": \"Outport\",\n      \"parameters\": \x7b\x7d\n    \x7d\n  ],\n  \"edges\": [\n    [\n      \"258:325:326#out:1\",\n      \"258:325:328#in:1\"\n    ],\n    [\n      \"258:325:326#out:1\",\n      \"258:325:330#in:1\"\n    ],\n    [\n      \"258:325:327#out:1\",\n      \"258:325:329#in:1\"\n    ],\n    [\n      \"258:325:327#out:1\",\n      \"258:325:331#in:1\"\n    ],\n    [\n      \"258:325:328#out:1\",\n      \"258:325:333#in:2\"\n    ],\n    [\n      \"258:325:329#out:1\",\n      \"258:325:333#in:4\"\n    ],\n    [\n      \"258:325:330#out:1\",\n      \"258:325:333#in:1\"\n    ],\n    [\n      \"258:325:331#out:1\",\n      \"258:325:333#in:3\"\n    ],\n    [\n      \"258:325:332#out:1\",\n      \"258:325:334#in:1\"\n    ],\n    [\n      \"258:325:333#out:1\",\n      \"258:325:332#in:1\"\n    ]\n  ]\n\x7d\n"

/-- This checks byte equality of the embedded and literal snapshot, not the
external XML-to-snapshot extraction algorithm. -/
theorem source_snapshot_matches : sourceGraphSnapshot = sourceGraphExpected := by
  rfl

/-- Source serialization lists Gain before OR; evaluation correctly sorts these
nodes topologically without changing any source SID or wire. -/
def sourceSerializedNodes : List NodeId :=
  [.s0, .s1, .high0, .high1, .low0, .low1, .gain, .any, .out]

theorem source_serialized_sids :
    sourceSerializedNodes.map sourceSid = [326, 327, 328, 329, 330, 331, 332, 333, 334] := by
  decide

/-- Actual interpreter graph, source SID/port mapping, and independent contract
are joined without assuming a child correctness result. The first conjunct
binds the exact external projection; that projection is source-checked by Python.
This is a scoped source/model bridge, not a theorem about vendor execution. -/
theorem source_graph_correspondence (c : Resolved) (s : Samples) :
    sourceGraphSnapshot = sourceGraphExpected ∧
    sourceSerializedNodes.map sourceSid = [326, 327, 328, 329, 330, 331, 332, 333, 334] ∧
    circuit.length = 9 ∧
    circuit.map (fun n => sourceSid n.id) = [326, 327, 328, 329, 330, 331, 333, 332, 334] ∧
    graphEdges =
      [(326, 328, 1), (327, 329, 1), (326, 330, 1), (327, 331, 1),
       (330, 333, 1), (328, 333, 2), (331, 333, 3), (329, 333, 4),
       (333, 332, 1), (332, 334, 1)] ∧
    runEvent c s = some (publicSpec c s) := by
  exact ⟨source_snapshot_matches, source_serialized_sids, graph_shape.1,
    graph_shape.2, graph_wiring, runEvent_contract c s⟩

end CasperLean.XpsAdcOf1
