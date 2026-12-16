import Std

/-!
Source structure for casper_library_multipliers/cmult_4bit_sl* (SID 147).
The independently checked source snapshots are pinned by the family provenance.
The executable model uses these input-routing functions, not separate wiring.
Stored manual precision fields are evidence about the source; their inactivity
under Full precision remains a vendor type-propagation correspondence boundary.
-/
namespace Casper.Cmult4bitSlConj

inductive InputPort where
  | a | b | c | d
  deriving DecidableEq

inductive ProductPort where
  | ac | ad | bc | bd
  deriving DecidableEq

inductive OutputPort where
  | real | imag
  deriving DecidableEq

def mulInputs : ProductPort → InputPort × InputPort
  | .ac => (.a, .c)
  | .ad => (.a, .d)
  | .bc => (.b, .c)
  | .bd => (.b, .d)

def addInputs : OutputPort → ProductPort × ProductPort
  | .real => (.ac, .bd)
  | .imag => (.bc, .ad)

def isSubtraction : OutputPort → Bool
  | .real => false
  | .imag => true

def inputPortNumber : InputPort → Nat
  | .a => 1 | .b => 2 | .c => 3 | .d => 4

def outputPortNumber : OutputPort → Nat
  | .real => 1 | .imag => 2

def inputSID : InputPort → Nat
  | .a => 261 | .b => 262 | .c => 263 | .d => 264

def productSID : ProductPort → Nat
  | .ac => 265 | .ad => 266 | .bc => 267 | .bd => 268

def sumSID : OutputPort → Nat
  | .real => 270 | .imag => 269

def outputSID : OutputPort → Nat
  | .real => 271 | .imag => 272

structure SourceBlock where
  sid : Nat
  name : String
  kind : String
  deriving DecidableEq

def sourceBlocks : List SourceBlock :=
  [⟨261, "a", "Inport"⟩, ⟨262, "b", "Inport"⟩,
   ⟨263, "c", "Inport"⟩, ⟨264, "d", "Inport"⟩,
   ⟨265, "ac", "xbsIndex_r4/Mult"⟩, ⟨266, "ad", "xbsIndex_r4/Mult"⟩,
   ⟨267, "bc", "xbsIndex_r4/Mult"⟩, ⟨268, "bd", "xbsIndex_r4/Mult"⟩,
   ⟨269, "imag_sum", "xbsIndex_r4/AddSub"⟩, ⟨270, "real_sum", "xbsIndex_r4/AddSub"⟩,
   ⟨271, "real", "Outport"⟩, ⟨272, "imag", "Outport"⟩]

structure SourceWire where
  src : Nat
  srcPort : Nat
  dst : Nat
  dstPort : Nat
  deriving DecidableEq

/-- Exact 14 archived edges, ordered by destination SID and input number. -/
def sourceWires : List SourceWire :=
  [⟨261, 1, 265, 1⟩, ⟨263, 1, 265, 2⟩,
   ⟨261, 1, 266, 1⟩, ⟨264, 1, 266, 2⟩,
   ⟨262, 1, 267, 1⟩, ⟨263, 1, 267, 2⟩,
   ⟨262, 1, 268, 1⟩, ⟨264, 1, 268, 2⟩,
   ⟨267, 1, 269, 1⟩, ⟨266, 1, 269, 2⟩,
   ⟨265, 1, 270, 1⟩, ⟨268, 1, 270, 2⟩,
   ⟨270, 1, 271, 1⟩, ⟨269, 1, 272, 1⟩]

def productWires (p : ProductPort) : List SourceWire :=
  [⟨inputSID (mulInputs p).1, 1, productSID p, 1⟩,
   ⟨inputSID (mulInputs p).2, 1, productSID p, 2⟩]

def sumWires (p : OutputPort) : List SourceWire :=
  [⟨productSID (addInputs p).1, 1, sumSID p, 1⟩,
   ⟨productSID (addInputs p).2, 1, sumSID p, 2⟩]

def routedWires : List SourceWire :=
  productWires .ac ++ productWires .ad ++ productWires .bc ++ productWires .bd ++
  sumWires .imag ++ sumWires .real ++
  [⟨sumSID .real, 1, outputSID .real, 1⟩, ⟨sumSID .imag, 1, outputSID .imag, 1⟩]

/-- Exact mask defaults; there is no initializer fallback. -/
def maskDefaults : List (String × Int) := [("mult_latency", 1), ("add_latency", 0)]

/-- All behavior and implementation settings stored on each of the four Mult children. -/
def multiplierSettings : List (String × String) :=
  [("precision", "Full"), ("arith_type", "Signed  (2's comp)"),
   ("n_bits", "7"), ("bin_pt", "6"), ("quantization", "Truncate"),
   ("overflow", "Wrap"), ("en", "off"), ("latency", "mult_latency"),
   ("use_behavioral_HDL", "off"), ("opt", "Speed"), ("use_embedded", "off"),
   ("optimum_pipeline", "off"), ("pipeline", "off"), ("dbl_ovrd", "off"),
   ("xl_use_area", "off"), ("use_rpm", "on"),
   ("placement_style", "Rectangular shape"), ("has_advanced_control", "0")]

/-- Full precision is explicit even though inactive manual fields say Unsigned/8/2. -/
def adderSettings (p : OutputPort) : List (String × String) :=
  ("mode", if isSubtraction p then "Subtraction" else "Addition") ::
  [("use_carryin", "off"), ("use_carryout", "off"), ("en", "off"),
   ("latency", "add_latency"), ("precision", "Full"), ("arith_type", "Unsigned"),
   ("n_bits", "8"), ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
   ("use_behavioral_HDL", "on"), ("hw_selection", "Fabric"), ("pipelined", "off"),
   ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
   ("has_advanced_control", "0")]

def publicControlPorts : List String := []

def publicSidebandPorts : List String := []

theorem input_ports_exhaustive (p : InputPort) :
    p = .a ∨ p = .b ∨ p = .c ∨ p = .d := by
  cases p <;> simp

theorem product_ports_exhaustive (p : ProductPort) :
    p = .ac ∨ p = .ad ∨ p = .bc ∨ p = .bd := by
  cases p <;> simp

theorem output_ports_exhaustive (p : OutputPort) : p = .real ∨ p = .imag := by
  cases p <;> simp

theorem source_block_count : sourceBlocks.length = 12 := by decide

theorem source_block_identity : sourceBlocks.map SourceBlock.sid =
    [261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272] := by decide

theorem source_edge_count : sourceWires.length = 14 := by decide

/-- Executed routing agrees with every archived edge, including subtraction order. -/
theorem routing_matches_source : routedWires = sourceWires := by decide

theorem source_product_routes :
    mulInputs .ac = (.a, .c) ∧ mulInputs .ad = (.a, .d) ∧
    mulInputs .bc = (.b, .c) ∧ mulInputs .bd = (.b, .d) := by decide

theorem source_output_routes :
    addInputs .real = (.ac, .bd) ∧ addInputs .imag = (.bc, .ad) ∧
    isSubtraction .real = false ∧ isSubtraction .imag = true := by decide

theorem source_port_order :
    inputPortNumber .a = 1 ∧ inputPortNumber .b = 2 ∧
    inputPortNumber .c = 3 ∧ inputPortNumber .d = 4 ∧
    outputPortNumber .real = 1 ∧ outputPortNumber .imag = 2 := by decide

theorem source_mask_defaults : maskDefaults = [("mult_latency", 1), ("add_latency", 0)] := by
  rfl

theorem source_controls_absent : publicControlPorts = [] ∧ publicSidebandPorts = [] := by
  exact ⟨rfl, rfl⟩

theorem multiplier_full_precision : ("precision", "Full") ∈ multiplierSettings := by decide

theorem adder_full_precision (p : OutputPort) : ("precision", "Full") ∈ adderSettings p := by
  cases p <;> decide

theorem source_children_unconditionally_enabled (p : OutputPort) :
    ("en", "off") ∈ multiplierSettings ∧ ("en", "off") ∈ adderSettings p := by
  cases p <;> decide

end Casper.Cmult4bitSlConj
