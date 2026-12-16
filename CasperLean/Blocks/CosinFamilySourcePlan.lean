import CasperLean.Blocks.CosinFamilyAddress

/-!
The operational routing/latency plan extracted from `cosin_init.m` at the pinned
source revision. It is independent of the family execution and public-specification
definitions. The interpreter consumes these plan fields; they are not an unused
node inventory. Empty template configurations expose no ports, so their retained
stage descriptors are dormant.
-/

namespace Casper.Blocks.CosinFamily

structure CircuitPlan where
  addressDelay : Nat
  memoryDelay : Nat
  conversionDelay : Nat
  inversionDelay : Nat
  packed : Bool
  dataLane0 : Bool
  dataLane1 : Bool
  signLane0 : Bool
  signLane1 : Bool
  inputs : List Nat
  outputs : List Nat
  /-- Physical memory word width; a packed ROM word contains both fixed lanes. -/
  memoryWidth : Nat
  outputWidth : Nat
  deriving DecidableEq, Repr

/-- Only a fixed, shared-theta pair of at most 32 bits per lane shares a word. -/
def sourcePlan (c : Config) : CircuitPlan :=
  let g := derive c
  let floating := c.format ≠ .fixed
  let exponentBits := if c.format = .custom then c.expWidth else 8
  let precision := if c.format = .custom then c.fracWidth else 24
  { addressDelay := c.addLatency + c.muxLatency + c.convLatency,
    memoryDelay := c.bramLatency,
    conversionDelay := if floating then c.convLatency else 0,
    inversionDelay := c.negLatency + c.muxLatency,
    packed := g.packed,
    dataLane0 := false,
    dataLane1 := !paired c,
    signLane0 := false,
    signLane1 := true,
    inputs := if c.tableBits = 0 then [] else
      [1] ++ (if c.indepTheta then [2] else []) ++
        (if c.misc then [if c.indepTheta then 3 else 2] else []),
    outputs := if c.tableBits = 0 then [] else
      [1] ++ (if c.hasSecond then [2] else []) ++
        (if c.misc then [if c.hasSecond then 3 else 2] else []),
    memoryWidth := if paired c then 2 * c.width else
      if floating then exponentBits + precision else c.width,
    outputWidth := if floating then exponentBits + precision else c.width }

theorem sourcePlan_routes (c : Config) :
    (sourcePlan c).packed = (derive c).packed ∧
    (sourcePlan c).dataLane0 = false ∧
    (sourcePlan c).dataLane1 = (!paired c) ∧
    (sourcePlan c).signLane0 = false ∧ (sourcePlan c).signLane1 = true ∧
    (sourcePlan c).memoryWidth = (if paired c then 2 * c.width else (sourcePlan c).outputWidth) := by
  simp [sourcePlan]

theorem sourcePlan_dataLane (c : Config) (lane : Bool) :
    (if lane then (sourcePlan c).dataLane1 else (sourcePlan c).dataLane0) =
      (if paired c then false else lane) := by
  cases lane <;> cases h : paired c <;> simp [sourcePlan, h]

theorem sourcePlan_signLane (c : Config) (lane : Bool) :
    (if lane then (sourcePlan c).signLane1 else (sourcePlan c).signLane0) = lane := by
  cases lane <;> rfl

theorem sourcePlan_latencies (c : Config) :
    (sourcePlan c).addressDelay = addressLatency c ∧
    (sourcePlan c).memoryDelay = c.bramLatency ∧
    (sourcePlan c).conversionDelay = outputConvertLatency c ∧
    (sourcePlan c).inversionDelay = finalLatency c ∧
    (sourcePlan c).addressDelay + (sourcePlan c).memoryDelay +
        (sourcePlan c).conversionDelay + (sourcePlan c).inversionDelay = totalLatency c := by
  by_cases h : c.format = .fixed <;>
    simp [sourcePlan, addressLatency, outputConvertLatency, finalLatency, totalLatency, h]

theorem sourcePlan_ports (c : Config) :
    (sourcePlan c).inputs = (if c.tableBits = 0 then [] else
      [1] ++ (if c.indepTheta then [2] else []) ++
        (if c.misc then [if c.indepTheta then 3 else 2] else [])) ∧
    (sourcePlan c).outputs = (if c.tableBits = 0 then [] else
      [1] ++ (if c.hasSecond then [2] else []) ++
        (if c.misc then [if c.hasSecond then 3 else 2] else [])) := by
  simp [sourcePlan]

theorem sourcePlan_port_uniqueness (c : Config) :
    (sourcePlan c).inputs.Nodup ∧ (sourcePlan c).outputs.Nodup := by
  by_cases ht : c.tableBits = 0 <;>
    cases hi : c.indepTheta <;> cases hm : c.misc <;>
    cases ho : c.hasSecond <;> simp [sourcePlan, ht, hi, hm, ho]

theorem sourcePlan_memory_width (c : Config) :
    (sourcePlan c).memoryWidth =
      (if paired c then 2 * c.width else
        if c.format = .fixed then c.width else resolvedExpWidth c + resolvedFracWidth c) := by
  by_cases hf : c.format = .fixed <;> simp [sourcePlan, hf, resolvedExpWidth, resolvedFracWidth]

theorem sourcePlan_output_width (c : Config) :
    (sourcePlan c).outputWidth =
      (if c.format = .fixed then c.width else resolvedExpWidth c + resolvedFracWidth c) := by
  by_cases hf : c.format = .fixed <;>
    simp [sourcePlan, resolvedExpWidth, resolvedFracWidth, hf]

theorem independentTheta_routes (c : Config) (hi : c.indepTheta = true) :
    (sourcePlan c).dataLane0 = false ∧ (sourcePlan c).dataLane1 = true ∧
    (sourcePlan c).signLane1 = true ∧ paired c = false := by
  simp [sourcePlan, paired, hi]

def outputName (c : Config) (lane : Bool) : String :=
  let w := if lane then c.output1 else c.output0
  waveName w ++ if c.hasSecond ∧ c.output0 = c.output1 then (if lane then "1" else "0") else ""


/-- Structural drawing. Each instance owns its local children and their wires.
Parameters record source expressions or their evaluated values, omitting layout. -/
abbrev Params := List (String × String)
abbrev Wire := String × String

inductive Node where
  | block (name primitive : String) (parameters : Params)
      (children : List Node) (connections : List Wire)
  deriving Repr

structure Graph where
  nodes : List Node := []
  wires : List Wire := []
  deriving Repr

def component (name primitive : String) (params : Params) : Node :=
  .block name primitive params [] []

def subnet (name primitive : String) (params : Params) (body : Graph) : Node :=
  .block name primitive params body.nodes body.wires

def unionGraph (a b : Graph) : Graph := ⟨a.nodes ++ b.nodes, a.wires ++ b.wires⟩

def portNode (name : String) (input : Bool) (n : Nat) : Node :=
  component name (if input then "built-in/Inport" else "built-in/Outport") [("Port", toString n)]

def xilinx (name kind : String) (params : Params) : Node :=
  component name ("xbsIndex_r4/" ++ kind) params

def delayNode (name latency : String) (retiming : Bool) : Node :=
  xilinx name "Delay" [("latency",latency),("reg_retiming",if retiming then "on" else "off")]

def terminator (name : String) : Node := component name "built-in/Terminator" []

def unsignedParams (n : Nat) : Params :=
  [("arith_type","Unsigned"),("n_bits",toString n),("bin_pt","0")]

def unsignedConstant (name : String) (n value : Nat) (extra : Params) : Node :=
  xilinx name "Constant" ([("const",toString value)] ++ unsignedParams n ++ extra)

def boolZero (name : String) (extra : Params) : Node :=
  xilinx name "Constant" ([("const","0"),("gui_display_data_type","Boolean"),
    ("arith_type","Boolean")] ++ extra)

def lowSlice (name : String) (width : Nat) : Node :=
  xilinx name "Slice" [("nbits",toString width),("mode","Lower Bit Location + Width")]

def concatNode (name : String) : Node := xilinx name "Concat" [("num_inputs","2")]

def padGraph (c : Config) : Graph :=
  if addressBits c = c.tableBits then {} else
    ⟨[unsignedConstant "pad" (addressBits c - c.tableBits) 0 [], concatNode "fluff"],
      [("theta/1","fluff/2"),("pad/1","fluff/1")]⟩

def offsetAdder (name key value : String) : Node :=
  xilinx name "AddSub" [("latency","0"),("precision","User Defined"),("n_bits","2"),
    ("bin_pt","0"),(key,value)]

def rotationGraph (c : Config) (direction : Nat) : Graph :=
  let src := if addressBits c = c.tableBits then "theta/1" else "fluff/1"
  if direction = 0 ∧ difference c = 0 then ⟨[], [("theta/1","new_add/1")]⟩ else
  ⟨[xilinx "quadrant" "Slice" [("nbits","2")], unsignedConstant "direction_offset" 2 direction [],
    offsetAdder "AddSub5" "use_behavioral_HDL" "off", lowSlice "lookup" (addressBits c - 2),
    concatNode "Concat"],
   [(src,"quadrant/1"),("direction_offset/1","AddSub5/1"),("quadrant/1","AddSub5/2"),
    (src,"lookup/1"),("lookup/1","Concat/2"),("AddSub5/1","Concat/1"),("Concat/1","new_add/1")]⟩

def reflectionGraph (c : Config) : Graph :=
  let size := (derive c).lookupBits
  if difference c = 2 then
    ⟨[xilinx "backwards" "Slice" [("boolean_output","on"),("mode","Lower Bit Location + Width"),("bit0","0")],
      unsignedConstant "Constant4" (size+1) (2^size) [],
      xilinx "AddSub" "AddSub" [("mode","Subtraction"),("latency","double(add_latency)"),
        ("precision","User Defined"),("n_bits",toString (size+1)),("bin_pt","0"),("pipelined","on")],
      xilinx "Mux" "Mux" [("latency","double(mux_latency)")], delayNode "Delay13" "double(add_latency)" false],
     [("AddSub5/1","backwards/1"),("backwards/1","Delay13/1"),("new_add/1","AddSub/2"),
      ("Constant4/1","AddSub/1"),("Delay13/1","Mux/1"),("Delay14/1","Mux/2"),("AddSub/1","Mux/3"),
      ("Mux/1","Convert2/1")]⟩
  else ⟨[delayNode "Delay13" "double(mux_latency)" true],
        [("Delay14/1","Delay13/1"),("Delay13/1","Convert2/1")]⟩

def signGraph (c : Config) (direction offset : Nat) : Graph :=
  if difference c = 0 then
    ⟨[boolZero "invert" [("explicit_period","on"),("period","1")]], [("invert/1","negate/1")]⟩
  else unionGraph
    ⟨[xilinx "invert" "Slice" [("boolean_output","on")],
      delayNode "Delay2" "double(add_latency)+double(mux_latency)+double(conv_latency)" true],
     [("invert/1","Delay2/1"),("Delay2/1","negate/1")]⟩
    (if offset = direction then ⟨[],[("AddSub5/1","invert/1")]⟩ else
      ⟨[unsignedConstant "negate_offset" 2 offset [],offsetAdder "AddSub1" "pipelined" "on"],
        [("negate_offset/1","AddSub1/1"),("quadrant/1","AddSub1/2"),("AddSub1/1","invert/1")]⟩)

def endpointChild (c : Config) : Graph :=
  if needsEndpoint c then
    ⟨[xilinx "endpoint_bit" "Slice" [("mode","Lower Bit Location + Width"),
        ("bit0",toString (derive c).lookupBits),("nbits","1"),("boolean_output","on")],
      portNode "endpoint" false 4],
      [("Mux/1","endpoint_bit/1"),("endpoint_bit/1","endpoint/1")]⟩
  else {}

def addressGraph (c : Config) (lane : Bool) : Graph :=
  let size := (derive c).lookupBits
  let direction := directionOffset (laneLookup c lane) (laneWave c lane)
  let offset := inversionOffset (difference c) (laneLookup c lane) (laneWave c lane)
  let base : Graph :=
    ⟨[portNode "theta" true 1, portNode "add" false 2, lowSlice "new_add" size,
      delayNode "Delay14" "double(add_latency)" false,
      xilinx "Convert2" "Convert" (unsignedParams size ++ [("overflow","Saturate"),
        ("latency","double(conv_latency)"),("pipeline","on")]),
      portNode "negate" false 1, portNode "misci" true 2,
      delayNode "Delay1" "double(mux_latency)+double(add_latency)+double(conv_latency)" true,
      portNode "misco" false 3],
     [("new_add/1","Delay14/1"),("Convert2/1","add/1"),("misci/1","Delay1/1"),("Delay1/1","misco/1")]⟩
  [padGraph c, rotationGraph c direction, reflectionGraph c, signGraph c direction offset,
    endpointChild c].foldl unionGraph base

def invertMask (c : Config) : Params :=
  [("Mask","on"),("MaskSelfModifiable","off"),
   ("MaskPromptString","bit width|binary point|negate latency|mux latency"),
   ("MaskStyleString","edit,edit,edit,edit"),("MaskCallbackString","|||"),
   ("MaskEnableString","on,on,on,on"),("MaskVisibilityString","on,on,on,on"),
   ("MaskToolTipString","on,on,on,on"),
   ("MaskVariables","n_bits=@1;bin_pt=@2;neg_latency=@3;mux_latency=@4;"),
   ("MaskValueString",(if c.format = .fixed then "double(n_bits)|double(bin_pt)" else "18|17") ++
     "|double(neg_latency)|double(mux_latency)"),("BackgroundColor","white")]

def invertGraph (c : Config) : Graph :=
  ⟨[portNode "negate" true 1, portNode "in" true 2, portNode "misci" true 3,
    delayNode "Delay21" "neg_latency" true, delayNode "Delay20" "neg_latency" true,
    xilinx "Negate" "Negate" [("precision",if c.format = .fixed then "User Defined" else "Full"),
      ("arith_type","Signed  (2's comp)"),("n_bits","n_bits"),("bin_pt","bin_pt"),
      ("latency","neg_latency"),("overflow","Saturate")],
    xilinx "mux" "Mux" [("latency","mux_latency")], delayNode "Delay1" "mux_latency+neg_latency" true,
    portNode "out" false 1, portNode "misco" false 2],
   [("misci/1","Delay1/1"),("negate/1","Delay21/1"),("in/1","Negate/1"),
    ("in/1","Delay20/1"),("Delay21/1","mux/1"),("Delay20/1","mux/2"),
    ("Negate/1","mux/3"),("mux/1","out/1"),("Delay1/1","misco/1")]⟩

def signedCast (name point : String) : Node :=
  xilinx name "Reinterpret" [("force_arith_type","on"),("arith_type","Signed  (2's comp)"),
    ("force_bin_pt","on"),("bin_pt",point)]

def decodeSlice (name mode : String) : Node :=
  xilinx name "Slice" [("nbits","n_bits"),("boolean_output","off"),("mode",mode),
    ("bit1","0"),("base1","MSB of Input"),("bit0","0"),("base0","LSB of Input"),("dbl_ovrd","off")]

def decodeGraph : Graph :=
  ⟨[portNode "c" true 1, signedCast "force_im" "bin_pt", signedCast "force_re" "bin_pt",
    decodeSlice "slice_im" "Lower Bit Location + Width", decodeSlice "slice_re" "Upper Bit Location + Width",
    portNode "re" false 1, portNode "im" false 2],
   [("c/1","slice_im/1"),("c/1","slice_re/1"),("force_im/1","im/1"),
    ("force_re/1","re/1"),("slice_im/1","force_im/1"),("slice_re/1","force_re/1")]⟩

def memoryName (c : Config) : String :=
  if c.memory = .block then "Block RAM" else "Distributed memory"

def precisionName (c : Config) : String := if c.format = .custom then "Custom" else "Single"

def dataType (c : Config) (endpoint : Bool) : Params :=
  if c.format = .fixed then
    [("gui_display_data_type","Fixed-point"),("arith_type","Signed (2's comp)"),
     ("n_bits","double(n_bits)"),("bin_pt","double(bin_pt)"),("explicit_period",if endpoint then "on" else "off")]
  else
    [("gui_display_data_type","Floating-point"),("arith_type","Floating-point"),
     ("preci_type",precisionName c),("exp_width",toString (resolvedExpWidth c)),
     ("frac_width",toString (resolvedFracWidth c)),
     ("n_bits",toString (resolvedExpWidth c + resolvedFracWidth c)),("bin_pt","0"),("explicit_period","on")]

def writeTies (name : String) (n : Nat) (dtype : Params) : Graph :=
  let data := name ++ "_data" ++ toString n
  let we := name ++ "_we" ++ toString n
  ⟨[xilinx data "Constant" (("const","0") :: dtype), boolZero we []],
    [(data ++ "/1",name ++ "/" ++ toString n),(we ++ "/1",name ++ "/" ++ toString (n+1))]⟩

def laneId (lane : Bool) : String := if lane then "1" else "0"
def addressName (lane : Bool) : String := "add_convert" ++ laneId lane

def ramGraph (c : Config) (name vector : String) (lane dual : Bool) (dtype : Params) : Graph :=
  let params := (if dual then [] else [("en","off")]) ++
    [("initVector",vector),("depth","2^" ++ toString (derive c).lookupBits),
     ("latency","double(bram_latency)"),("distributed_mem",memoryName c)]
  let ram := xilinx name (if dual then "Dual Port RAM" else "Single Port RAM") params
  let base : Graph := ⟨[ram],[(addressName lane ++ "/2",name ++ "/1")] ++
    (if dual then [("add_convert1/2",name ++ "/4")] else [])⟩
  unionGraph (unionGraph base (writeTies name 2 dtype))
    (if dual && c.memory == .block then writeTies name 5 dtype else {})

def romGraph (c : Config) (name vector : String) (lane : Bool) (width : Nat) : Graph :=
  ⟨[xilinx name "ROM" ([("depth",toString (lookupDepth c)),("latency","double(bram_latency)")] ++
      unsignedParams width ++ [("initVector",vector),("optimize","Speed"),("distributed_mem",memoryName c)])],
   [(addressName lane ++ "/2",name ++ "/1")]⟩

def unsignedRom (c : Config) (name vector : String) (lane : Bool) (width : Nat) : Graph :=
  if width ≤ 53 then romGraph c name vector lane width else
  unionGraph (unionGraph (romGraph c (name ++ "_low") (vector ++ ".low32") lane 32)
    (romGraph c (name ++ "_high") (vector ++ ".high") lane (width-32)))
    ⟨[concatNode name],[(name ++ "_high/1",name ++ "/1"),(name ++ "_low/1",name ++ "/2")]⟩

def fixedRom (c : Config) (lane : Bool) : Graph :=
  let name := "ROM" ++ laneId lane
  unionGraph (unsignedRom c name ("fixed" ++ laneId lane) lane c.width)
    ⟨[signedCast (name ++ "_signed") "double(bin_pt)"],[(name ++ "/1",name ++ "_signed/1")]⟩

def splitRam (c : Config) (high : Bool) : Graph :=
  let side := if high then "high" else "low"
  let size := if high then c.width - 32 else 32
  ramGraph c ("lookup_" ++ side) (if high then "fixed0.high" else "fixed0.low32") false c.hasSecond
    [("gui_display_data_type","Fixed-point"),("arith_type","Unsigned"),("bin_pt","0"),
     ("explicit_period","off"),("n_bits",toString size)]

def joinRam (c : Config) (n : String) : Graph :=
  let join := "lookup_join" ++ n
  let cast := "lookup_signed" ++ n
  ⟨[concatNode join, signedCast cast (toString c.binaryPoint)],
   [("lookup_high/" ++ n,join ++ "/1"),("lookup_low/" ++ n,join ++ "/2"),(join ++ "/1",cast ++ "/1")]⟩

def pairedGraph (c : Config) : Graph :=
  unionGraph (unsignedRom c "ROM" "packed" false (2*c.width))
    ⟨[terminator "Terminator4",subnet "c_to_ri" "casper_library_misc/c_to_ri"
       [("n_bits","double(n_bits)"),("bin_pt","double(bin_pt)")] decodeGraph],
      [("add_convert1/2","Terminator4/1"),("ROM/1","c_to_ri/1")]⟩

def memoryGraph (c : Config) : Graph :=
  if paired c then pairedGraph c
  else if (derive c).packed then
    if c.format = .fixed then unionGraph (fixedRom c false) (if c.hasSecond then fixedRom c true else {})
    else unionGraph (ramGraph c "lookup0" "expression0" false false (dataType c false))
      (if c.hasSecond then ramGraph c "lookup1" "expression1" true false (dataType c false) else {})
  else if wideFixed c && c.width > 53 then
    [splitRam c true, splitRam c false, joinRam c "1", if c.hasSecond then joinRam c "2" else {}].foldl unionGraph {}
  else ramGraph c "lookup" (if wideFixed c then "component0" else "expression0") false c.hasSecond (dataType c false)

def memorySource (c : Config) (lane : Bool) : String :=
  let num := if lane then "2" else "1"
  if paired c then "c_to_ri/" ++ num
  else if (derive c).packed then
    if c.format = .fixed then "ROM" ++ laneId lane ++ "_signed/1" else "lookup" ++ laneId lane ++ "/1"
  else if wideFixed c && c.width > 53 then "lookup_signed" ++ num ++ "/1"
  else "lookup/" ++ num

def endpointValue (w : Wave) : Int := if w = .sin then 1 else if w = .negSin then -1 else 0

def endpointGraph (c : Config) (lane : Bool) : Graph :=
  let id := laneId lane
  let delay := "endpoint_delay" ++ id
  let value := "endpoint_value" ++ id
  let mux := "endpoint_mux" ++ id
  let v := toString (endpointValue (laneLookup c lane))
  if needsEndpoint c then
    ⟨[delayNode delay "double(conv_latency)+double(bram_latency)" true,
      xilinx value "Constant" (dataType c true ++
        [("const",if c.format = .fixed then "component(" ++ v ++ ")" else v),("period","1")]),
      xilinx mux "Mux" [("latency","0")]],
     [(addressName lane ++ "/4",delay ++ "/1"),(delay ++ "/1",mux ++ "/1"),
      (memorySource c lane,mux ++ "/2"),(value ++ "/1",mux ++ "/3")]⟩
  else {}

def waveformGraph (c : Config) (lane : Bool) : Graph :=
  let id := laneId lane
  let sign := if lane then "Delay8" else "Delay10"
  let shift := if lane then "Delay9" else "Delay11"
  let inv := "invert" ++ id
  let conv := "convert" ++ id
  let data := if needsEndpoint c then "endpoint_mux" ++ id ++ "/1" else memorySource c lane
  let base : Graph := ⟨[delayNode sign "double(bram_latency)" true,
      subnet inv "built-in/SubSystem" (invertMask c) (invertGraph c),
      portNode (outputName c lane) false (if lane then 2 else 1)],
    [(addressName lane ++ "/1",sign ++ "/1"),(inv ++ "/1",outputName c lane ++ "/1")]⟩
  unionGraph (unionGraph (endpointGraph c lane) base)
    (if c.format = .fixed then ⟨[],[(sign ++ "/1",inv ++ "/1"),(data,inv ++ "/2")]⟩ else
      ⟨[delayNode shift "double(conv_latency)" true, xilinx conv "Convert"
        [("gui_display_data_type","Floating-point"),("arith_type","Floating-point"),
         ("float_type",precisionName c),("exp_bits",toString (resolvedExpWidth c)),
         ("fraction_bits",toString (resolvedFracWidth c)),("latency","double(conv_latency)")]],
       [(sign ++ "/1",shift ++ "/1"),(data,conv ++ "/1"),
        (shift ++ "/1",inv ++ "/1"),(conv ++ "/1",inv ++ "/2")]⟩)

def assertion (name : String) (c : Config) : Node :=
  xilinx name "Assert" ([("assert_type","on"),("type_source","Explicitly")] ++ unsignedParams c.tableBits)

def thetaGraph (c : Config) : Graph :=
  unionGraph ⟨[portNode "theta" true 1, assertion "assert" c],[("theta/1","assert/1")]⟩
    (if c.indepTheta then
      ⟨[portNode "theta2" true 2,if c.hasSecond then assertion "assert2" c else terminator "unused_theta2"],
       [("theta2/1",if c.hasSecond then "assert2/1" else "unused_theta2/1")]⟩
     else {})

def laneGraph (c : Config) (lane : Bool) : Graph :=
  let name := addressName lane
  unionGraph ⟨[subnet name "built-in/SubSystem" [] (addressGraph c lane)],
    [(if lane && c.indepTheta then "assert2/1" else "assert/1",name ++ "/1")]⟩
    (waveformGraph c lane)

def miscGraph (c : Config) : Graph :=
  let addr := addressName c.hasSecond
  let inv := "invert" ++ laneId c.hasSecond
  let base : Graph :=
    ⟨[if c.misc then portNode "misci" true (if c.indepTheta then 3 else 2)
      else unsignedConstant "misci" 1 0 [("explicit_period","on"),("period","1")],
      delayNode "Delay" "double(bram_latency)" true,
      if c.misc then portNode "misco" false (if c.hasSecond then 3 else 2) else terminator "misco"],
     [("misci/1",addr ++ "/2"),(addr ++ "/3","Delay/1"),(inv ++ "/2","misco/1")]⟩
  let ties : Graph := if c.hasSecond then
    ⟨[unsignedConstant "Constant4" 1 0 [("explicit_period","on")],terminator "Terminator",
      terminator "Terminator1",unsignedConstant "Constant5" 1 0 [("explicit_period","on")]],
     [("Constant4/1","add_convert0/2"),("add_convert0/3","Terminator/1"),
      ("invert0/2","Terminator1/1"),("Constant5/1","invert0/3")]⟩ else {}
  unionGraph (unionGraph base ties)
    (if c.format = .fixed then ⟨[],[("Delay/1",inv ++ "/3")]⟩ else
      ⟨[delayNode "Delay1" "double(conv_latency)" true],[("Delay/1","Delay1/1"),("Delay1/1",inv ++ "/3")]⟩)

def sourceGraph (c : Config) : Graph :=
  if c.tableBits = 0 then {} else
    [thetaGraph c, laneGraph c false, if c.hasSecond then laneGraph c true else {},
     memoryGraph c, miscGraph c].foldl unionGraph {}

def inventory : List Node → List (List String × String × Params × List Wire)
  | [] => []
  | .block name primitive params children wires :: more =>
    ([name],primitive,params,wires) ::
      (inventory children).map (fun (path,fields) => (name :: path,fields)) ++ inventory more

theorem inventory_empty : inventory [] = [] := by rw [inventory]

theorem inventory_block (name primitive : String) (params : Params) (children : List Node)
    (wires : List Wire) (more : List Node) :
    inventory (.block name primitive params children wires :: more) =
      ([name],primitive,params,wires) ::
      (inventory children).map (fun (path,fields) => (name :: path,fields)) ++ inventory more := by
  rw [inventory]

/- Exact source equations for local constructors and their compositions. -/

theorem sourcePlan_equation (c : Config) :
    sourcePlan c = (show CircuitPlan from
      let g := derive c
      let floating := c.format ≠ .fixed
      let exponentBits := if c.format = .custom then c.expWidth else 8
      let precision := if c.format = .custom then c.fracWidth else 24
      { addressDelay := c.addLatency + c.muxLatency + c.convLatency,
        memoryDelay := c.bramLatency,
        conversionDelay := if floating then c.convLatency else 0,
        inversionDelay := c.negLatency + c.muxLatency,
        packed := g.packed,
        dataLane0 := false,
        dataLane1 := !paired c,
        signLane0 := false,
        signLane1 := true,
        inputs := if c.tableBits = 0 then [] else
          [1] ++ (if c.indepTheta then [2] else []) ++
            (if c.misc then [if c.indepTheta then 3 else 2] else []),
        outputs := if c.tableBits = 0 then [] else
          [1] ++ (if c.hasSecond then [2] else []) ++
            (if c.misc then [if c.hasSecond then 3 else 2] else []),
        memoryWidth := if paired c then 2 * c.width else
          if floating then exponentBits + precision else c.width,
        outputWidth := if floating then exponentBits + precision else c.width }) := rfl

theorem outputName_equation (c : Config) (lane : Bool) :
    outputName c lane = (show String from
      let w := if lane then c.output1 else c.output0
      waveName w ++ if c.hasSecond ∧ c.output0 = c.output1 then (if lane then "1" else "0") else "") := rfl

theorem component_equation (name primitive : String) (params : Params) :
    component name primitive params = (show Node from
      .block name primitive params [] []) := rfl

theorem subnet_equation (name primitive : String) (params : Params) (body : Graph) :
    subnet name primitive params body = (show Node from
      .block name primitive params body.nodes body.wires) := rfl

theorem unionGraph_equation (a b : Graph) :
    unionGraph a b = (show Graph from
      ⟨a.nodes ++ b.nodes, a.wires ++ b.wires⟩) := rfl

theorem portNode_equation (name : String) (input : Bool) (n : Nat) :
    portNode name input n = (show Node from
      component name (if input then "built-in/Inport" else "built-in/Outport") [("Port", toString n)]) := rfl

theorem xilinx_equation (name kind : String) (params : Params) :
    xilinx name kind params = (show Node from
      component name ("xbsIndex_r4/" ++ kind) params) := rfl

theorem delayNode_equation (name latency : String) (retiming : Bool) :
    delayNode name latency retiming = (show Node from
      xilinx name "Delay" [("latency",latency),("reg_retiming",if retiming then "on" else "off")]) := rfl

theorem terminator_equation (name : String) :
    terminator name = (show Node from
      component name "built-in/Terminator" []) := rfl

theorem unsignedParams_equation (n : Nat) :
    unsignedParams n = (show Params from
      [("arith_type","Unsigned"),("n_bits",toString n),("bin_pt","0")]) := rfl

theorem unsignedConstant_equation (name : String) (n value : Nat) (extra : Params) :
    unsignedConstant name n value extra = (show Node from
      xilinx name "Constant" ([("const",toString value)] ++ unsignedParams n ++ extra)) := rfl

theorem boolZero_equation (name : String) (extra : Params) :
    boolZero name extra = (show Node from
      xilinx name "Constant" ([("const","0"),("gui_display_data_type","Boolean"),
        ("arith_type","Boolean")] ++ extra)) := rfl

theorem lowSlice_equation (name : String) (width : Nat) :
    lowSlice name width = (show Node from
      xilinx name "Slice" [("nbits",toString width),("mode","Lower Bit Location + Width")]) := rfl

theorem concatNode_equation (name : String) :
    concatNode name = (show Node from
      xilinx name "Concat" [("num_inputs","2")]) := rfl

theorem padGraph_equation (c : Config) :
    padGraph c = (show Graph from
      if addressBits c = c.tableBits then {} else
        ⟨[unsignedConstant "pad" (addressBits c - c.tableBits) 0 [], concatNode "fluff"],
          [("theta/1","fluff/2"),("pad/1","fluff/1")]⟩) := rfl

theorem offsetAdder_equation (name key value : String) :
    offsetAdder name key value = (show Node from
      xilinx name "AddSub" [("latency","0"),("precision","User Defined"),("n_bits","2"),
        ("bin_pt","0"),(key,value)]) := rfl

theorem rotationGraph_equation (c : Config) (direction : Nat) :
    rotationGraph c direction = (show Graph from
      let src := if addressBits c = c.tableBits then "theta/1" else "fluff/1"
      if direction = 0 ∧ difference c = 0 then ⟨[], [("theta/1","new_add/1")]⟩ else
      ⟨[xilinx "quadrant" "Slice" [("nbits","2")], unsignedConstant "direction_offset" 2 direction [],
        offsetAdder "AddSub5" "use_behavioral_HDL" "off", lowSlice "lookup" (addressBits c - 2),
        concatNode "Concat"],
       [(src,"quadrant/1"),("direction_offset/1","AddSub5/1"),("quadrant/1","AddSub5/2"),
        (src,"lookup/1"),("lookup/1","Concat/2"),("AddSub5/1","Concat/1"),("Concat/1","new_add/1")]⟩) := rfl

theorem reflectionGraph_equation (c : Config) :
    reflectionGraph c = (show Graph from
      let size := (derive c).lookupBits
      if difference c = 2 then
        ⟨[xilinx "backwards" "Slice" [("boolean_output","on"),("mode","Lower Bit Location + Width"),("bit0","0")],
          unsignedConstant "Constant4" (size+1) (2^size) [],
          xilinx "AddSub" "AddSub" [("mode","Subtraction"),("latency","double(add_latency)"),
            ("precision","User Defined"),("n_bits",toString (size+1)),("bin_pt","0"),("pipelined","on")],
          xilinx "Mux" "Mux" [("latency","double(mux_latency)")], delayNode "Delay13" "double(add_latency)" false],
         [("AddSub5/1","backwards/1"),("backwards/1","Delay13/1"),("new_add/1","AddSub/2"),
          ("Constant4/1","AddSub/1"),("Delay13/1","Mux/1"),("Delay14/1","Mux/2"),("AddSub/1","Mux/3"),
          ("Mux/1","Convert2/1")]⟩
      else ⟨[delayNode "Delay13" "double(mux_latency)" true],
            [("Delay14/1","Delay13/1"),("Delay13/1","Convert2/1")]⟩) := rfl

theorem signGraph_equation (c : Config) (direction offset : Nat) :
    signGraph c direction offset = (show Graph from
      if difference c = 0 then
        ⟨[boolZero "invert" [("explicit_period","on"),("period","1")]], [("invert/1","negate/1")]⟩
      else unionGraph
        ⟨[xilinx "invert" "Slice" [("boolean_output","on")],
          delayNode "Delay2" "double(add_latency)+double(mux_latency)+double(conv_latency)" true],
         [("invert/1","Delay2/1"),("Delay2/1","negate/1")]⟩
        (if offset = direction then ⟨[],[("AddSub5/1","invert/1")]⟩ else
          ⟨[unsignedConstant "negate_offset" 2 offset [],offsetAdder "AddSub1" "pipelined" "on"],
            [("negate_offset/1","AddSub1/1"),("quadrant/1","AddSub1/2"),("AddSub1/1","invert/1")]⟩)) := rfl

theorem endpointChild_equation (c : Config) :
    endpointChild c = (show Graph from
      if needsEndpoint c then
        ⟨[xilinx "endpoint_bit" "Slice" [("mode","Lower Bit Location + Width"),
            ("bit0",toString (derive c).lookupBits),("nbits","1"),("boolean_output","on")],
          portNode "endpoint" false 4],
          [("Mux/1","endpoint_bit/1"),("endpoint_bit/1","endpoint/1")]⟩
      else {}) := rfl

theorem addressGraph_equation (c : Config) (lane : Bool) :
    addressGraph c lane = (show Graph from
      let size := (derive c).lookupBits
      let direction := directionOffset (laneLookup c lane) (laneWave c lane)
      let offset := inversionOffset (difference c) (laneLookup c lane) (laneWave c lane)
      let base : Graph :=
        ⟨[portNode "theta" true 1, portNode "add" false 2, lowSlice "new_add" size,
          delayNode "Delay14" "double(add_latency)" false,
          xilinx "Convert2" "Convert" (unsignedParams size ++ [("overflow","Saturate"),
            ("latency","double(conv_latency)"),("pipeline","on")]),
          portNode "negate" false 1, portNode "misci" true 2,
          delayNode "Delay1" "double(mux_latency)+double(add_latency)+double(conv_latency)" true,
          portNode "misco" false 3],
         [("new_add/1","Delay14/1"),("Convert2/1","add/1"),("misci/1","Delay1/1"),("Delay1/1","misco/1")]⟩
      [padGraph c, rotationGraph c direction, reflectionGraph c, signGraph c direction offset,
        endpointChild c].foldl unionGraph base) := rfl

theorem invertMask_equation (c : Config) :
    invertMask c = (show Params from
      [("Mask","on"),("MaskSelfModifiable","off"),
       ("MaskPromptString","bit width|binary point|negate latency|mux latency"),
       ("MaskStyleString","edit,edit,edit,edit"),("MaskCallbackString","|||"),
       ("MaskEnableString","on,on,on,on"),("MaskVisibilityString","on,on,on,on"),
       ("MaskToolTipString","on,on,on,on"),
       ("MaskVariables","n_bits=@1;bin_pt=@2;neg_latency=@3;mux_latency=@4;"),
       ("MaskValueString",(if c.format = .fixed then "double(n_bits)|double(bin_pt)" else "18|17") ++
         "|double(neg_latency)|double(mux_latency)"),("BackgroundColor","white")]) := rfl

theorem invertGraph_equation (c : Config) :
    invertGraph c = (show Graph from
      ⟨[portNode "negate" true 1, portNode "in" true 2, portNode "misci" true 3,
        delayNode "Delay21" "neg_latency" true, delayNode "Delay20" "neg_latency" true,
        xilinx "Negate" "Negate" [("precision",if c.format = .fixed then "User Defined" else "Full"),
          ("arith_type","Signed  (2's comp)"),("n_bits","n_bits"),("bin_pt","bin_pt"),
          ("latency","neg_latency"),("overflow","Saturate")],
        xilinx "mux" "Mux" [("latency","mux_latency")], delayNode "Delay1" "mux_latency+neg_latency" true,
        portNode "out" false 1, portNode "misco" false 2],
       [("misci/1","Delay1/1"),("negate/1","Delay21/1"),("in/1","Negate/1"),
        ("in/1","Delay20/1"),("Delay21/1","mux/1"),("Delay20/1","mux/2"),
        ("Negate/1","mux/3"),("mux/1","out/1"),("Delay1/1","misco/1")]⟩) := rfl

theorem signedCast_equation (name point : String) :
    signedCast name point = (show Node from
      xilinx name "Reinterpret" [("force_arith_type","on"),("arith_type","Signed  (2's comp)"),
        ("force_bin_pt","on"),("bin_pt",point)]) := rfl

theorem decodeSlice_equation (name mode : String) :
    decodeSlice name mode = (show Node from
      xilinx name "Slice" [("nbits","n_bits"),("boolean_output","off"),("mode",mode),
        ("bit1","0"),("base1","MSB of Input"),("bit0","0"),("base0","LSB of Input"),("dbl_ovrd","off")]) := rfl

theorem decodeGraph_equation :
    decodeGraph  = (show Graph from
      ⟨[portNode "c" true 1, signedCast "force_im" "bin_pt", signedCast "force_re" "bin_pt",
        decodeSlice "slice_im" "Lower Bit Location + Width", decodeSlice "slice_re" "Upper Bit Location + Width",
        portNode "re" false 1, portNode "im" false 2],
       [("c/1","slice_im/1"),("c/1","slice_re/1"),("force_im/1","im/1"),
        ("force_re/1","re/1"),("slice_im/1","force_im/1"),("slice_re/1","force_re/1")]⟩) := rfl

theorem memoryName_equation (c : Config) :
    memoryName c = (show String from
      if c.memory = .block then "Block RAM" else "Distributed memory") := rfl

theorem precisionName_equation (c : Config) :
    precisionName c = (show String from
      if c.format = .custom then "Custom" else "Single") := rfl

theorem dataType_equation (c : Config) (endpoint : Bool) :
    dataType c endpoint = (show Params from
      if c.format = .fixed then
        [("gui_display_data_type","Fixed-point"),("arith_type","Signed (2's comp)"),
         ("n_bits","double(n_bits)"),("bin_pt","double(bin_pt)"),("explicit_period",if endpoint then "on" else "off")]
      else
        [("gui_display_data_type","Floating-point"),("arith_type","Floating-point"),
         ("preci_type",precisionName c),("exp_width",toString (resolvedExpWidth c)),
         ("frac_width",toString (resolvedFracWidth c)),
         ("n_bits",toString (resolvedExpWidth c + resolvedFracWidth c)),("bin_pt","0"),("explicit_period","on")]) := rfl

theorem writeTies_equation (name : String) (n : Nat) (dtype : Params) :
    writeTies name n dtype = (show Graph from
      let data := name ++ "_data" ++ toString n
      let we := name ++ "_we" ++ toString n
      ⟨[xilinx data "Constant" (("const","0") :: dtype), boolZero we []],
        [(data ++ "/1",name ++ "/" ++ toString n),(we ++ "/1",name ++ "/" ++ toString (n+1))]⟩) := rfl

theorem laneId_equation (lane : Bool) :
    laneId lane = (show String from
      if lane then "1" else "0") := rfl

theorem addressName_equation (lane : Bool) :
    addressName lane = (show String from
      "add_convert" ++ laneId lane) := rfl

theorem ramGraph_equation (c : Config) (name vector : String) (lane dual : Bool) (dtype : Params) :
    ramGraph c name vector lane dual dtype = (show Graph from
      let params := (if dual then [] else [("en","off")]) ++
        [("initVector",vector),("depth","2^" ++ toString (derive c).lookupBits),
         ("latency","double(bram_latency)"),("distributed_mem",memoryName c)]
      let ram := xilinx name (if dual then "Dual Port RAM" else "Single Port RAM") params
      let base : Graph := ⟨[ram],[(addressName lane ++ "/2",name ++ "/1")] ++
        (if dual then [("add_convert1/2",name ++ "/4")] else [])⟩
      unionGraph (unionGraph base (writeTies name 2 dtype))
        (if dual && c.memory == .block then writeTies name 5 dtype else {})) := rfl

theorem romGraph_equation (c : Config) (name vector : String) (lane : Bool) (width : Nat) :
    romGraph c name vector lane width = (show Graph from
      ⟨[xilinx name "ROM" ([("depth",toString (lookupDepth c)),("latency","double(bram_latency)")] ++
          unsignedParams width ++ [("initVector",vector),("optimize","Speed"),("distributed_mem",memoryName c)])],
       [(addressName lane ++ "/2",name ++ "/1")]⟩) := rfl

theorem unsignedRom_equation (c : Config) (name vector : String) (lane : Bool) (width : Nat) :
    unsignedRom c name vector lane width = (show Graph from
      if width ≤ 53 then romGraph c name vector lane width else
      unionGraph (unionGraph (romGraph c (name ++ "_low") (vector ++ ".low32") lane 32)
        (romGraph c (name ++ "_high") (vector ++ ".high") lane (width-32)))
        ⟨[concatNode name],[(name ++ "_high/1",name ++ "/1"),(name ++ "_low/1",name ++ "/2")]⟩) := rfl

theorem fixedRom_equation (c : Config) (lane : Bool) :
    fixedRom c lane = (show Graph from
      let name := "ROM" ++ laneId lane
      unionGraph (unsignedRom c name ("fixed" ++ laneId lane) lane c.width)
        ⟨[signedCast (name ++ "_signed") "double(bin_pt)"],[(name ++ "/1",name ++ "_signed/1")]⟩) := rfl

theorem splitRam_equation (c : Config) (high : Bool) :
    splitRam c high = (show Graph from
      let side := if high then "high" else "low"
      let size := if high then c.width - 32 else 32
      ramGraph c ("lookup_" ++ side) (if high then "fixed0.high" else "fixed0.low32") false c.hasSecond
        [("gui_display_data_type","Fixed-point"),("arith_type","Unsigned"),("bin_pt","0"),
         ("explicit_period","off"),("n_bits",toString size)]) := rfl

theorem joinRam_equation (c : Config) (n : String) :
    joinRam c n = (show Graph from
      let join := "lookup_join" ++ n
      let cast := "lookup_signed" ++ n
      ⟨[concatNode join, signedCast cast (toString c.binaryPoint)],
       [("lookup_high/" ++ n,join ++ "/1"),("lookup_low/" ++ n,join ++ "/2"),(join ++ "/1",cast ++ "/1")]⟩) := rfl

theorem pairedGraph_equation (c : Config) :
    pairedGraph c = (show Graph from
      unionGraph (unsignedRom c "ROM" "packed" false (2*c.width))
        ⟨[terminator "Terminator4",subnet "c_to_ri" "casper_library_misc/c_to_ri"
           [("n_bits","double(n_bits)"),("bin_pt","double(bin_pt)")] decodeGraph],
          [("add_convert1/2","Terminator4/1"),("ROM/1","c_to_ri/1")]⟩) := rfl

theorem memoryGraph_equation (c : Config) :
    memoryGraph c = (show Graph from
      if paired c then pairedGraph c
      else if (derive c).packed then
        if c.format = .fixed then unionGraph (fixedRom c false) (if c.hasSecond then fixedRom c true else {})
        else unionGraph (ramGraph c "lookup0" "expression0" false false (dataType c false))
          (if c.hasSecond then ramGraph c "lookup1" "expression1" true false (dataType c false) else {})
      else if wideFixed c && c.width > 53 then
        [splitRam c true, splitRam c false, joinRam c "1", if c.hasSecond then joinRam c "2" else {}].foldl unionGraph {}
      else ramGraph c "lookup" (if wideFixed c then "component0" else "expression0") false c.hasSecond (dataType c false)) := rfl

theorem memorySource_equation (c : Config) (lane : Bool) :
    memorySource c lane = (show String from
      let num := if lane then "2" else "1"
      if paired c then "c_to_ri/" ++ num
      else if (derive c).packed then
        if c.format = .fixed then "ROM" ++ laneId lane ++ "_signed/1" else "lookup" ++ laneId lane ++ "/1"
      else if wideFixed c && c.width > 53 then "lookup_signed" ++ num ++ "/1"
      else "lookup/" ++ num) := rfl

theorem endpointValue_equation (w : Wave) :
    endpointValue w = (show Int from
      if w = .sin then 1 else if w = .negSin then -1 else 0) := rfl

theorem endpointGraph_equation (c : Config) (lane : Bool) :
    endpointGraph c lane = (show Graph from
      let id := laneId lane
      let delay := "endpoint_delay" ++ id
      let value := "endpoint_value" ++ id
      let mux := "endpoint_mux" ++ id
      let v := toString (endpointValue (laneLookup c lane))
      if needsEndpoint c then
        ⟨[delayNode delay "double(conv_latency)+double(bram_latency)" true,
          xilinx value "Constant" (dataType c true ++
            [("const",if c.format = .fixed then "component(" ++ v ++ ")" else v),("period","1")]),
          xilinx mux "Mux" [("latency","0")]],
         [(addressName lane ++ "/4",delay ++ "/1"),(delay ++ "/1",mux ++ "/1"),
          (memorySource c lane,mux ++ "/2"),(value ++ "/1",mux ++ "/3")]⟩
      else {}) := rfl

theorem waveformGraph_equation (c : Config) (lane : Bool) :
    waveformGraph c lane = (show Graph from
      let id := laneId lane
      let sign := if lane then "Delay8" else "Delay10"
      let shift := if lane then "Delay9" else "Delay11"
      let inv := "invert" ++ id
      let conv := "convert" ++ id
      let data := if needsEndpoint c then "endpoint_mux" ++ id ++ "/1" else memorySource c lane
      let base : Graph := ⟨[delayNode sign "double(bram_latency)" true,
          subnet inv "built-in/SubSystem" (invertMask c) (invertGraph c),
          portNode (outputName c lane) false (if lane then 2 else 1)],
        [(addressName lane ++ "/1",sign ++ "/1"),(inv ++ "/1",outputName c lane ++ "/1")]⟩
      unionGraph (unionGraph (endpointGraph c lane) base)
        (if c.format = .fixed then ⟨[],[(sign ++ "/1",inv ++ "/1"),(data,inv ++ "/2")]⟩ else
          ⟨[delayNode shift "double(conv_latency)" true, xilinx conv "Convert"
            [("gui_display_data_type","Floating-point"),("arith_type","Floating-point"),
             ("float_type",precisionName c),("exp_bits",toString (resolvedExpWidth c)),
             ("fraction_bits",toString (resolvedFracWidth c)),("latency","double(conv_latency)")]],
           [(sign ++ "/1",shift ++ "/1"),(data,conv ++ "/1"),
            (shift ++ "/1",inv ++ "/1"),(conv ++ "/1",inv ++ "/2")]⟩)) := rfl

theorem assertion_equation (name : String) (c : Config) :
    assertion name c = (show Node from
      xilinx name "Assert" ([("assert_type","on"),("type_source","Explicitly")] ++ unsignedParams c.tableBits)) := rfl

theorem thetaGraph_equation (c : Config) :
    thetaGraph c = (show Graph from
      unionGraph ⟨[portNode "theta" true 1, assertion "assert" c],[("theta/1","assert/1")]⟩
        (if c.indepTheta then
          ⟨[portNode "theta2" true 2,if c.hasSecond then assertion "assert2" c else terminator "unused_theta2"],
           [("theta2/1",if c.hasSecond then "assert2/1" else "unused_theta2/1")]⟩
         else {})) := rfl

theorem laneGraph_equation (c : Config) (lane : Bool) :
    laneGraph c lane = (show Graph from
      let name := addressName lane
      unionGraph ⟨[subnet name "built-in/SubSystem" [] (addressGraph c lane)],
        [(if lane && c.indepTheta then "assert2/1" else "assert/1",name ++ "/1")]⟩
        (waveformGraph c lane)) := rfl

theorem miscGraph_equation (c : Config) :
    miscGraph c = (show Graph from
      let addr := addressName c.hasSecond
      let inv := "invert" ++ laneId c.hasSecond
      let base : Graph :=
        ⟨[if c.misc then portNode "misci" true (if c.indepTheta then 3 else 2)
          else unsignedConstant "misci" 1 0 [("explicit_period","on"),("period","1")],
          delayNode "Delay" "double(bram_latency)" true,
          if c.misc then portNode "misco" false (if c.hasSecond then 3 else 2) else terminator "misco"],
         [("misci/1",addr ++ "/2"),(addr ++ "/3","Delay/1"),(inv ++ "/2","misco/1")]⟩
      let ties : Graph := if c.hasSecond then
        ⟨[unsignedConstant "Constant4" 1 0 [("explicit_period","on")],terminator "Terminator",
          terminator "Terminator1",unsignedConstant "Constant5" 1 0 [("explicit_period","on")]],
         [("Constant4/1","add_convert0/2"),("add_convert0/3","Terminator/1"),
          ("invert0/2","Terminator1/1"),("Constant5/1","invert0/3")]⟩ else {}
      unionGraph (unionGraph base ties)
        (if c.format = .fixed then ⟨[],[("Delay/1",inv ++ "/3")]⟩ else
          ⟨[delayNode "Delay1" "double(conv_latency)" true],[("Delay/1","Delay1/1"),("Delay1/1",inv ++ "/3")]⟩)) := rfl

theorem sourceGraph_equation (c : Config) :
    sourceGraph c = (show Graph from
      if c.tableBits = 0 then {} else
        [thetaGraph c, laneGraph c false, if c.hasSecond then laneGraph c true else {},
         memoryGraph c, miscGraph c].foldl unionGraph {}) := rfl

end Casper.Blocks.CosinFamily
