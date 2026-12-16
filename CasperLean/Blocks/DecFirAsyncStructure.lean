import CasperLean.Blocks.DecFirAsyncConfig

/-! Numbered endpoints and primitive parameters in the generated parent. -/

namespace CasperLean.DecFirAsync

open CasperLean.FirTapAsync
open CasperLean.FirColAsync

def columnName (j : Nat) : String := "fir_col_async" ++ toString (j + 1)

def dataPortStart (c : Config) : Nat := if c.asyncOps then 3 else 2

def scalarInputDeclarations (c : Config) : List (String × Nat) :=
  (List.range c.nInputs).flatMap fun i =>
    [("real" ++ toString (i + 1), dataPortStart c + 2 * i),
     ("imag" ++ toString (i + 1), dataPortStart c + 2 * i + 1)]

def inputDeclarations (c : Config) : List (String × Nat) :=
  [("sync_in", 1)] ++ (if c.asyncOps then [("dv_in", 2)] else []) ++
    (if c.busInput then [("dbus_in", dataPortStart c)]
     else scalarInputDeclarations c)

/-- Order of declaration in the MATLAB initializer. -/
def outputDeclarations (c : Config) : List (String × Nat) :=
  [("sync_out", 1), ("dout", 2)] ++
  if c.asyncOps then
    if c.validFirst then [("dv_out", 3), ("of_out", 4)] else [("of_out", 3), ("dv_out", 4)]
  else [("of_out", 3)]

def sourceSumDestination (c : Config) (j : Nat) : Nat :=
  if c.asyncOps then j + 3 else j + 2

def outerInputArity (c : Config) : Nat :=
  c.columnCount + if c.asyncOps then 2 else 1

def columnRealSumPort (c : Config) : Nat :=
  if c.busInput then (if c.folded then 3 else 2)
  else if c.folded then 4 * c.nInputs + 1 else 2 * c.nInputs + 1

def columnImagSumPort (c : Config) : Nat := columnRealSumPort c + 1

def columnEnablePort (c : Config) : Nat :=
  if c.busInput then (if c.folded then 3 else 2)
  else if c.folded then 4 * c.nInputs + 1 else 2 * c.nInputs + 1

def removeOldValidity (r : Resolution) (asyncOps : Bool) : Bool :=
  !asyncOps && r.dvPort.isSome

def serializedGroup (c : Config) (j : Nat) : List CoeffText :=
  (coefficientGroup c j).map (expressionFor c.coeffClass)

def plannedColumns (c : Config) : List ColumnConfig :=
  (List.range c.columnCount).map (columnConfig c)

def columnNodes (c : Config) : List Node :=
  (List.range c.columnCount).map fun j =>
    ⟨columnName j, "casper_library_downconverter/fir_col_async",
      [("n_inputs", toString c.nInputs),
       ("coeff", reprStr (serializedGroup c j)),
       ("mult_latency", toString c.multLatency),
       ("add_latency", toString c.addLatency),
       ("coeff_bit_width", toString c.coeffFormat.width),
       ("coeff_bin_pt", toString c.coeffFormat.point),
       ("adder_imp", c.adderImplementation), ("first_stage_hdl", c.absorbAdders),
       ("async", if c.asyncOps then "on" else "off"),
       ("dbl", if c.folded then "on" else "off"),
       ("bus_input", if c.busInput then "on" else "off"),
       ("input_width", toString c.inputWidth),
       ("input_bp", toString c.inputFormat.point),
       ("input_type", if c.inputFormat.signed then "Signed" else "Unsigned")]⟩

def outerTreeNode (c : Config) (name : String) : Node :=
  ⟨name, "casper_library_misc/adder_tree",
    [("n_inputs", toString c.columnCount), ("csp_latency", toString c.addLatency),
     ("dvalid_en", if c.asyncOps then "on" else "off"),
     ("adder_imp", c.adderImplementation),
     ("first_stage_hdl", outerFirstStageHdl c)]⟩

def conversionParameters (c : Config) : List (String × String) :=
  [("n_bits", toString c.outputFormat.width), ("bin_pt", toString c.outputFormat.point),
   ("arith_type", "Signed  (2's comp)"), ("quantization", c.menu.label),
   ("overflow", "Wrap"), ("latency", toString c.convLatency), ("pipeline", "on")]

def exponent (c : Config) : Int := c.outputFormat.width - c.outputFormat.point - 1

def boundName (upper : Bool) : String := if upper then "overflow_limit" else "overflow_min"

def boundNodes (c : Config) (upper : Bool) : List Node :=
  let k := exponent c
  let bp := (-k).toNat
  let name := boundName upper
  [⟨name ++ "_unit", "xbsIndex_r4/Constant",
    [("const", if upper then "1" else if k > 0 then "3" else "-1"),
     ("arith_type", if k > 0 then "Unsigned" else "Signed (2's comp)"),
     ("gui_display_data_type", "Fixed-point"), ("n_bits", toString (max 2 bp)), ("bin_pt","0")]⟩] ++
  (if k > 0 then [⟨name ++ "_bits", "xbsIndex_r4/Concat", [("num_inputs","2")]⟩] else []) ++
  [⟨name ++ "_signed", "xbsIndex_r4/Reinterpret",
    [("force_arith_type","on"), ("arith_type","Signed  (2's comp)"),
     ("force_bin_pt","on"), ("bin_pt",toString bp)]⟩]

def laneNodes (c : Config) (idx : String) : List Node :=
  [⟨"shift" ++ idx, "xbsIndex_r4/Shift",
     [("shift_dir","Left"), ("shift_bits",toString c.lshift)]⟩,
   ⟨"quantize" ++ idx, "xbsIndex_r4/Convert", conversionParameters c⟩] ++
  [false,true].map fun upper =>
    ⟨boundName upper ++ idx, "xbsIndex_r4/Relational",
     [("mode", if upper then "a<=b" else "a>b"), ("latency", toString c.convLatency)]⟩

def outputNodes (c : Config) : List Node :=
  [outerTreeNode c "real_sum", outerTreeNode c "imag_sum"] ++
  (if exponent c > 0 then [⟨"overflow_zeros","xbsIndex_r4/Constant",
    [("const","0"), ("arith_type","Unsigned"), ("gui_display_data_type","Fixed-point"),
     ("n_bits",toString (exponent c)), ("bin_pt","0")]⟩] else []) ++
  boundNodes c false ++ boundNodes c true ++ laneNodes c "1" ++ laneNodes c "2" ++
  [⟨"or_reduce","xbsIndex_r4/Logical",[("logical_function","OR"), ("inputs","4"), ("latency","0")]⟩,
   ⟨"ri_to_c","casper_library_misc/ri_to_c",[]⟩]

def delayBlock (name : String) (n : Nat) (en : Bool) : Node :=
  ⟨name,"xbsIndex_r4/Delay",[("latency",toString n), ("en",setting en)]⟩

def gateBlock (name : String) : Node :=
  ⟨name,"xbsIndex_r4/Logical",[("logical_function","AND"), ("inputs","2"), ("latency","0")]⟩

def sidebandNodes (c : Config) : List Node :=
  (if syncInputLatency c > 0 then [delayBlock "sync_taps" (syncInputLatency c) c.asyncOps] else []) ++
  (if c.asyncOps then
    (if arithmeticLatency c > 0 then
      [delayBlock "dv_filled" (arithmeticLatency c) true, delayBlock "dv_advance" 1 false,
       gateBlock "dv_ready"] else []) ++
    [delayBlock "dv_delay" c.convLatency false, gateBlock "sync_ready"] else []) ++
  [delayBlock "sync_convert" c.convLatency false]

def portNodes (c : Config) : List Node :=
  (inputDeclarations c).map (fun p =>
    ⟨p.1, "built-in/inport", [("Port", toString p.2)]⟩) ++
  (outputDeclarations c).map (fun p =>
    ⟨p.1, "built-in/outport", [("Port", toString p.2)]⟩)

def sourceNodes (c : Config) : List Node :=
  portNodes c ++ sidebandNodes c ++ columnNodes c ++ outputNodes c

def forwardWires (c : Config) : List (String × String) :=
  (List.range c.columnCount).flatMap fun j =>
    if c.busInput then
      [(portRef (if j = 0 then "dbus_in" else columnName (j - 1)) 1,
        portRef (columnName j) 1)]
    else (List.range c.nInputs).flatMap fun i =>
      let source (imag : Bool) : String :=
        if j = 0 then
          portRef ((if imag then "imag" else "real") ++ toString (i + 1)) 1
        else portRef (columnName (j - 1)) (2 * i + if imag then 2 else 1)
      [(source false, portRef (columnName j) (2 * i + 1)),
       (source true, portRef (columnName j) (2 * i + 2))]

def sumWires (c : Config) : List (String × String) :=
  (List.range c.columnCount).flatMap fun j =>
    [(portRef (columnName j) (columnRealSumPort c),
      portRef "real_sum" (sourceSumDestination c j)),
     (portRef (columnName j) (columnImagSumPort c),
      portRef "imag_sum" (sourceSumDestination c j))]

def columnEnableWires (c : Config) : List (String × String) :=
  if c.asyncOps then
    (List.range c.columnCount).map fun j =>
      ("dv_in/1", portRef (columnName j) (columnEnablePort c))
  else []

def backwardChainWires (c : Config) : List (String × String) :=
  (List.range (c.columnCount - 1)).flatMap fun j =>
    if c.busInput then [(portRef (columnName (j + 1)) 2, portRef (columnName j) 2)]
    else (List.range c.nInputs).flatMap fun i =>
      [(portRef (columnName (j + 1)) (2 * c.nInputs + 2 * i + 1),
        portRef (columnName j) (2 * c.nInputs + 2 * i + 1)),
       (portRef (columnName (j + 1)) (2 * c.nInputs + 2 * i + 2),
        portRef (columnName j) (2 * c.nInputs + 2 * i + 2))]

def finalFoldWires (c : Config) : List (String × String) :=
  let name := columnName (c.columnCount - 1)
  if c.busInput then [(portRef name 1, portRef name 2)]
  else (List.range c.nInputs).flatMap fun i =>
    [(portRef name (2 * i + 1), portRef name (2 * c.nInputs + 2 * i + 1)),
     (portRef name (2 * i + 2), portRef name (2 * c.nInputs + 2 * i + 2))]

def backwardWires (c : Config) : List (String × String) :=
  if c.folded then backwardChainWires c ++ finalFoldWires c else []

def boundWires (c : Config) (upper : Bool) : List (String × String) :=
  let name := boundName upper
  if exponent c > 0 then
    [(name ++ "_unit/1", name ++ "_bits/1"), ("overflow_zeros/1",name ++ "_bits/2"),
     (name ++ "_bits/1",name ++ "_signed/1")]
  else [(name ++ "_unit/1",name ++ "_signed/1")]

def comparisonWires (idx : Nat) (upper : Bool) : List (String × String) :=
  let name := boundName upper
  let cmp := name ++ toString idx
  [(name ++ "_signed/1", cmp ++ "/1"), ("shift" ++ toString idx ++ "/1", cmp ++ "/2"),
   (cmp ++ "/1",portRef "or_reduce" (2 * (idx - 1) + if upper then 2 else 1))]

def outputWires (c : Config) : List (String × String) :=
  boundWires c false ++ boundWires c true ++
  comparisonWires 1 false ++ comparisonWires 1 true ++
  comparisonWires 2 false ++ comparisonWires 2 true ++
  [("real_sum/2","shift1/1"), ("imag_sum/2","shift2/1"),
   ("shift1/1","quantize1/1"), ("shift2/1","quantize2/1"),
   ("quantize1/1","ri_to_c/1"), ("quantize2/1","ri_to_c/2"),
   ("or_reduce/1","of_out/1"), ("ri_to_c/1","dout/1")]

def sidebandWires (c : Config) : List (String × String) :=
  let sync := if syncInputLatency c > 0 then "sync_taps/1" else "sync_in/1"
  let valid := if arithmeticLatency c > 0 then "dv_ready/1" else "dv_in/1"
  let port := if c.asyncOps then 2 else 1
  (if syncInputLatency c > 0 then
    [("sync_in/1","sync_taps/1")] ++ (if c.asyncOps then [("dv_in/1","sync_taps/2")] else [])
   else []) ++
  [(sync,portRef "real_sum" port), (sync,portRef "imag_sum" port)] ++
  (if c.asyncOps then
    (if arithmeticLatency c > 0 then
      [("dv_in/1","dv_filled/1"), ("dv_in/1","dv_filled/2"), ("dv_in/1","dv_advance/1"),
       ("dv_filled/1","dv_ready/1"), ("dv_advance/1","dv_ready/2")] else []) ++
    [(valid,"dv_delay/1"), ("dv_delay/1","dv_out/1"), ("dv_in/1","real_sum/1"),
     ("dv_in/1","imag_sum/1"), ("real_sum/1","sync_ready/1"), (valid,"sync_ready/2"),
     ("sync_ready/1","sync_convert/1")]
  else [("real_sum/1","sync_convert/1")]) ++ [("sync_convert/1","sync_out/1")]

def sourceWires (c : Config) : List (String × String) :=
  forwardWires c ++ sumWires c ++ columnEnableWires c ++ backwardWires c ++
    outputWires c ++ sidebandWires c

theorem source_column_count (c : Config) :
    (columnNodes c).length = c.columnCount ∧
    (plannedColumns c).length = c.columnCount := by
  simp [columnNodes, plannedColumns]

theorem drawn_input_width (p : Params) (r : Resolution) (q : ColumnPolicies)
    (j : Nat) (hj : j < (makeConfig p r q).columnCount) :
    ((columnNodes (makeConfig p r q))[j]?).bind (fun node => node.parameters.lookup "input_width") =
      some (toString p.inputWidth) := by
  rw [columnNodes, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hj)]
  rfl

theorem in_range_sum_ports (c : Config) (j : Nat) (hj : j < c.columnCount) :
    sourceSumDestination c j = j + 2 + c.asyncOps.toNat ∧
    sourceSumDestination c j ≤ outerInputArity c := by
  cases h : c.asyncOps <;> simp [sourceSumDestination, outerInputArity, h] <;> omega

theorem distinct_control_ports (c : Config) :
    (outputDeclarations c).map Prod.snd =
      (if c.asyncOps then [1,2,3,4] else [1,2,3]) ∧
    ((outputDeclarations c).map Prod.snd).Nodup := by
  cases h : c.asyncOps <;> cases f : c.validFirst <;> simp [outputDeclarations, h, f]

theorem preserved_control_order (p : Params) (r : Resolution) (q : ColumnPolicies) :
    outputDeclarations (makeConfig p r q) = [("sync_out",1), ("dout",2)] ++
      (if p.asyncSetting = "on" then
        if r.dvPort = some "3" ∧ r.ofPort = some "4" then [("dv_out",3), ("of_out",4)]
        else [("of_out",3), ("dv_out",4)]
       else [("of_out",3)]) := by
  by_cases h : p.asyncSetting = "on" <;> simp [outputDeclarations, makeConfig, validFirst, h]

theorem scalar_input_formats_do_not_change_wires (c : Config) (format : WordFormat) :
    sourceWires { c with inputFormat := format } = sourceWires c := rfl

theorem only_one_lane_absorbs_external_first_stage (c : Config) (h : c.nInputs ≠ 1) :
    outerFirstStageHdl c = "off" := by simp [outerFirstStageHdl, h]

theorem no_backward_wiring_unfolded (c : Config) (h : c.folded = false) :
    backwardWires c = [] := by simp [backwardWires, h]

/- Each graph owns its local names and ports. Subgraphs are indexed by the
   instance name in the owning graph. Concat and Reinterpret are leaves. -/
inductive Drawing where
  | scope (localGraph : Graph) (children : List (String × Drawing))

def roundSize (n : Nat) : Nat → Nat
  | 0 => n
  | s + 1 => (roundSize n s + 1) / 2

def beforeRound (n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => beforeRound n s + roundSize n (s + 1)

def siteName (n : Nat) (base : String) (a : TreeSite) : String :=
  base ++ toString (beforeRound n a.1 + a.2 + 1)

def treeRoot (n : Nat) : ReductionTree → String
  | .leaf i => "din" ++ toString (i + 1)
  | .delay a _ => siteName n "dly" a
  | .add a _ _ => siteName n "addr" a

def treeGated (c : ColumnConfig) : Bool := c.asyncOps && c.addLatency > 0

def stageNode (c : ColumnConfig) (n : Nat) (a : TreeSite) (carry : Bool) : Node :=
  if carry then
    ⟨siteName n "dly" a, "xbsIndex_r4/Delay",
     [("latency",toString c.addLatency), ("en",setting (treeGated c)), ("reg_retiming","on")]⟩
  else
    ⟨siteName n "addr" a, "xbsIndex_r4/AddSub",
     [("latency",toString c.addLatency),
      ("use_behavioral_HDL", if a.1 = 0 then effectiveFirstStageHdl c else setting (laterBehavioral c)),
      ("hw_selection", treeHardware c), ("pipelined","on"), ("use_rpm","on"), ("en",setting (treeGated c))]⟩

def stageNodes (c : ColumnConfig) (n : Nat) : ReductionTree → List Node
  | .leaf _ => []
  | .delay a x => stageNode c n a true :: stageNodes c n x
  | .add a x y => stageNode c n a false :: (stageNodes c n x ++ stageNodes c n y)

def gateWire (c : ColumnConfig) (name : String) (port : Nat) : List (String × String) :=
  if treeGated c then [("dv_in/1",portRef name port)] else []

def stageWires (c : ColumnConfig) (n : Nat) : ReductionTree → List (String × String)
  | .leaf _ => []
  | .delay a x =>
    let d := siteName n "dly" a
    [(portRef (treeRoot n x) 1,portRef d 1)] ++ gateWire c d 2 ++ stageWires c n x
  | .add a x y =>
    let d := siteName n "addr" a
    [(portRef (treeRoot n x) 1,portRef d 1), (portRef (treeRoot n y) 1,portRef d 2)] ++
      gateWire c d 3 ++ stageWires c n x ++ stageWires c n y

def treeGraph (c : ColumnConfig) (n : Nat) : Graph :=
  let tr := makeTree n
  let cycles := tr.height * c.addLatency
  let extras : List Node := if cycles = 0 then
      (if c.asyncOps then [⟨"dv_term","built-in/Terminator",[]⟩] else [])
    else [⟨"sync_delay","xbsIndex_r4/Delay",
      [("latency",toString cycles), ("reg_retiming","on"), ("en", setting (treeGated c))]⟩]
  let links := if cycles = 0 then
      [("sync/1","sync_out/1")] ++ (if c.asyncOps then [("dv_in/1","dv_term/1")] else [])
    else [("sync/1","sync_delay/1"), ("sync_delay/1","sync_out/1")] ++ gateWire c "sync_delay" 2
  ⟨treeInputs n c.asyncOps, ["sync_out","dout"], extras ++ stageNodes c n tr,
   links ++ stageWires c n tr ++ [(portRef (treeRoot n tr) 1,"dout/1")]⟩

def rawCast (name : String) : Node :=
  ⟨name,"xbsIndex_r4/Reinterpret",
    [("force_arith_type","on"), ("arith_type","Unsigned"), ("force_bin_pt","on"), ("bin_pt","0")]⟩

def complexGraph : Graph :=
  ⟨["re","im"], ["c"],
   [rawCast "force_re", rawCast "force_im", ⟨"concat","xbsIndex_r4/Concat",[("num_inputs","2")]⟩],
   [("re/1","force_re/1"), ("im/1","force_im/1"), ("force_re/1","concat/1"),
    ("force_im/1","concat/2"), ("concat/1","c/1")]⟩

/-- bus_create is reached with two fields per lane. -/
def packGraph (n : Nat) : Graph :=
  let ids := List.range (2*n)
  ⟨ids.map (fun i => "in" ++ toString (i+1)), ["bus_out"],
   ⟨"concatenate","xbsIndex_r4/Concat",[("num_inputs",toString (2*n))]⟩ ::
     ids.map (fun i => rawCast ("reinterpret" ++ toString (i+1))),
   ("concatenate/1","bus_out/1") :: ids.flatMap fun i =>
     let r := "reinterpret" ++ toString (i+1)
     [("in" ++ toString (i+1) ++ "/1",r ++ "/1"), (r ++ "/1",portRef "concatenate" (i+1))]⟩

def fieldName (n i : Nat) : String :=
  (if i = 0 then "msb_" else if 2*n-i = 1 then "lsb_" else "") ++ "out" ++ toString (2*n-i)

def expandGraph (c : ColumnConfig) : Graph :=
  let ids := List.range (2*c.size)
  ⟨["bus_in"], ids.map (fieldName c.size),
   ids.flatMap (fun i =>
    let k := toString (2*c.size-i)
    [⟨"slice" ++ k,"xbsIndex_r4/Slice",
      [("boolean_output","off"), ("nbits",toString c.inputFormat.width),
       ("bit1",toString (-((i*c.inputFormat.width : Nat) : Int)))]⟩,
     ⟨"reinterpret" ++ k,"xbsIndex_r4/Reinterpret",
      [("force_arith_type","on"), ("arith_type",if c.inputFormat.signed then "Signed  (2's comp)" else "Unsigned"),
       ("force_bin_pt","on"), ("bin_pt",toString c.inputFormat.point)]⟩]),
   ids.flatMap fun i =>
    let k := toString (2*c.size-i)
    let sl := "slice" ++ k ++ "/1"
    let cast := "reinterpret" ++ k ++ "/1"
    [("bus_in/1",sl), (sl,cast), (cast,portRef (fieldName c.size i) 1)]⟩

def columnDrawing (c : ColumnConfig) : Drawing :=
  .scope (columnGraph c)
    (((List.range c.size).map fun i =>
      (tapName i, Drawing.scope (graph (columnTapConfig c i)) [])) ++
     (if c.busInput then
        [("inbus",.scope (expandGraph c) []), ("outbus",.scope (packGraph c.size) [])] ++
        (if c.doubled then [("inbus_back",.scope (expandGraph c) []),
                            ("outbus_back",.scope (packGraph c.size) [])] else [])
      else []) ++
     (if 1 < c.size then
       [("adder_tree1",.scope (treeGraph c c.size) []), ("adder_tree2",.scope (treeGraph c c.size) [])]
      else []))

def externalTree (c : Config) : ColumnConfig :=
  {outerTreeConfig c with firstStageHdl := outerFirstStageHdl c}

def drawing (c : Config) : Drawing :=
  .scope ⟨(inputDeclarations c).map Prod.fst, (outputDeclarations c).map Prod.fst,
          sourceNodes c, sourceWires c⟩
    (((List.range c.columnCount).map fun j => (columnName j, columnDrawing (columnConfig c j))) ++
     [("real_sum", .scope (treeGraph (externalTree c) c.columnCount) []),
      ("imag_sum", .scope (treeGraph (externalTree c) c.columnCount) []),
      ("ri_to_c", .scope complexGraph [])])

theorem round_counts (n s : Nat) :
    roundSize n 0 = n ∧ roundSize n (s+1) = (roundSize n s+1)/2 ∧
    beforeRound n 0 = 0 ∧ beforeRound n (s+1) = beforeRound n s + roundSize n (s+1) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem tree_endpoints (n i : Nat) (a : TreeSite) (x y : ReductionTree) :
    treeRoot n (.leaf i) = "din" ++ toString (i+1) ∧
    treeRoot n (.delay a x) = siteName n "dly" a ∧
    treeRoot n (.add a x y) = siteName n "addr" a := ⟨rfl,rfl,rfl⟩

theorem complete_subtrees (c : ColumnConfig) (n i : Nat) (a : TreeSite) (x y : ReductionTree) :
    stageNodes c n (.leaf i) = [] ∧ stageWires c n (.leaf i) = [] ∧
    stageNodes c n (.delay a x) = stageNode c n a true :: stageNodes c n x ∧
    stageNodes c n (.add a x y) = stageNode c n a false :: (stageNodes c n x ++ stageNodes c n y) ∧
    stageWires c n (.delay a x) =
      [(portRef (treeRoot n x) 1,portRef (siteName n "dly" a) 1)] ++
        gateWire c (siteName n "dly" a) 2 ++ stageWires c n x ∧
    stageWires c n (.add a x y) =
      [(portRef (treeRoot n x) 1,portRef (siteName n "addr" a) 1),
       (portRef (treeRoot n y) 1,portRef (siteName n "addr" a) 2)] ++
        gateWire c (siteName n "addr" a) 3 ++ stageWires c n x ++ stageWires c n y :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/- Literal interface contracts expose each construction independently. -/

theorem columnName_equation (j : Nat) :
    columnName j =
    (
    "fir_col_async" ++ toString (j + 1)) := rfl

theorem dataPortStart_equation (c : Config) :
    dataPortStart c =
    (
    if c.asyncOps then 3 else 2) := rfl

theorem scalarInputDeclarations_equation (c : Config) :
    scalarInputDeclarations c =
    (
    (List.range c.nInputs).flatMap fun i =>
      [("real" ++ toString (i + 1), dataPortStart c + 2 * i),
       ("imag" ++ toString (i + 1), dataPortStart c + 2 * i + 1)]) := rfl

theorem inputDeclarations_equation (c : Config) :
    inputDeclarations c =
    (
    [("sync_in", 1)] ++ (if c.asyncOps then [("dv_in", 2)] else []) ++
      (if c.busInput then [("dbus_in", dataPortStart c)]
       else scalarInputDeclarations c)) := rfl

theorem outputDeclarations_equation (c : Config) :
    outputDeclarations c =
    (
    [("sync_out", 1), ("dout", 2)] ++
    if c.asyncOps then
      if c.validFirst then [("dv_out", 3), ("of_out", 4)] else [("of_out", 3), ("dv_out", 4)]
    else [("of_out", 3)]) := rfl

theorem sourceSumDestination_equation (c : Config) (j : Nat) :
    sourceSumDestination c j =
    (
    if c.asyncOps then j + 3 else j + 2) := rfl

theorem outerInputArity_equation (c : Config) :
    outerInputArity c =
    (
    c.columnCount + if c.asyncOps then 2 else 1) := rfl

theorem columnRealSumPort_equation (c : Config) :
    columnRealSumPort c =
    (
    if c.busInput then (if c.folded then 3 else 2)
    else if c.folded then 4 * c.nInputs + 1 else 2 * c.nInputs + 1) := rfl

theorem columnImagSumPort_equation (c : Config) :
    columnImagSumPort c =
    (
    columnRealSumPort c + 1) := rfl

theorem columnEnablePort_equation (c : Config) :
    columnEnablePort c =
    (
    if c.busInput then (if c.folded then 3 else 2)
    else if c.folded then 4 * c.nInputs + 1 else 2 * c.nInputs + 1) := rfl

theorem removeOldValidity_equation (r : Resolution) (asyncOps : Bool) :
    removeOldValidity r asyncOps =
    (
    !asyncOps && r.dvPort.isSome) := rfl

theorem serializedGroup_equation (c : Config) (j : Nat) :
    serializedGroup c j =
    (
    (coefficientGroup c j).map (expressionFor c.coeffClass)) := rfl

theorem plannedColumns_equation (c : Config) :
    plannedColumns c =
    (
    (List.range c.columnCount).map (columnConfig c)) := rfl

theorem columnNodes_equation (c : Config) :
    columnNodes c =
    (
    (List.range c.columnCount).map fun j =>
      ⟨columnName j, "casper_library_downconverter/fir_col_async",
        [("n_inputs", toString c.nInputs),
         ("coeff", reprStr (serializedGroup c j)),
         ("mult_latency", toString c.multLatency),
         ("add_latency", toString c.addLatency),
         ("coeff_bit_width", toString c.coeffFormat.width),
         ("coeff_bin_pt", toString c.coeffFormat.point),
         ("adder_imp", c.adderImplementation), ("first_stage_hdl", c.absorbAdders),
         ("async", if c.asyncOps then "on" else "off"),
         ("dbl", if c.folded then "on" else "off"),
         ("bus_input", if c.busInput then "on" else "off"),
         ("input_width", toString c.inputWidth),
         ("input_bp", toString c.inputFormat.point),
         ("input_type", if c.inputFormat.signed then "Signed" else "Unsigned")]⟩) := rfl

theorem outerTreeNode_equation (c : Config) (name : String) :
    outerTreeNode c name =
    (
    ⟨name, "casper_library_misc/adder_tree",
      [("n_inputs", toString c.columnCount), ("csp_latency", toString c.addLatency),
       ("dvalid_en", if c.asyncOps then "on" else "off"),
       ("adder_imp", c.adderImplementation),
       ("first_stage_hdl", outerFirstStageHdl c)]⟩) := rfl

theorem conversionParameters_equation (c : Config) :
    conversionParameters c =
    (
    [("n_bits", toString c.outputFormat.width), ("bin_pt", toString c.outputFormat.point),
     ("arith_type", "Signed  (2's comp)"), ("quantization", c.menu.label),
     ("overflow", "Wrap"), ("latency", toString c.convLatency), ("pipeline", "on")]) := rfl

theorem exponent_equation (c : Config) :
    exponent c =
    (
    c.outputFormat.width - c.outputFormat.point - 1) := rfl

theorem boundName_equation (upper : Bool) :
    boundName upper =
    (
    if upper then "overflow_limit" else "overflow_min") := rfl

theorem boundNodes_equation (c : Config) (upper : Bool) :
    boundNodes c upper =
    (
    let k := exponent c
    let bp := (-k).toNat
    let name := boundName upper
    [⟨name ++ "_unit", "xbsIndex_r4/Constant",
      [("const", if upper then "1" else if k > 0 then "3" else "-1"),
       ("arith_type", if k > 0 then "Unsigned" else "Signed (2's comp)"),
       ("gui_display_data_type", "Fixed-point"), ("n_bits", toString (max 2 bp)), ("bin_pt","0")]⟩] ++
    (if k > 0 then [⟨name ++ "_bits", "xbsIndex_r4/Concat", [("num_inputs","2")]⟩] else []) ++
    [⟨name ++ "_signed", "xbsIndex_r4/Reinterpret",
      [("force_arith_type","on"), ("arith_type","Signed  (2's comp)"),
       ("force_bin_pt","on"), ("bin_pt",toString bp)]⟩]) := rfl

theorem laneNodes_equation (c : Config) (idx : String) :
    laneNodes c idx =
    (
    [⟨"shift" ++ idx, "xbsIndex_r4/Shift",
       [("shift_dir","Left"), ("shift_bits",toString c.lshift)]⟩,
     ⟨"quantize" ++ idx, "xbsIndex_r4/Convert", conversionParameters c⟩] ++
    [false,true].map fun upper =>
      ⟨boundName upper ++ idx, "xbsIndex_r4/Relational",
       [("mode", if upper then "a<=b" else "a>b"), ("latency", toString c.convLatency)]⟩) := rfl

theorem outputNodes_equation (c : Config) :
    outputNodes c =
    (
    [outerTreeNode c "real_sum", outerTreeNode c "imag_sum"] ++
    (if exponent c > 0 then [⟨"overflow_zeros","xbsIndex_r4/Constant",
      [("const","0"), ("arith_type","Unsigned"), ("gui_display_data_type","Fixed-point"),
       ("n_bits",toString (exponent c)), ("bin_pt","0")]⟩] else []) ++
    boundNodes c false ++ boundNodes c true ++ laneNodes c "1" ++ laneNodes c "2" ++
    [⟨"or_reduce","xbsIndex_r4/Logical",[("logical_function","OR"), ("inputs","4"), ("latency","0")]⟩,
     ⟨"ri_to_c","casper_library_misc/ri_to_c",[]⟩]) := rfl

theorem delayBlock_equation (name : String) (n : Nat) (en : Bool) :
    delayBlock name n en =
    (
    ⟨name,"xbsIndex_r4/Delay",[("latency",toString n), ("en",setting en)]⟩) := rfl

theorem gateBlock_equation (name : String) :
    gateBlock name =
    (
    ⟨name,"xbsIndex_r4/Logical",[("logical_function","AND"), ("inputs","2"), ("latency","0")]⟩) := rfl

theorem sidebandNodes_equation (c : Config) :
    sidebandNodes c =
    (
    (if syncInputLatency c > 0 then [delayBlock "sync_taps" (syncInputLatency c) c.asyncOps] else []) ++
    (if c.asyncOps then
      (if arithmeticLatency c > 0 then
        [delayBlock "dv_filled" (arithmeticLatency c) true, delayBlock "dv_advance" 1 false,
         gateBlock "dv_ready"] else []) ++
      [delayBlock "dv_delay" c.convLatency false, gateBlock "sync_ready"] else []) ++
    [delayBlock "sync_convert" c.convLatency false]) := rfl

theorem portNodes_equation (c : Config) :
    portNodes c =
    (
    (inputDeclarations c).map (fun p =>
      ⟨p.1, "built-in/inport", [("Port", toString p.2)]⟩) ++
    (outputDeclarations c).map (fun p =>
      ⟨p.1, "built-in/outport", [("Port", toString p.2)]⟩)) := rfl

theorem sourceNodes_equation (c : Config) :
    sourceNodes c =
    (
    portNodes c ++ sidebandNodes c ++ columnNodes c ++ outputNodes c) := rfl

theorem forwardWires_equation (c : Config) :
    forwardWires c =
    (
    (List.range c.columnCount).flatMap fun j =>
      if c.busInput then
        [(portRef (if j = 0 then "dbus_in" else columnName (j - 1)) 1,
          portRef (columnName j) 1)]
      else (List.range c.nInputs).flatMap fun i =>
        let source (imag : Bool) : String :=
          if j = 0 then
            portRef ((if imag then "imag" else "real") ++ toString (i + 1)) 1
          else portRef (columnName (j - 1)) (2 * i + if imag then 2 else 1)
        [(source false, portRef (columnName j) (2 * i + 1)),
         (source true, portRef (columnName j) (2 * i + 2))]) := rfl

theorem sumWires_equation (c : Config) :
    sumWires c =
    (
    (List.range c.columnCount).flatMap fun j =>
      [(portRef (columnName j) (columnRealSumPort c),
        portRef "real_sum" (sourceSumDestination c j)),
       (portRef (columnName j) (columnImagSumPort c),
        portRef "imag_sum" (sourceSumDestination c j))]) := rfl

theorem columnEnableWires_equation (c : Config) :
    columnEnableWires c =
    (
    if c.asyncOps then
      (List.range c.columnCount).map fun j =>
        ("dv_in/1", portRef (columnName j) (columnEnablePort c))
    else []) := rfl

theorem backwardChainWires_equation (c : Config) :
    backwardChainWires c =
    (
    (List.range (c.columnCount - 1)).flatMap fun j =>
      if c.busInput then [(portRef (columnName (j + 1)) 2, portRef (columnName j) 2)]
      else (List.range c.nInputs).flatMap fun i =>
        [(portRef (columnName (j + 1)) (2 * c.nInputs + 2 * i + 1),
          portRef (columnName j) (2 * c.nInputs + 2 * i + 1)),
         (portRef (columnName (j + 1)) (2 * c.nInputs + 2 * i + 2),
          portRef (columnName j) (2 * c.nInputs + 2 * i + 2))]) := rfl

theorem finalFoldWires_equation (c : Config) :
    finalFoldWires c =
    (
    let name := columnName (c.columnCount - 1)
    if c.busInput then [(portRef name 1, portRef name 2)]
    else (List.range c.nInputs).flatMap fun i =>
      [(portRef name (2 * i + 1), portRef name (2 * c.nInputs + 2 * i + 1)),
       (portRef name (2 * i + 2), portRef name (2 * c.nInputs + 2 * i + 2))]) := rfl

theorem backwardWires_equation (c : Config) :
    backwardWires c =
    (
    if c.folded then backwardChainWires c ++ finalFoldWires c else []) := rfl

theorem boundWires_equation (c : Config) (upper : Bool) :
    boundWires c upper =
    (
    let name := boundName upper
    if exponent c > 0 then
      [(name ++ "_unit/1", name ++ "_bits/1"), ("overflow_zeros/1",name ++ "_bits/2"),
       (name ++ "_bits/1",name ++ "_signed/1")]
    else [(name ++ "_unit/1",name ++ "_signed/1")]) := rfl

theorem comparisonWires_equation (idx : Nat) (upper : Bool) :
    comparisonWires idx upper =
    (
    let name := boundName upper
    let cmp := name ++ toString idx
    [(name ++ "_signed/1", cmp ++ "/1"), ("shift" ++ toString idx ++ "/1", cmp ++ "/2"),
     (cmp ++ "/1",portRef "or_reduce" (2 * (idx - 1) + if upper then 2 else 1))]) := rfl

theorem outputWires_equation (c : Config) :
    outputWires c =
    (
    boundWires c false ++ boundWires c true ++
    comparisonWires 1 false ++ comparisonWires 1 true ++
    comparisonWires 2 false ++ comparisonWires 2 true ++
    [("real_sum/2","shift1/1"), ("imag_sum/2","shift2/1"),
     ("shift1/1","quantize1/1"), ("shift2/1","quantize2/1"),
     ("quantize1/1","ri_to_c/1"), ("quantize2/1","ri_to_c/2"),
     ("or_reduce/1","of_out/1"), ("ri_to_c/1","dout/1")]) := rfl

theorem sidebandWires_equation (c : Config) :
    sidebandWires c =
    (
    let sync := if syncInputLatency c > 0 then "sync_taps/1" else "sync_in/1"
    let valid := if arithmeticLatency c > 0 then "dv_ready/1" else "dv_in/1"
    let port := if c.asyncOps then 2 else 1
    (if syncInputLatency c > 0 then
      [("sync_in/1","sync_taps/1")] ++ (if c.asyncOps then [("dv_in/1","sync_taps/2")] else [])
     else []) ++
    [(sync,portRef "real_sum" port), (sync,portRef "imag_sum" port)] ++
    (if c.asyncOps then
      (if arithmeticLatency c > 0 then
        [("dv_in/1","dv_filled/1"), ("dv_in/1","dv_filled/2"), ("dv_in/1","dv_advance/1"),
         ("dv_filled/1","dv_ready/1"), ("dv_advance/1","dv_ready/2")] else []) ++
      [(valid,"dv_delay/1"), ("dv_delay/1","dv_out/1"), ("dv_in/1","real_sum/1"),
       ("dv_in/1","imag_sum/1"), ("real_sum/1","sync_ready/1"), (valid,"sync_ready/2"),
       ("sync_ready/1","sync_convert/1")]
    else [("real_sum/1","sync_convert/1")]) ++ [("sync_convert/1","sync_out/1")]) := rfl

theorem sourceWires_equation (c : Config) :
    sourceWires c =
    (
    forwardWires c ++ sumWires c ++ columnEnableWires c ++ backwardWires c ++
      outputWires c ++ sidebandWires c) := rfl

theorem siteName_equation (n : Nat) (base : String) (a : TreeSite) :
    siteName n base a =
    (
    base ++ toString (beforeRound n a.1 + a.2 + 1)) := rfl

theorem treeGated_equation (c : ColumnConfig) :
    treeGated c =
    (
    c.asyncOps && c.addLatency > 0) := rfl

theorem stageNode_equation (c : ColumnConfig) (n : Nat) (a : TreeSite) (carry : Bool) :
    stageNode c n a carry =
    (
    if carry then
      ⟨siteName n "dly" a, "xbsIndex_r4/Delay",
       [("latency",toString c.addLatency), ("en",setting (treeGated c)), ("reg_retiming","on")]⟩
    else
      ⟨siteName n "addr" a, "xbsIndex_r4/AddSub",
       [("latency",toString c.addLatency),
        ("use_behavioral_HDL", if a.1 = 0 then effectiveFirstStageHdl c else setting (laterBehavioral c)),
        ("hw_selection", treeHardware c), ("pipelined","on"), ("use_rpm","on"), ("en",setting (treeGated c))]⟩) := rfl

theorem gateWire_equation (c : ColumnConfig) (name : String) (port : Nat) :
    gateWire c name port =
    (
    if treeGated c then [("dv_in/1",portRef name port)] else []) := rfl

theorem treeGraph_equation (c : ColumnConfig) (n : Nat) :
    treeGraph c n =
    (
    let tr := makeTree n
    let cycles := tr.height * c.addLatency
    let extras : List Node := if cycles = 0 then
        (if c.asyncOps then [⟨"dv_term","built-in/Terminator",[]⟩] else [])
      else [⟨"sync_delay","xbsIndex_r4/Delay",
        [("latency",toString cycles), ("reg_retiming","on"), ("en", setting (treeGated c))]⟩]
    let links := if cycles = 0 then
        [("sync/1","sync_out/1")] ++ (if c.asyncOps then [("dv_in/1","dv_term/1")] else [])
      else [("sync/1","sync_delay/1"), ("sync_delay/1","sync_out/1")] ++ gateWire c "sync_delay" 2
    ⟨treeInputs n c.asyncOps, ["sync_out","dout"], extras ++ stageNodes c n tr,
     links ++ stageWires c n tr ++ [(portRef (treeRoot n tr) 1,"dout/1")]⟩) := rfl

theorem rawCast_equation (name : String) :
    rawCast name =
    (
    ⟨name,"xbsIndex_r4/Reinterpret",
      [("force_arith_type","on"), ("arith_type","Unsigned"), ("force_bin_pt","on"), ("bin_pt","0")]⟩) := rfl

theorem complexGraph_equation :
    complexGraph  =
    (
    ⟨["re","im"], ["c"],
     [rawCast "force_re", rawCast "force_im", ⟨"concat","xbsIndex_r4/Concat",[("num_inputs","2")]⟩],
     [("re/1","force_re/1"), ("im/1","force_im/1"), ("force_re/1","concat/1"),
      ("force_im/1","concat/2"), ("concat/1","c/1")]⟩) := rfl

theorem packGraph_equation (n : Nat) :
    packGraph n =
    (
    let ids := List.range (2*n)
    ⟨ids.map (fun i => "in" ++ toString (i+1)), ["bus_out"],
     ⟨"concatenate","xbsIndex_r4/Concat",[("num_inputs",toString (2*n))]⟩ ::
       ids.map (fun i => rawCast ("reinterpret" ++ toString (i+1))),
     ("concatenate/1","bus_out/1") :: ids.flatMap fun i =>
       let r := "reinterpret" ++ toString (i+1)
       [("in" ++ toString (i+1) ++ "/1",r ++ "/1"), (r ++ "/1",portRef "concatenate" (i+1))]⟩) := rfl

theorem fieldName_equation (n i : Nat) :
    fieldName n i =
    (
    (if i = 0 then "msb_" else if 2*n-i = 1 then "lsb_" else "") ++ "out" ++ toString (2*n-i)) := rfl

theorem expandGraph_equation (c : ColumnConfig) :
    expandGraph c =
    (
    let ids := List.range (2*c.size)
    ⟨["bus_in"], ids.map (fieldName c.size),
     ids.flatMap (fun i =>
      let k := toString (2*c.size-i)
      [⟨"slice" ++ k,"xbsIndex_r4/Slice",
        [("boolean_output","off"), ("nbits",toString c.inputFormat.width),
         ("bit1",toString (-((i*c.inputFormat.width : Nat) : Int)))]⟩,
       ⟨"reinterpret" ++ k,"xbsIndex_r4/Reinterpret",
        [("force_arith_type","on"), ("arith_type",if c.inputFormat.signed then "Signed  (2's comp)" else "Unsigned"),
         ("force_bin_pt","on"), ("bin_pt",toString c.inputFormat.point)]⟩]),
     ids.flatMap fun i =>
      let k := toString (2*c.size-i)
      let sl := "slice" ++ k ++ "/1"
      let cast := "reinterpret" ++ k ++ "/1"
      [("bus_in/1",sl), (sl,cast), (cast,portRef (fieldName c.size i) 1)]⟩) := rfl

theorem columnDrawing_equation (c : ColumnConfig) :
    columnDrawing c =
    (
    .scope (columnGraph c)
      (((List.range c.size).map fun i =>
        (tapName i, Drawing.scope (graph (columnTapConfig c i)) [])) ++
       (if c.busInput then
          [("inbus",.scope (expandGraph c) []), ("outbus",.scope (packGraph c.size) [])] ++
          (if c.doubled then [("inbus_back",.scope (expandGraph c) []),
                              ("outbus_back",.scope (packGraph c.size) [])] else [])
        else []) ++
       (if 1 < c.size then
         [("adder_tree1",.scope (treeGraph c c.size) []), ("adder_tree2",.scope (treeGraph c c.size) [])]
        else []))) := rfl

theorem externalTree_equation (c : Config) :
    externalTree c =
    (
    {outerTreeConfig c with firstStageHdl := outerFirstStageHdl c}) := rfl

theorem drawing_equation (c : Config) :
    drawing c =
    (
    .scope ⟨(inputDeclarations c).map Prod.fst, (outputDeclarations c).map Prod.fst,
            sourceNodes c, sourceWires c⟩
      (((List.range c.columnCount).map fun j => (columnName j, columnDrawing (columnConfig c j))) ++
       [("real_sum", .scope (treeGraph (externalTree c) c.columnCount) []),
        ("imag_sum", .scope (treeGraph (externalTree c) c.columnCount) []),
        ("ri_to_c", .scope complexGraph [])])) := rfl

theorem maskDefaults_equation (resolvedTenth : Fixed) :
    maskDefaults resolvedTenth =
    (
    ⟨0, [resolvedTenth], 8, 7, "Round  (unbiased: +/- Inf)", 1, 2, 2,
      25, 24, 1, "on", "DSP48", "off", "off", 0, 0, "Signed", {}, true, true, true, true, true, true, true⟩) := rfl

theorem fallbackDefaults_equation (resolvedTenth : Fixed) :
    fallbackDefaults resolvedTenth =
    (
    { maskDefaults resolvedTenth with
      nInputs := 1
      inputWidth := 16
      inputType := "Unsigned" }) := rfl

theorem validFirst_equation (r : Resolution) (asyncOps : Bool) :
    validFirst r asyncOps =
    (
    asyncOps && r.dvPort == some "3" && r.ofPort == some "4") := rfl

theorem menuSpace_equation (c : Char) :
    menuSpace c =
    (
    c.toNat == 32 || (9 ≤ c.toNat && c.toNat ≤ 13)) := rfl

theorem menuKey_equation (s : String) :
    menuKey s =
    (
    String.ofList (collapseSpaces s.toList false false)) := rfl

theorem parseMenu_equation (s : String) :
    parseMenu s =
    (
    if s = "Round  (unbiased: +/- Inf)" then some .away else
    match menuKey s with
    | "truncate" => some .truncate
    | "round (unbiased: +/- inf)" => some .away
    | "round (unbiased: even values)" => some .even
    | _ => none) := rfl

theorem childClass_equation (s : String) :
    childClass s =
    (
    if s = "int64" ∨ s = "uint64" then s else "double") := rfl

theorem sourceColumnCount_equation (p : Params) :
    sourceColumnCount p =
    (
    p.coefficients.length / p.nInputs.toNat) := rfl

theorem resolvedColumnCount_equation (p : Params) :
    resolvedColumnCount p =
    (
    if foldedFor p then sourceColumnCount p / 2 else sourceColumnCount p) := rfl

theorem makeConfig_equation (p : Params) (r : Resolution) (policies : ColumnPolicies) :
    makeConfig p r policies =
    (
    { nInputs := p.nInputs.toNat
      coefficients := p.coefficients
      coeffClass := childClass p.tags.coeff
      validFirst := validFirst r (p.asyncSetting == "on")
      menu := (parseMenu p.quantization).getD .truncate
      folded := foldedFor p
      columnCount := resolvedColumnCount p
      addLatency := p.addLatency.toNat
      multLatency := p.multLatency.toNat
      convLatency := p.convLatency.toNat
      coeffFormat := ⟨p.coeffBitWidth.toNat, p.coeffBinPt, true⟩
      outputFormat := ⟨p.outputWidth.toNat, p.outputBinPt, true⟩
      inputWidth := p.inputWidth
      inputFormat := ⟨p.inputWidth.toNat, p.inputBinPt, p.inputType == "Signed"⟩
      lshift := p.lshift.toNat
      asyncOps := p.asyncSetting == "on"
      busInput := p.busSetting == "on"
      absorbAdders := p.absorbAdders
      adderImplementation := p.adderImplementation
      quantizationRequested := p.quantization
      policies := policies
      columnPolicy := fun _ => policies
      outerSumPolicy := policies.sum }) := rfl

theorem wide_equation (p : Params) :
    wide p =
    (
    if p.tags.coeff = "int64" ∨ p.tags.coeff = "uint64" then
      p.coefficients.any fun x => needsWords (columnFactor p.tags.coeff x)
    else false) := rfl

theorem coefficientGroup_equation (c : Config) (j : Nat) :
    coefficientGroup c j =
    (
    ((c.coefficients.drop (j * c.nInputs)).take c.nInputs).reverse) := rfl

theorem columnConfig_equation (c : Config) (j : Nat) :
    columnConfig c j =
    (
    { coefficients := coefficientGroup c j
      addLatency := c.addLatency
      multLatency := c.multLatency
      coeffFormat := c.coeffFormat
      coeffClass := c.coeffClass
      requestedAdd := some c.addLatency
      asyncOps := c.asyncOps
      busInput := c.busInput
      doubled := c.folded
      inputFormat := c.inputFormat
      firstStageHdl := c.absorbAdders
      adderImplementation := c.adderImplementation
      policies := c.columnPolicy j }) := rfl

theorem outerTreeConfig_equation (c : Config) :
    outerTreeConfig c =
    (
    { columnConfig c 0 with
      policies := { (columnConfig c 0).policies with sum := c.outerSumPolicy } }) := rfl

theorem outerFirstStageHdl_equation (c : Config) :
    outerFirstStageHdl c =
    (
    if c.nInputs = 1 then c.absorbAdders else "off") := rfl

theorem syncInputLatency_equation (c : Config) :
    syncInputLatency c =
    (
    c.multLatency + (makeTree c.nInputs).height * c.addLatency +
      if c.folded then c.addLatency else 0) := rfl

theorem outerTreeLatency_equation (c : Config) :
    outerTreeLatency c =
    (
    (makeTree c.columnCount).height * c.addLatency) := rfl

theorem arithmeticLatency_equation (c : Config) :
    arithmeticLatency c =
    (
    syncInputLatency c + outerTreeLatency c) := rfl

theorem nominalLatency_equation (c : Config) :
    nominalLatency c =
    (
    arithmeticLatency c + c.convLatency) := rfl

end CasperLean.DecFirAsync
