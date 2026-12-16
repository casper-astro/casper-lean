import CasperLean.Blocks.DecFirAsync

/-!
# Column bypass and transport composition

The family transport representation and the accepted column's bypass registers
describe the same stored values. These theorems close that bridge by commuting
the appropriate pair projection with the executable register recurrence. They
cover arbitrary initialization and arbitrary control/data histories, including
bus decode/repack at each physical column boundary.
-/

namespace CasperLean.DecFirAsync

open CasperLean.FirTapAsync
open CasperLean.FirColAsync

def backwardPair (frame : Frame) : Pair := ⟨frame.c, frame.d⟩

theorem column_forward_lane_is_transport (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t : Nat)
    (hj : j < c.columnCount) :
    directPair ((tapOutputs (columnConfig c j) (columnInitial c initial j) dv
      (columnSignals c initial dv input j) i t).bypass) =
      (wirePort c initial.transport dv input (j + 1) t).lanes i := by
  have ht := (pipeOut_map directPair 1
    ((columnInitial c initial j).taps i).bypass
    (enable (columnTapConfig (columnConfig c j) i) dv)
    (fun u => tapInput (columnConfig c j) (columnSignals c initial dv input j u) i)
    t).symm
  have hw := (pipeOut_map (fun sample : WireSample => sample.lanes i) 1
    (wireInitial initial.transport j) (activeEnable c dv)
    (fun u => decodePort (columnConfig c j)
      (wirePort c initial.transport dv input j u)) t).symm
  change directPair (pipeOut 1 ((columnInitial c initial j).taps i).bypass
    (enable (columnTapConfig (columnConfig c j) i) dv)
    (fun u => tapInput (columnConfig c j) (columnSignals c initial dv input j u) i) t) = _
  rw [ht]
  simp only [wirePort, stageColumn_front c j hj, encodePort]
  rw [hw, tap_enable_matches_child]
  rfl

/-- Every forward scalar lane is precisely the corresponding accepted child
register output; no child-output equality is assumed. -/
theorem column_forward_wiring (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t : Nat)
    (hj : j < c.columnCount) :
    (executeColumns c initial dv input j t).front =
      (List.range (columnConfig c j).size).map
        (fun i => (wirePort c initial.transport dv input (j + 1) t).lanes i) := by
  simp only [executeColumns, executeColumn]
  apply List.map_congr_left
  intro i _
  exact column_forward_lane_is_transport c initial dv input j i t hj

/-- The packed port is built from those same bypass outputs, using the
accepted child's actual MSB-first concatenation and modular bit encoding. -/
theorem column_forward_packed_wiring (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t : Nat)
    (hj : j < c.columnCount) :
    packedPairs (columnConfig c j).inputFormat
      (executeColumns c initial dv input j t).front =
      (wirePort c initial.transport dv input (j + 1) t).bits := by
  rw [column_forward_wiring c initial dv input j t hj]
  simp only [wirePort, stageColumn_front c j hj, encodePort]

theorem column_backward_lane_is_transport (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t : Nat)
    (hj : j < c.columnCount) (hi : i < (columnConfig c j).size) :
    backwardPair ((tapOutputs (columnConfig c j) (columnInitial c initial j) dv
      (columnSignals c initial dv input j)
      (reverseLane (columnConfig c j).size i) t).bypass) =
      (wirePort c initial.transport dv input (backwardStage c j + 1) t).lanes i := by
  have hr := reverse_lane_involution (columnConfig c j).size i hi
  have ht := (pipeOut_map backwardPair 1
    ((columnInitial c initial j).taps (reverseLane (columnConfig c j).size i)).bypass
    (enable (columnTapConfig (columnConfig c j)
      (reverseLane (columnConfig c j).size i)) dv)
    (fun u => tapInput (columnConfig c j) (columnSignals c initial dv input j u)
      (reverseLane (columnConfig c j).size i)) t).symm
  have hw := (pipeOut_map (fun sample : WireSample => sample.lanes i) 1
    (wireInitial initial.transport (backwardStage c j)) (activeEnable c dv)
    (fun u => decodePort (columnConfig c j)
      (wirePort c initial.transport dv input (backwardStage c j) u)) t).symm
  change backwardPair (pipeOut 1
    ((columnInitial c initial j).taps (reverseLane (columnConfig c j).size i)).bypass
    (enable (columnTapConfig (columnConfig c j)
      (reverseLane (columnConfig c j).size i)) dv)
    (fun u => tapInput (columnConfig c j) (columnSignals c initial dv input j u)
      (reverseLane (columnConfig c j).size i)) t) = _
  rw [ht]
  simp only [wirePort, stageColumn_back c j hj, encodePort]
  rw [hw, tap_enable_matches_child]
  simp only [backwardPair, columnInitial, tapInput, hr, wireInitial, decodePort]
  rfl

/-- The double reversal in the accepted doubled column cancels: its public
backward lane order equals the transport's public lane order. -/
theorem column_backward_wiring (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t : Nat)
    (hj : j < c.columnCount) (hf : c.folded = true) :
    (executeColumns c initial dv input j t).back =
      (List.range (columnConfig c j).size).map
        (fun i => (wirePort c initial.transport dv input
          (backwardStage c j + 1) t).lanes i) := by
  have hd : (columnConfig c j).doubled = true := hf
  simp only [executeColumns, executeColumn, hd, ↓reduceIte]
  apply List.map_congr_left
  intro i hi
  exact column_backward_lane_is_transport c initial dv input j i t hj
    (List.mem_range.mp hi)

theorem column_backward_packed_wiring (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t : Nat)
    (hj : j < c.columnCount) (hf : c.folded = true) :
    packedPairs (columnConfig c j).inputFormat
      (executeColumns c initial dv input j t).back =
      (wirePort c initial.transport dv input (backwardStage c j + 1) t).bits := by
  rw [column_backward_wiring c initial dv input j t hj hf]
  simp only [wirePort, stageColumn_back c j hj, encodePort]

/-- The next column's packed input is exactly the preceding column's packed
output. This establishes a live child-composition edge for all clock histories. -/
theorem adjacent_forward_bus_connection (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t : Nat)
    (hj : j + 1 < c.columnCount) :
    (columnSignals c initial dv input (j + 1) t).frontBus =
      packedPairs (columnConfig c j).inputFormat
        (executeColumns c initial dv input j t).front := by
  exact (column_forward_packed_wiring c initial dv input j t (by omega)).symm

/-- On the scalar interface, the next column decodes the preceding column's
forward output lanes directly, preserving their order and identity. -/
theorem adjacent_forward_scalar_connection (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t : Nat)
    (hj : j + 1 < c.columnCount) (hb : c.busInput = false) :
    (executeColumns c initial dv input j t).front =
      (List.range (columnConfig c j).size).map (fun i =>
        inputPair (columnConfig c (j + 1))
          (columnSignals c initial dv input (j + 1) t) false i) := by
  have h := column_forward_wiring c initial dv input j t (by omega)
  simpa only [inputPair, columnConfig, hb, Bool.false_eq_true, ↓reduceIte,
    columnSignals, toColumnInput] using h

/-- Backward bus edges run from column j+1 to column j. -/
theorem adjacent_backward_bus_connection (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t : Nat)
    (hj : j + 1 < c.columnCount) (hf : c.folded = true) :
    (columnSignals c initial dv input j t).backBus =
      packedPairs (columnConfig c (j + 1)).inputFormat
        (executeColumns c initial dv input (j + 1) t).back := by
  rw [column_backward_packed_wiring c initial dv input (j + 1) t hj hf]
  change (wirePort c initial.transport dv input (backwardStage c j) t).bits = _
  rw [folded_adjacent_feedback c j hj]

theorem adjacent_backward_scalar_connection (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t : Nat)
    (hj : j + 1 < c.columnCount) (hf : c.folded = true) (hb : c.busInput = false) :
    (executeColumns c initial dv input (j + 1) t).back =
      (List.range (columnConfig c (j + 1)).size).map (fun i =>
        inputPair (columnConfig c j) (columnSignals c initial dv input j t) true i) := by
  rw [column_backward_wiring c initial dv input (j + 1) t hj hf]
  simp only [inputPair, columnConfig, hb, Bool.false_eq_true, ↓reduceIte,
    columnSignals, toColumnInput]
  rw [folded_adjacent_feedback c j hj]

/-- Last-column forward output feeds the last-column backward input. -/
theorem final_fold_bus_connection (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (t : Nat)
    (hc : 0 < c.columnCount) :
    (columnSignals c initial dv input (c.columnCount - 1) t).backBus =
      packedPairs (columnConfig c (c.columnCount - 1)).inputFormat
        (executeColumns c initial dv input (c.columnCount - 1) t).front := by
  rw [column_forward_packed_wiring c initial dv input (c.columnCount - 1) t (by omega)]
  change (wirePort c initial.transport dv input
    (backwardStage c (c.columnCount - 1)) t).bits = _
  rw [folded_last_feedback c hc]
  have he : c.columnCount - 1 + 1 = c.columnCount := by omega
  rw [he]

theorem final_fold_scalar_connection (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (t : Nat)
    (hc : 0 < c.columnCount) (hb : c.busInput = false) :
    (executeColumns c initial dv input (c.columnCount - 1) t).front =
      (List.range (columnConfig c (c.columnCount - 1)).size).map (fun i =>
        inputPair (columnConfig c (c.columnCount - 1))
          (columnSignals c initial dv input (c.columnCount - 1) t) true i) := by
  rw [column_forward_wiring c initial dv input (c.columnCount - 1) t (by omega)]
  simp only [inputPair, columnConfig, hb, Bool.false_eq_true, ↓reduceIte,
    columnSignals, toColumnInput]
  rw [folded_last_feedback c hc]
  have he : c.columnCount - 1 + 1 = c.columnCount := by omega
  rw [he]

/-- Successful resolved parameters provide all concrete child shapes used by
the wiring bridge. No unexplained equal-size child hypothesis is necessary. -/
theorem resolved_child_shapes (maskType : String) (p : Params) (r : Resolution)
    (policies : ColumnPolicies) (c : Config)
    (h : resolve maskType p r policies = .ok (.active c)) :
    0 < c.nInputs ∧ 0 < c.columnCount ∧
      ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs := by
  refine ⟨active_resolution_positive_lanes maskType p r policies c h,
    active_resolution_positive_columns maskType p r policies c h, ?_⟩
  intro j hj
  exact column_size_of_available_group c j
    (active_resolution_complete_groups maskType p r policies c h j hj)

theorem independently_resolved_policy_shape (maskType : String) (p : Params)
    (r : Resolution) (columns : Nat → ColumnPolicies) (outer : TreeSite → SumPolicies)
    (c : Config) (h : resolvePolicies maskType p r columns outer = .ok (.active c)) :
    0 < c.nInputs ∧ 0 < c.columnCount ∧
      ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs := by
  cases hs : resolve maskType p r (columns 0) with
  | error e => simp [resolvePolicies, hs] at h
  | ok result =>
      cases result with
      | empty => simp [resolvePolicies, hs] at h
      | active base =>
          have he : c = { base with columnPolicy := columns, outerSumPolicy := outer } := by
            simpa [resolvePolicies, hs] using h.symm
          rw [he]
          exact resolved_child_shapes maskType p r (columns 0) base hs

/-- The arbitrary-policy resolved family composes the actual child bypass
outputs into its transport wires. All scalar/packed front outputs and all
applicable folded back outputs are covered for every column and clock. -/
theorem source_composition_contract (maskType : String) (p : Params) (r : Resolution)
    (columns : Nat → ColumnPolicies) (outer : TreeSite → SumPolicies) (c : Config)
    (h : resolvePolicies maskType p r columns outer = .ok (.active c))
    (initial : FamilyInitial) (dv : Nat → Bool) (input : Nat → Input) (t : Nat) :
    0 < c.nInputs ∧ 0 < c.columnCount ∧
    ∀ j, j < c.columnCount →
      (columnConfig c j).size = c.nInputs ∧
      (executeColumns c initial dv input j t).front =
        (List.range c.nInputs).map
          (fun i => (wirePort c initial.transport dv input (j + 1) t).lanes i) ∧
      packedPairs (columnConfig c j).inputFormat
        (executeColumns c initial dv input j t).front =
        (wirePort c initial.transport dv input (j + 1) t).bits ∧
      (c.folded = true →
        (executeColumns c initial dv input j t).back =
          (List.range c.nInputs).map (fun i =>
            (wirePort c initial.transport dv input (backwardStage c j + 1) t).lanes i) ∧
        packedPairs (columnConfig c j).inputFormat
          (executeColumns c initial dv input j t).back =
          (wirePort c initial.transport dv input (backwardStage c j + 1) t).bits) := by
  rcases independently_resolved_policy_shape maskType p r columns outer c h with
    ⟨hn, hc, hsize⟩
  refine ⟨hn, hc, ?_⟩
  intro j hj
  refine ⟨hsize j hj, ?_, column_forward_packed_wiring c initial dv input j t hj, ?_⟩
  · simpa only [hsize j hj] using column_forward_wiring c initial dv input j t hj
  · intro hf
    constructor
    · simpa only [hsize j hj] using column_backward_wiring c initial dv input j t hj hf
    · exact column_backward_packed_wiring c initial dv input j t hj hf

/- Mask values are two-dimensional arrays or cells. A missing element code is
   a NaN. The arithmetic domain uses finite dyadics. -/
inductive Value where
  | array (cls : String) (rows cols : Nat) (data : List (Option Fixed))
  | cell (rows cols : Nat) (data : List Value)

inductive Token where
  | data (cls : String) (rows cols : Nat) (xs : List (Option Fixed))
  | group (rows cols count : Nat)
  deriving DecidableEq

def tape : Value → List Token
  | .array k r c xs => [.data k r c xs]
  | .cell r c xs => .group r c xs.length :: (xs.map tape).flatten

def valueEq (a b : Value) : Bool := decide (tape a = tape b)

def utf16 (c : Char) : List Nat :=
  if c.toNat < 65536 then [c.toNat]
  else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]

def textValue (s : String) : Value :=
  let units := s.toList.flatMap utf16
  .array "char" (if units.isEmpty then 0 else 1) units.length (units.map fun (n : Nat) => some ⟨n,0⟩)

def scalar (kind : String) (n : Int) : Value := .array kind 1 1 [some ⟨n,0⟩]

def vector (kind : String) (column : Bool) (xs : List Fixed) (orientedEmpty : Bool := false) : Value :=
  if xs.isEmpty && !orientedEmpty then .array kind 0 0 [] else
  .array kind (if column then xs.length else 1) (if column then 1 else xs.length) (xs.map some)

def classOf : Value → String
  | .array cls _ _ _ => cls
  | .cell _ _ _ => "cell"

def normal (typed : Bool) : Value → Value
  | .array k r c xs => .array (if typed then k else "") r c (xs.map fun x => x.map cacheDyadic)
  | .cell r c xs => .cell r c (xs.map (normal typed))

def hasNaN : Value → Bool
  | .array _ _ _ xs => xs.any Option.isNone
  | .cell _ _ xs => (xs.map hasNaN).any id

def isequaln (a b : Value) : Bool := valueEq (normal false a) (normal false b)

def isequal (a b : Value) : Bool := !hasNaN a && !hasNaN b && isequaln a b

def sameValues (a b : Value) : Bool := valueEq (normal true a) (normal true b)

abbrev Fields := List (String × Value)

def row (xs : List Value) : Value :=
  .cell (if xs.isEmpty then 0 else 1) xs.length xs

def flatten (args : Fields) : List Value := args.flatMap fun kv => [textValue kv.1,kv.2]

def pairCell (args : Fields) : Value := row (flatten args)

def directLookup (k : String) : List Value → Option Value
  | key :: val :: rest => if valueEq key (textValue k) then some val else directLookup k rest
  | _ => none

def defaultsLookup (k : String) : List Value → Option Value
  | key :: .cell _ _ xs :: rest =>
    if valueEq key (textValue "defaults") then (directLookup k xs).orElse fun _ => defaultsLookup k xs
    else defaultsLookup k rest
  | key :: .array _ _ _ _ :: rest =>
    if valueEq key (textValue "defaults") then none else defaultsLookup k rest
  | _ => none

def getVar (k : String) (args : List Value) : Value :=
  ((directLookup k args).orElse fun _ => defaultsLookup k args).getD (.array "double" 1 1 [none])

theorem recursive_lookup (k : String) (xs tail : List Value) (r c : Nat) :
    defaultsLookup k (textValue "defaults" :: .cell r c xs :: tail) =
      ((directLookup k xs).orElse fun _ => defaultsLookup k xs) ∧
    getVar k [] = .array "double" 1 1 [none] := by
  have h : (valueEq (textValue "defaults") (textValue "defaults")) = true := by simp [valueEq]
  simp [defaultsLookup, h, getVar, directLookup]

theorem lookup_priority (k : String) (name x : Value) (rest : List Value) :
    directLookup k (name :: x :: rest) =
      (if valueEq name (textValue k) then some x else directLookup k rest) ∧
    defaultsLookup k (name :: x :: rest) =
      (if valueEq name (textValue "defaults") then
        match x with
        | .cell _ _ xs => (directLookup k xs).orElse fun _ => defaultsLookup k xs
        | _ => none
       else defaultsLookup k rest) := by
  cases x <;> simp [directLookup, defaultsLookup]

theorem first_key_wins (k : String) (v : Value) (rest : List Value) :
    getVar k (textValue k :: v :: rest) = v := by
  simp [getVar, directLookup, valueEq]

theorem nested_equality (typed : Bool) (r c : Nat) (xs : List Value) :
    tape (.cell r c xs) = .group r c xs.length :: (xs.map tape).flatten ∧
    normal typed (.cell r c xs) = .cell r c (xs.map (normal typed)) ∧
    hasNaN (.cell r c xs) = (xs.map hasNaN).any id := by simp [tape, normal, hasNaN]

theorem leaf_equality (typed : Bool) (kind : String) (r c : Nat) (xs : List (Option Fixed)) :
    tape (.array kind r c xs) = [.data kind r c xs] ∧
    normal typed (.array kind r c xs) =
      .array (if typed then kind else "") r c (xs.map fun x => x.map cacheDyadic) ∧
    hasNaN (.array kind r c xs) = xs.any Option.isNone := by simp [tape, normal, hasNaN]

theorem equality_examples :
    let a := textValue "A"
    let b := scalar "uint8" 65
    let z := Value.array "double" 1 1 [none]
    isequal a b = true ∧ isequal a (textValue "a") = false ∧
    isequal (textValue (String.singleton (Char.ofNat 1))) (scalar "logical" 1) = true ∧
    isequal (textValue (String.singleton (Char.ofNat 3))) (scalar "double" 3) = true ∧
    isequal (textValue "😀") (.array "uint16" 1 2 [some ⟨55357,0⟩,some ⟨56832,0⟩]) = true ∧
    isequal (row [a]) (row [b]) = true ∧ sameValues (row [row [a]]) (row [row [b]]) = false ∧
    sameValues (scalar "double" 1) (vector "double" true [⟨2,1⟩]) = true ∧
    isequal (vector "double" true [⟨1,0⟩,⟨1,0⟩]) (vector "double" false [⟨1,0⟩,⟨1,0⟩]) = false ∧
    isequaln z z = true ∧ isequal z z = false ∧ sameValues z z = true := by
  simp only [ isequal, isequaln, sameValues, hasNaN, valueEq,
    textValue, scalar, vector, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false,
    row, normal, tape, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, List.flatten_cons, List.flatten_nil]
  decide

def parentArgs (p : Params) : Fields :=
  [("n_inputs",scalar p.tags.count p.nInputs),
   ("coeff",vector p.tags.coeff p.tags.columnVector p.coefficients p.tags.orientedEmpty),
   ("output_width",scalar p.tags.outputWidth p.outputWidth), ("output_bp",scalar p.tags.outputPoint p.outputBinPt),
   ("quantization",textValue p.quantization), ("add_latency",scalar p.tags.add p.addLatency),
   ("mult_latency",scalar p.tags.mult p.multLatency), ("conv_latency",scalar p.tags.conv p.convLatency),
   ("coeff_bit_width",scalar p.tags.width p.coeffBitWidth), ("coeff_bin_pt",scalar p.tags.point p.coeffBinPt),
   ("lshift",scalar p.tags.shift p.lshift), ("absorb_adders",textValue p.absorbAdders),
   ("adder_imp",textValue p.adderImplementation), ("async",textValue p.asyncSetting),
   ("bus_input",textValue p.busSetting), ("input_width",scalar p.tags.busWidth p.inputWidth),
   ("input_bp",scalar p.tags.busPoint p.inputBinPt), ("input_type",textValue p.inputType)]

def parentDefaults : Fields :=
  let a := parentArgs (fallbackDefaults tenth)
  a.take 1 ++ (a.drop 2).take 2 ++ (a.drop 1).take 1 ++ (a.drop 4).take 4 ++
    (a.drop 10).take 1 ++ (a.drop 8).take 2 ++ a.drop 11

def doubleValue (n : Int) : Value := scalar "double" n

theorem defaults_order :
    parentDefaults = [("n_inputs",doubleValue 1), ("output_width",doubleValue 8), ("output_bp",doubleValue 7),
      ("coeff",vector "double" false [⟨3602879701896397,55⟩]), ("quantization",textValue "Round  (unbiased: +/- Inf)"),
      ("add_latency",doubleValue 1), ("mult_latency",doubleValue 2), ("conv_latency",doubleValue 2),
      ("lshift",doubleValue 1), ("coeff_bit_width",doubleValue 25), ("coeff_bin_pt",doubleValue 24),
      ("absorb_adders",textValue "on"), ("adder_imp",textValue "DSP48"), ("async",textValue "off"),
      ("bus_input",textValue "off"), ("input_width",doubleValue 16), ("input_bp",doubleValue 0),
      ("input_type",textValue "Unsigned")] := rfl

/-- Rendering is the external spelling of a 17-digit or shifted-word expression. -/
abbrev Render := List CoeffText → String

def coefficientLabel (render : Render) (kind : String) (xs : List Fixed) : Value :=
  textValue (render (xs.map fun x => expressionFor kind
    (if kind = "int64" ∨ kind = "uint64" then x else cacheDyadic x)))

def parentText (render : Render) (p : Params) : Value :=
  if p.nInputs = 0 then textValue "" else coefficientLabel render p.tags.coeff p.coefficients

def firKey (version : Nat) (defaults args : Fields) (expr : Value) : Fields :=
  [("defaults",pairCell defaults), ("fir_draw_version",doubleValue version)] ++ args ++ [("coeff_text",expr)]

def parentKey (render : Render) (p : Params) : Fields :=
  firKey 5 parentDefaults (parentArgs p) (parentText render p)

def liftArg : Arg → Value
  | .num k n => scalar k n
  | .text s => textValue s
  | .vector k col xs => vector k col xs

def liftArgs (args : Args) : Fields := args.map fun p => (p.1,liftArg p.2)

def columnRequest (c : Config) (j : Nat) : ColumnParams :=
  { nInputs := c.nInputs, coefficients := coefficientGroup c j,
    addLatency := c.addLatency, multLatency := c.multLatency,
    coeffBitWidth := c.coeffFormat.width, coeffBinPt := c.coeffFormat.point,
    firstStageHdl := c.absorbAdders, adderImplementation := c.adderImplementation,
    asyncSetting := setting c.asyncOps, busSetting := setting c.busInput, doubleSetting := setting c.folded,
    inputWidth := c.inputWidth, inputBinPt := c.inputFormat.point,
    inputType := if c.inputFormat.signed then "Signed" else "Unsigned", tags := {coeff := c.coeffClass} }

def columnStateKey (render : Render) (c : Config) (j : Nat) : Fields :=
  let p := columnRequest c j
  firKey 5 (liftArgs defaultArgs) (liftArgs (callbackArgs p))
    (coefficientLabel render c.coeffClass p.coefficients)

def tapStateKey (render : Render) (c : ColumnConfig) (i : Nat) : Fields :=
  let x := c.coefficients[i]?.getD (zeroAt c.coeffFormat.point)
  let p := tapRequest c i
  firKey 1 [] [("factor",vector p.tags.factor false [x]),
    ("add_latency",doubleValue p.addLatency), ("mult_latency",doubleValue p.multLatency),
    ("coeff_bit_width",doubleValue p.coeffBitWidth), ("coeff_bin_pt",doubleValue p.coeffBinPt),
    ("async",textValue p.asyncSetting), ("dbl",textValue p.dblSetting)]
    (coefficientLabel render p.tags.factor [x])

def helperStateKey (c : ColumnConfig) (n : Nat) (k : Helper) : Fields :=
  let args := helperArgs c "double" (.num "double" 1) k
  [("defaults",pairCell (liftArgs (helperDefaults k)))] ++
    (if k = .tree then [("adder_tree_draw_version",doubleValue 5), ("draw_version",doubleValue 3),
      ("n_inputs",doubleValue n)] ++ (liftArgs args).drop 1 else liftArgs args)

theorem tree_callback (c : ColumnConfig) (n : Nat) :
    helperStateKey c n .tree =
      [("defaults",pairCell (liftArgs (helperDefaults .tree))), ("adder_tree_draw_version",doubleValue 5),
       ("draw_version",doubleValue 3), ("n_inputs",doubleValue n), ("csp_latency",doubleValue c.addLatency),
       ("adder_imp",textValue c.adderImplementation), ("dvalid_en",doubleValue (if c.asyncOps then 1 else 0)),
       ("floating_point",doubleValue 0), ("float_type",doubleValue 1), ("exp_width",doubleValue 0),
       ("frac_width",doubleValue 0), ("first_stage_hdl",textValue c.firstStageHdl)] := rfl

theorem bus_callbacks (c : ColumnConfig) (n : Nat) :
    helperStateKey c n .expand = [("defaults",pairCell (liftArgs (helperDefaults .expand))),
      ("mode",textValue "divisions of equal size"), ("outputNum",doubleValue (2*c.size)),
      ("outputWidth",doubleValue c.inputFormat.width), ("outputBinaryPt",doubleValue c.inputFormat.point),
      ("outputArithmeticType",doubleValue (if c.inputFormat.signed then 1 else 0)),
      ("show_format",textValue "off"), ("outputToWorkspace",textValue "off"),
      ("variablePrefix",textValue "out"), ("outputToModelAsWell",textValue "on")] ∧
    helperStateKey c n .pack = [("defaults",pairCell (liftArgs (helperDefaults .pack))),
      ("inputNum",doubleValue (2*c.size))] := ⟨rfl,rfl⟩

structure Saved where
  version : Option Value := none
  state : Option Nat := none
  snapshot : Option Value := none
  parameters : Option Fields := none
  persistent : Bool := false

abbrev Hash := Value → Nat

def sameState (hash : Hash) (old : Saved) (key : Fields) : Bool :=
  old.version.any (fun v => isequal v (doubleValue 3)) &&
  old.state == some (hash (pairCell key)) &&
  old.snapshot.any (fun v => sameValues v (pairCell key))

def parameterMatch (args fields : Fields) : Bool :=
  fields.length == args.length && args.all fun p =>
    (fields.lookup p.1).any fun x => classOf x == classOf p.2 && isequaln x p.2

def sameStateExact (hash : Hash) (old : Saved) (key : Fields) : Bool :=
  sameState hash old key && old.parameters.any (parameterMatch key)

def firHit (hash : Hash) (old : Saved) (key : Fields) : Bool :=
  sameState hash old key && (old.parameters.bind fun a => a.lookup "coeff_text").any fun x =>
    (key.lookup "coeff_text").any (isequal x)

def helperReuse (hash : Hash) (old : Saved) (c : ColumnConfig) (n : Nat) (k : Helper) : Bool :=
  let key := helperStateKey c n k
  if k = .expand then sameStateExact hash old key else sameState hash old key

def save (hash : Hash) (library : Bool) (key : Fields) : Saved :=
  if library then { parameters := some key, persistent := true }
  else ⟨some (doubleValue 3), some (hash (pairCell key)), some (pairCell key), some key, true⟩

def expire (s : Saved) : Saved :=
  if s.parameters.isSome && s.state.isSome then {s with state := none} else s

inductive Action where
  | reject (error : Error)
  | retain
  | clear
  | interrupted
  | rebuild (removedDV : Bool) (rechecked : List Fields)

def rechecks (render : Render) (c : Config) : List Fields :=
  (List.range c.columnCount).map (columnStateKey render c)

def resolveWithCache (m : String) (p : Params) (r : Resolution) (q : ColumnPolicies)
    (render : Render) (hash : Hash) (old : Saved) (library completed : Bool) : Action × Saved :=
  let key := parentKey render p
  match preflight m p with
  | some e => (.reject e,old)
  | none =>
    if !p.emptyChecks then (.reject .emptyParameter,old)
    else if firHit hash old key then (.retain,old)
    else if p.nInputs = 0 then (.clear,save hash library key)
    else match drawError p with
      | some .unsupportedMenu => (.reject .unsupportedMenu,old)
      | some e => (.reject e,expire old)
      | none =>
        let c := makeConfig p r q
        if completed then (.rebuild (removeOldValidity r c.asyncOps) (rechecks render c),save hash library key)
        else (.interrupted,expire old)

theorem collision_rejected (h : Hash) (s : Saved) (k : Fields)
    (different : s.snapshot.any (fun v => sameValues v (pairCell k)) = false) :
    sameState h s k = false ∧ firHit h s k = false ∧ sameStateExact h s k = false := by
  simp [firHit, sameStateExact, sameState, different]

theorem recursive_class_gate (hash : Hash) (s : Saved) (k : Fields) :
    sameStateExact hash s k = true ↔
      sameState hash s k = true ∧ ∃ fields, s.parameters = some fields ∧
        fields.length = k.length ∧ ∀ p ∈ k, ∃ v, fields.lookup p.1 = some v ∧
          classOf v = classOf p.2 ∧ isequaln v p.2 = true := by
  have any {α : Type} (o : Option α) (f : α → Bool) :
      o.any f = true ↔ ∃ v, o = some v ∧ f v = true := by cases o <;> simp
  simp only [sameStateExact, Bool.and_eq_true, any, parameterMatch, beq_iff_eq, List.all_eq_true]

theorem interrupted_save_misses (h : Hash) (k next : Fields) :
    sameState h (expire (save h false k)) next = false ∧
    sameState h (save h true k) next = false := by
  simp [save, expire, sameState]

theorem mismatch_precedes_hit (p : Params) (r : Resolution) (q : ColumnPolicies)
    (render : Render) (hash : Hash) (old : Saved) (lib done : Bool)
    (h : preflight "dec_fir_async" p = some .nonintegralColumnCount) :
    resolveWithCache "dec_fir_async" p r q render hash old lib done =
      (.reject .nonintegralColumnCount,old) := by simp [resolveWithCache, h]

theorem group_forwarding (c : Config) (j i : Nat) :
    (columnRequest c j).coefficients = ((c.coefficients.drop (j*c.nInputs)).take c.nInputs).reverse ∧
    (columnRequest c j).tags.coeff = c.coeffClass ∧
    (columnRequest c j).tags.columnVector = false ∧
    laneFactor (columnConfig c j) i = columnFactor c.coeffClass
      ((((c.coefficients.drop (j*c.nInputs)).take c.nInputs).reverse)[i]?.getD (zeroAt c.coeffFormat.point)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem vector_orientation (p : Params) (r : Resolution) (q : ColumnPolicies) (render : Render) :
    let col := {p with tags := {p.tags with columnVector := true}}
    let rowArg := {p with tags := {p.tags with columnVector := false}}
    makeConfig col r q = makeConfig rowArg r q ∧ parentText render col = parentText render rowArg :=
  ⟨rfl,rfl⟩

theorem valueEq_equation (a b : Value) :
    valueEq a b =
    (
    decide (tape a = tape b)) := rfl

theorem utf16_equation (c : Char) :
    utf16 c =
    (
    if c.toNat < 65536 then [c.toNat]
    else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]) := rfl

theorem textValue_equation (s : String) :
    textValue s =
    (
    let units := s.toList.flatMap utf16
    .array "char" (if units.isEmpty then 0 else 1) units.length (units.map fun (n : Nat) => some ⟨n,0⟩)) := rfl

theorem scalar_equation (kind : String) (n : Int) :
    scalar kind n =
    (
    .array kind 1 1 [some ⟨n,0⟩]) := rfl

theorem vector_equation (kind : String) (column : Bool) (xs : List Fixed) :
    vector kind column xs =
      (if xs.isEmpty then .array kind 0 0 [] else
       .array kind (if column then xs.length else 1) (if column then 1 else xs.length) (xs.map some)) := by
  cases xs <;> rfl

theorem isequaln_equation (a b : Value) :
    isequaln a b =
    (
    valueEq (normal false a) (normal false b)) := rfl

theorem isequal_equation (a b : Value) :
    isequal a b =
    (
    !hasNaN a && !hasNaN b && isequaln a b) := rfl

theorem sameValues_equation (a b : Value) :
    sameValues a b =
    (
    valueEq (normal true a) (normal true b)) := rfl

theorem row_equation (xs : List Value) :
    row xs =
    (
    .cell (if xs.isEmpty then 0 else 1) xs.length xs) := rfl

theorem flatten_equation (args : Fields) :
    flatten args =
    (
    args.flatMap fun kv => [textValue kv.1,kv.2]) := rfl

theorem pairCell_equation (args : Fields) :
    pairCell args =
    (
    row (flatten args)) := rfl

theorem getVar_equation (k : String) (args : List Value) :
    getVar k args =
    (
    ((directLookup k args).orElse fun _ => defaultsLookup k args).getD (.array "double" 1 1 [none])) := rfl

theorem parentArgs_equation (p : Params) :
    parentArgs p =
    (
    [("n_inputs",scalar p.tags.count p.nInputs),
     ("coeff",vector p.tags.coeff p.tags.columnVector p.coefficients p.tags.orientedEmpty),
     ("output_width",scalar p.tags.outputWidth p.outputWidth), ("output_bp",scalar p.tags.outputPoint p.outputBinPt),
     ("quantization",textValue p.quantization), ("add_latency",scalar p.tags.add p.addLatency),
     ("mult_latency",scalar p.tags.mult p.multLatency), ("conv_latency",scalar p.tags.conv p.convLatency),
     ("coeff_bit_width",scalar p.tags.width p.coeffBitWidth), ("coeff_bin_pt",scalar p.tags.point p.coeffBinPt),
     ("lshift",scalar p.tags.shift p.lshift), ("absorb_adders",textValue p.absorbAdders),
     ("adder_imp",textValue p.adderImplementation), ("async",textValue p.asyncSetting),
     ("bus_input",textValue p.busSetting), ("input_width",scalar p.tags.busWidth p.inputWidth),
     ("input_bp",scalar p.tags.busPoint p.inputBinPt), ("input_type",textValue p.inputType)]) := rfl

theorem parentDefaults_equation :
    parentDefaults  =
    (
    let a := parentArgs (fallbackDefaults tenth)
    a.take 1 ++ (a.drop 2).take 2 ++ (a.drop 1).take 1 ++ (a.drop 4).take 4 ++
      (a.drop 10).take 1 ++ (a.drop 8).take 2 ++ a.drop 11) := rfl

theorem doubleValue_equation (n : Int) :
    doubleValue n =
    (
    scalar "double" n) := rfl

theorem coefficientLabel_equation (render : Render) (kind : String) (xs : List Fixed) :
    coefficientLabel render kind xs =
    (
    textValue (render (xs.map fun x => expressionFor kind
      (if kind = "int64" ∨ kind = "uint64" then x else cacheDyadic x)))) := rfl

theorem parentText_equation (render : Render) (p : Params) :
    parentText render p =
    (
    if p.nInputs = 0 then textValue "" else coefficientLabel render p.tags.coeff p.coefficients) := rfl

theorem firKey_equation (version : Nat) (defaults args : Fields) (expr : Value) :
    firKey version defaults args expr =
    (
    [("defaults",pairCell defaults), ("fir_draw_version",doubleValue version)] ++ args ++ [("coeff_text",expr)]) := rfl

theorem parentKey_equation (render : Render) (p : Params) :
    parentKey render p =
    (
    firKey 5 parentDefaults (parentArgs p) (parentText render p)) := rfl

theorem liftArgs_equation (args : Args) :
    liftArgs args =
    (
    args.map fun p => (p.1,liftArg p.2)) := rfl

theorem columnRequest_equation (c : Config) (j : Nat) :
    columnRequest c j =
    (
    { nInputs := c.nInputs, coefficients := coefficientGroup c j,
      addLatency := c.addLatency, multLatency := c.multLatency,
      coeffBitWidth := c.coeffFormat.width, coeffBinPt := c.coeffFormat.point,
      firstStageHdl := c.absorbAdders, adderImplementation := c.adderImplementation,
      asyncSetting := setting c.asyncOps, busSetting := setting c.busInput, doubleSetting := setting c.folded,
      inputWidth := c.inputWidth, inputBinPt := c.inputFormat.point,
      inputType := if c.inputFormat.signed then "Signed" else "Unsigned", tags := {coeff := c.coeffClass} }) := rfl

theorem columnStateKey_equation (render : Render) (c : Config) (j : Nat) :
    columnStateKey render c j =
    (
    let p := columnRequest c j
    firKey 5 (liftArgs defaultArgs) (liftArgs (callbackArgs p))
      (coefficientLabel render c.coeffClass p.coefficients)) := rfl

theorem tapStateKey_equation (render : Render) (c : ColumnConfig) (i : Nat) :
    tapStateKey render c i =
    (
    let x := c.coefficients[i]?.getD (zeroAt c.coeffFormat.point)
    let p := tapRequest c i
    firKey 1 [] [("factor",vector p.tags.factor false [x]),
      ("add_latency",doubleValue p.addLatency), ("mult_latency",doubleValue p.multLatency),
      ("coeff_bit_width",doubleValue p.coeffBitWidth), ("coeff_bin_pt",doubleValue p.coeffBinPt),
      ("async",textValue p.asyncSetting), ("dbl",textValue p.dblSetting)]
      (coefficientLabel render p.tags.factor [x])) := rfl

theorem helperStateKey_equation (c : ColumnConfig) (n : Nat) (k : Helper) :
    helperStateKey c n k =
    (
    let args := helperArgs c "double" (.num "double" 1) k
    [("defaults",pairCell (liftArgs (helperDefaults k)))] ++
      (if k = .tree then [("adder_tree_draw_version",doubleValue 5), ("draw_version",doubleValue 3),
        ("n_inputs",doubleValue n)] ++ (liftArgs args).drop 1 else liftArgs args)) := rfl

theorem sameState_equation (hash : Hash) (old : Saved) (key : Fields) :
    sameState hash old key =
    (
    old.version.any (fun v => isequal v (doubleValue 3)) &&
    old.state == some (hash (pairCell key)) &&
    old.snapshot.any (fun v => sameValues v (pairCell key))) := rfl

theorem parameterMatch_equation (args fields : Fields) :
    parameterMatch args fields =
    (
    fields.length == args.length && args.all fun p =>
      (fields.lookup p.1).any fun x => classOf x == classOf p.2 && isequaln x p.2) := rfl

theorem sameStateExact_equation (hash : Hash) (old : Saved) (key : Fields) :
    sameStateExact hash old key =
    (
    sameState hash old key && old.parameters.any (parameterMatch key)) := rfl

theorem firHit_equation (hash : Hash) (old : Saved) (key : Fields) :
    firHit hash old key =
    (
    sameState hash old key && (old.parameters.bind fun a => a.lookup "coeff_text").any fun x =>
      (key.lookup "coeff_text").any (isequal x)) := rfl

theorem helperReuse_equation (hash : Hash) (old : Saved) (c : ColumnConfig) (n : Nat) (k : Helper) :
    helperReuse hash old c n k =
    (
    let key := helperStateKey c n k
    if k = .expand then sameStateExact hash old key else sameState hash old key) := rfl

theorem save_equation (hash : Hash) (library : Bool) (key : Fields) :
    save hash library key =
    (
    if library then { parameters := some key, persistent := true }
    else ⟨some (doubleValue 3), some (hash (pairCell key)), some (pairCell key), some key, true⟩) := rfl

theorem expire_equation (s : Saved) :
    expire s =
    (
    if s.parameters.isSome && s.state.isSome then {s with state := none} else s) := rfl

theorem rechecks_equation (render : Render) (c : Config) :
    rechecks render c =
    (
    (List.range c.columnCount).map (columnStateKey render c)) := rfl

theorem resolveWithCache_equation (m : String) (p : Params) (r : Resolution) (q : ColumnPolicies) (render : Render) (hash : Hash) (old : Saved) (library completed : Bool) :
    resolveWithCache m p r q render hash old library completed =
    (
    let key := parentKey render p
    match preflight m p with
    | some e => (.reject e,old)
    | none =>
      if !p.emptyChecks then (.reject .emptyParameter,old)
      else if firHit hash old key then (.retain,old)
      else if p.nInputs = 0 then (.clear,save hash library key)
      else match drawError p with
        | some .unsupportedMenu => (.reject .unsupportedMenu,old)
        | some e => (.reject e,expire old)
        | none =>
          let c := makeConfig p r q
          if completed then (.rebuild (removeOldValidity r c.asyncOps) (rechecks render c),save hash library key)
          else (.interrupted,expire old)) := rfl

theorem menu_recursion (x : Char) (xs : List Char) (seen pending : Bool) :
    collapseSpaces [] seen pending = [] ∧
    collapseSpaces (x :: xs) seen pending =
      (if menuSpace x then collapseSpaces xs seen seen
       else (if pending then [' '] else []) ++ x.toLower :: collapseSpaces xs true false) :=
  ⟨rfl,rfl⟩

theorem policy_resolution (m : String) (p : Params) (r : Resolution)
    (columns : Nat → ColumnPolicies) (outer : TreeSite → SumPolicies) :
    resolvePolicies m p r columns outer =
      (match resolve m p r (columns 0) with
       | .error e => .error e
       | .ok .empty => .ok .empty
       | .ok (.active c) => .ok (.active { c with columnPolicy := columns, outerSumPolicy := outer })) := rfl

theorem malformed_counts :
    let p := witnessParams 2 1 true false 1 1 1
    preflight "dec_fir_async" {p with nInputs := 3} = some .nonintegralColumnCount ∧
    preflight "dec_fir_async" {p with nInputs := -1} = some .invalidCount ∧
    preflight "dec_fir_async" {p with countOK := false} = some .invalidCount ∧
    preflight "dec_fir_async" {p with coeffBitWidth := 0} = some .invalidWidth ∧
    preflight "dec_fir_async" {p with coefficients := []} = some .emptyOrMatrix ∧
    preflight "dec_fir_async" {p with nInputs := 0, coeffBitWidth := 0} = none := by decide

theorem positive_tap_width (m : String) (p : Params) (r : Resolution) (q : ColumnPolicies)
    (c : Config) (h : resolve m p r q = .ok (.active c)) (j i : Nat) :
    (tapRequest (columnConfig c j) i).coeffBitWidth = p.coeffBitWidth ∧
    0 < (tapRequest (columnConfig c j) i).coeffBitWidth := by
  obtain ⟨_,_,_,hw,_,rfl⟩ := active_resolution_checks m p r q c h
  change (↑p.coeffBitWidth.toNat : Int) = p.coeffBitWidth ∧ 0 < (↑p.coeffBitWidth.toNat : Int)
  omega

theorem callback_config (p : Params) (r : Resolution) (q : ColumnPolicies) (j : Nat) :
    let c := makeConfig p r q
    makeColumnConfig (columnRequest c j) (c.columnPolicy j) = columnConfig c j := by
  have tag (b : Bool) : (setting b == "on") = b := by cases b <;> rfl
  have sign (b : Bool) : ((if b then "Signed" else "Unsigned") == "Signed") = b := by cases b <;> rfl
  simp only [makeColumnConfig, columnRequest, columnConfig, Int.toNat_natCast, tag, sign]
  rfl

theorem callback_lift (kind s : String) (n : Int) (col : Bool) (xs : List Fixed) :
    liftArg (.num kind n) = scalar kind n ∧ liftArg (.text s) = textValue s ∧
    liftArg (.vector kind col xs) = vector kind col xs ∧
    classOf (scalar kind n) = kind ∧ classOf (row []) = "cell" := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem column_callback (c : Config) (j : Nat) :
    liftArgs (callbackArgs (columnRequest c j)) =
     [("n_inputs",doubleValue c.nInputs), ("coeff",vector c.coeffClass false (coefficientGroup c j)),
      ("add_latency",doubleValue c.addLatency), ("mult_latency",doubleValue c.multLatency),
      ("coeff_bit_width",doubleValue c.coeffFormat.width), ("coeff_bin_pt",doubleValue c.coeffFormat.point),
      ("first_stage_hdl",textValue c.absorbAdders), ("adder_imp",textValue c.adderImplementation),
      ("async",textValue (setting c.asyncOps)), ("bus_input",textValue (setting c.busInput)),
      ("input_width",doubleValue c.inputWidth), ("input_bp",doubleValue c.inputFormat.point),
      ("input_type",textValue (if c.inputFormat.signed then "Signed" else "Unsigned")),
      ("dbl",textValue (setting c.folded))] := rfl

theorem lookup_end (k : String) (v : Value) :
    directLookup k [] = none ∧ defaultsLookup k [] = none ∧
    directLookup k [v] = none ∧ defaultsLookup k [v] = none := by simp [directLookup, defaultsLookup]

theorem tree_input_order (n : Nat) :
    treeInputs n true = ["dv_in","sync"] ++ (List.range n).map (fun i => "din" ++ toString (i+1)) ∧
    treeInputs n false = ["sync"] ++ (List.range n).map (fun i => "din" ++ toString (i+1)) :=
  ⟨rfl,rfl⟩

theorem tree_dv_delivery (c : Config) (j : Nat) (dv : Nat → Bool) (t : Nat) :
    columnTreeEnable (columnConfig c j) dv t = (!c.asyncOps || dv t) ∧
    columnTreeEnable (externalTree c) dv t = (!c.asyncOps || dv t) ∧
    columnTapEnable (columnConfig c j) dv t = (!c.asyncOps || dv t) := ⟨rfl,rfl,rfl⟩

/-- Array class is independent of size, including every empty and nonscalar shape. -/
theorem classOf_all_shapes (kind : String) (r c : Nat) (xs : List (Option Fixed)) (ys : List Value) :
    classOf (.array kind r c xs) = kind ∧ classOf (.cell r c ys) = "cell" := ⟨rfl, rfl⟩

/-- Even a matching snapshot and hash cannot rescue a stale bus expansion parameter. -/
theorem stale_expand_class_miss (hash : Hash) (s : Saved) (c : ColumnConfig) (n : Nat)
    (fields : Fields) (name actual expected : String) (r d : Nat) (xs ys : List (Option Fixed))
    (saved : s.parameters = some fields)
    (stale : fields.lookup name = some (.array actual r d xs))
    (wanted : (name, Value.array expected r d ys) ∈ helperStateKey c n .expand)
    (different : actual ≠ expected) :
    helperReuse hash s c n .expand = false := by
  change sameStateExact hash s (helperStateKey c n .expand) = false
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_, f, hf, _, check⟩ := (recursive_class_gate _ _ _).mp hit
  rw [saved] at hf
  cases hf
  obtain ⟨v, hv, cls, _⟩ := check _ wanted
  change fields.lookup name = some v at hv
  rw [stale] at hv
  cases hv
  exact different cls

/-- The mode is a nonscalar character row. A numeric copy of its code units
passes the value comparison, but fails the actual helper's class guard. -/
theorem stale_expand_mode (hash : Hash) (s : Saved) (c : ColumnConfig) (n : Nat) (f : Fields)
    (saved : s.parameters = some f)
    (stale : f.lookup "mode" = some (.array "uint16" 1 23
      (("divisions of equal size".toList.flatMap utf16).map fun (k : Nat) => some ⟨k,0⟩))) :
    isequaln (textValue "divisions of equal size") (.array "uint16" 1 23
      (("divisions of equal size".toList.flatMap utf16).map fun (k : Nat) => some ⟨k,0⟩)) = true ∧
    helperReuse hash s c n .expand = false := by
  let units := ("divisions of equal size".toList.flatMap utf16).map fun (k : Nat) => some (⟨k,0⟩ : Fixed)
  have mode : textValue "divisions of equal size" = .array "char" 1 23 units := rfl
  constructor
  · rw [mode]
    simp [isequaln, normal, valueEq, units]
  · apply stale_expand_class_miss hash s c n f "mode" "uint16" "char" 1 23 units units saved stale
    · rw [← mode, (bus_callbacks c n).1]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · decide

theorem empty_vector_shapes (kind : String) :
    vector kind false [] = .array kind 0 0 [] ∧
    vector kind true [] = .array kind 0 0 [] ∧
    vector kind false [] true = .array kind 1 0 [] ∧
    vector kind true [] true = .array kind 0 1 [] ∧
    sameValues (vector kind false []) (vector kind false [] true) = false ∧
    sameValues (vector kind false []) (vector kind true [] true) = false ∧
    sameValues (vector kind false [] true) (vector kind true [] true) = false := by
  simp [vector, sameValues, normal, valueEq, tape]

theorem oriented_vector (kind : String) (column : Bool) (xs : List Fixed) :
    vector kind column xs true =
      .array kind (if column then xs.length else 1) (if column then 1 else xs.length) (xs.map some) := by
  simp [vector]

/-- At zero inputs the key retains exactly the supplied coefficient array. -/
theorem zero_input_shapes (p : Params) (render : Render)
    (zero : p.nInputs = 0) (empty : p.coefficients = []) :
    (parentKey render p).lookup "coeff" = some (.array p.tags.coeff
      (if p.tags.orientedEmpty && !p.tags.columnVector then 1 else 0)
      (if p.tags.orientedEmpty && p.tags.columnVector then 1 else 0) []) ∧
    (parentKey render p).lookup "coeff_text" = some (textValue "") := by
  constructor
  · change some (vector p.tags.coeff p.tags.columnVector p.coefficients p.tags.orientedEmpty) = _
    rw [empty]
    cases p.tags.orientedEmpty <;> cases p.tags.columnVector <;> rfl
  · change some (parentText render p) = _
    simp [parentText, zero]

/-- The reference key spells the saved 0×0 field independently of the vector constructor. -/
theorem zero_input_empty_hit (hash : Hash) (render : Render) (r : Resolution) (q : ColumnPolicies)
    (library completed : Bool) :
    let p := {maskDefaults tenth with coefficients := []}
    let key := firKey 5 parentDefaults
      ([("n_inputs",doubleValue 0), ("coeff",Value.array "double" 0 0 [])] ++ (parentArgs p).drop 2)
      (textValue "")
    let s := save hash false key
    (parentKey render p).lookup "coeff" = some (.array "double" 0 0 []) ∧
    firHit hash s (parentKey render p) = true ∧
    resolveWithCache "dec_fir_async" p r q render hash s library completed = (.retain,s) := by
  intro p key s
  have hk : parentKey render p = key := rfl
  have ht : key.lookup "coeff_text" = some (textValue "") := rfl
  have hit : firHit hash s (parentKey render p) = true := by
    rw [hk]
    have ver : isequal (doubleValue 3) (doubleValue 3) = true := by
      simp [isequal, doubleValue, scalar, hasNaN, isequaln, valueEq]
    have txt : isequal (textValue "") (textValue "") = true := by
      simp [isequal, textValue, hasNaN, isequaln, valueEq]
    simp only [s, save, Bool.false_eq_true, ite_false, firHit, sameState, Option.any_some,
      Option.bind_some, ht, ver, txt, sameValues, valueEq, decide_true, beq_self_eq_true,
      Bool.and_self]
  refine ⟨rfl, hit, ?_⟩
  have ok : preflight "dec_fir_async" p = none := rfl
  have checked : p.emptyChecks = true := rfl
  simp only [resolveWithCache, ok, checked, Bool.not_true, Bool.false_eq_true, ite_false, hit, ite_true]

theorem callback_input_width (p : Params) (r : Resolution) (q : ColumnPolicies) (j : Nat)
    (render : Render) :
    (columnStateKey render (makeConfig p r q) j).lookup "input_width" =
      some (doubleValue p.inputWidth) := rfl

theorem width_snapshot_mismatch (pre post : Fields) :
    sameValues (pairCell (pre ++ ("input_width", doubleValue 0) :: post))
      (pairCell (pre ++ ("input_width", doubleValue (-1)) :: post)) = false := by
  simp only [sameValues, valueEq, pairCell, row, flatten, List.flatMap_append, List.flatMap_cons,
    List.cons_append, List.nil_append, normal, tape, List.map_append,
    List.map_cons, List.flatten_append, List.flatten_cons, doubleValue, scalar]
  simp [List.cons.injEq]
  decide

theorem negative_scalar_width_misses (hash : Hash) (render : Render) :
    let p := {witnessParams 1 1 false false 0 0 0 with inputWidth := -1}
    let c := makeConfig p {} exactColumnPolicies
    let zero := makeConfig {p with inputWidth := 0} {} exactColumnPolicies
    let key := columnStateKey render c 0
    let old := save hash false (columnStateKey render zero 0)
    p.busSetting = "off" ∧ resolve "dec_fir_async" p {} exactColumnPolicies = .ok (.active c) ∧
    ((columnNodes c)[0]?).bind (fun node => node.parameters.lookup "input_width") = some "-1" ∧
    key.lookup "input_width" = some (doubleValue (-1)) ∧
    firHit hash old key = false := by
  intro p c zero key old
  refine ⟨rfl, ?_, ?_, rfl, (collision_rejected _ _ _ ?_).2.1⟩
  · have ok : preflight "dec_fir_async" p = none := by unfold p; decide +kernel
    have draw : drawError p = none := by unfold p; decide +kernel
    rw [resolution_partition, ok]
    simp only [show p.emptyChecks = true from rfl, show p.nInputs ≠ 0 by unfold p; decide +kernel,
      Bool.true_eq_false, ite_false, draw]
    rfl
  · have hj : 0 < (makeConfig p {} exactColumnPolicies).columnCount := by unfold p; decide +kernel
    unfold c
    rw [drawn_input_width p {} exactColumnPolicies 0 hj]
    change some (toString (-1 : Int)) = some "-1"
    decide +kernel
  · exact width_snapshot_mismatch (key.take 12) (key.drop 13)

end CasperLean.DecFirAsync
