/-
  Executable, source-shaped primitive circuit and independent complete data-plane
  contract for m2025a munge. This interpreter is deliberately named: it is not
  Netlist.run. MungeNetlistBridge proves the stated overlap with that runner.
-/
import CasperLean.Blocks.MungeSource
import CasperLean.Blocks.BusCreateValueLemmas

namespace Casper.Munge
open Casper.HW
open Source

/-- Output metadata includes every arithmetic choice in the pinned public mask.
    The floating label denotes an uninterpreted floating-format bit encoding;
    the CASPER source contains no vendor floating-point decoder. -/
structure Word where
  width : Nat
  bits : Nat
  arithmetic : Arithmetic
  binaryPoint : Int
  deriving DecidableEq, Repr

/-- Only the carrier used by existing bit primitives. Floating format is retained
    separately in Word; this coercion is not a floating-point numerical claim. -/
def Source.Arithmetic.carrier : Arithmetic → Arith
  | .signed => .signed
  | .unsigned | .floating => .unsigned

def tag (a : Arithmetic) (bp : Int) (v : TV) : Word :=
  ⟨v.ty.w, v.bits, a, bp⟩

/-- The compiled hierarchical circuit. `plan` contains the actual retained lane
    widths, ordered wires and child input count, not an intended permutation. -/
structure Circuit where
  plan : Plan
  arithmetic : Arithmetic
  binaryPoint : Int
  deriving DecidableEq, Repr

/-- Public complete initializer. Failure and empty success remain distinct. -/
def full (p : Params) : Except Error Circuit :=
  (Source.resolve p).map fun plan => ⟨plan, p.arithmetic, p.binPt⟩

/-- Each child Slice is MSB-relative and uses the sum of preceding retained
    widths. The subsequent child reinterpret has unsigned, zero-point metadata. -/
def splitPrimitives (l : Layout) : List Prim :=
  (List.range l.widths.length).map fun q =>
    .sliceU (l.widths.getD q 0) (-((l.widths.take q).sum : Int)) false

/-- Zero-based split output to zero-based join input connections. -/
def connections (l : Layout) : List (Nat × Nat) :=
  l.order.zip (List.range l.order.length)

/-- Actual unsigned reinterpret primitive, including arbitrary input tags. -/
def unsigned (v : TV) : TV := ⟨{w := v.ty.w}, v.bits⟩

theorem unsigned_primitive (v : TV) :
    (Prim.reinterpret .unsigned 0).evalComb [v] = some (unsigned v) := by
  rfl

def executeSplit (l : Layout) (v : TV) : List (Option TV) :=
  (splitPrimitives l).map fun prim => do
    let x ← prim.evalComb [unsigned v]
    (Prim.reinterpret .unsigned 0).evalComb [x]

/-- The zero-input child has no output; one input bypasses Concat; larger
    children execute the existing primitive Concat after unsigned reinterprets. -/
def executeJoin : List TV → Option TV
  | [] => none
  | [v] => (Prim.reinterpret .unsigned 0).evalComb [v]
  | v :: w :: vs =>
    (Prim.concat (vs.length + 2)).evalComb ((v :: w :: vs).map unsigned)

def executeOutput (a : Arithmetic) (bp : Int) (v : TV) : Option Word :=
  ((Prim.reinterpret a.carrier bp).evalComb [v]).map (tag a bp)

/-- Interpreter of the compiled split/route/join topology. A missing join input
    is explicitly undriven. All primitive failures and absent samples propagate. -/
def Circuit.step (c : Circuit) (input : Option TV) : Option Word :=
  match c.plan with
  | .empty => none
  | .bypass _ => input.bind (executeOutput c.arithmetic c.binaryPoint)
  | .split l =>
    if l.order.length ≠ l.joinInputs then none else do
      let v ← input
      let lanes := executeSplit l v
      let selected ← l.order.mapM (fun q => lanes.getD q none)
      let joined ← executeJoin selected
      executeOutput c.arithmetic c.binaryPoint joined

/-- Public execution over arbitrary finite prefixes, inclusive of clock T.
    Empty configurations have no ports; all nonempty configurations have one. -/
def Circuit.run (c : Circuit) (input : Nat → Option TV) (T : Nat) :
    Array (Array (Option Word)) :=
  match c.plan with
  | .empty => #[]
  | _ => #[(List.range (T+1)).toArray.map fun t => c.step (input t)]

/-- Explicit state boundary: this circuit has no registers or control state. -/
def Circuit.initial (_c : Circuit) : Unit := ()
def Circuit.transition (c : Circuit) (_state : Unit) (input : Option TV) : Unit × Option Word :=
  ((), c.step input)

/-- Exact public ports; there are no control or miscellaneous sideband ports. -/
def Circuit.inputPorts (c : Circuit) : List (String × Nat) :=
  match c.plan with | .empty => [] | _ => [("din", 1)]
def Circuit.outputPorts (c : Circuit) : List (String × Nat) :=
  match c.plan with | .empty => [] | _ => [("dout", 1)]

/-- The source child parameter readout, separated from irrelevant diagram
    positions and annotations. All generated splits use arbitrary mode. -/
def childParameters (l : Layout) : Bool × Nat × List Nat × List Int × List Int × Nat :=
  (l.equalMode, l.widths.length, l.widths,
    List.replicate l.widths.length 0, List.replicate l.widths.length 0, l.joinInputs)

/-! The specification below calls no circuit interpreter and no primitive. -/

def offset (ws : List Nat) (q : Nat) : Nat := (ws.take q).sum

/-- Independent arithmetic slice formula, relative to the ACTUAL input width.
    It also specifies oversized raw payloads and too-short declared widths. -/
def selectedField (ws : List Nat) (q : Nat) (v : TV) : Option TV :=
  if offset ws q + ws.getD q 0 ≤ v.ty.w then
    some ⟨{w := ws.getD q 0},
      v.bits / 2^(v.ty.w - offset ws q - ws.getD q 0) % 2^(ws.getD q 0)⟩
  else none

/-- Independent MSB-first packing equation; the empty join has no data output. -/
def packedWord (a : Arithmetic) (bp : Int) : List TV → Option Word
  | [] => none
  | v :: vs => some ⟨((v :: vs).map (·.ty.w)).sum,
      Casper.concat ((v :: vs).map fun x => (x.bits, x.ty.w)), a, bp⟩

/-- Public bit/metadata/presence contract, independent of primitive execution. -/
def sampleSpec (plan : Plan) (a : Arithmetic) (bp : Int) (input : Option TV) : Option Word :=
  match plan with
  | .empty => none
  | .bypass _ => input.map fun v => ⟨v.ty.w, v.bits, a, bp⟩
  | .split l =>
    if l.order.length ≠ l.joinInputs then none else do
      let v ← input
      let selected ← l.order.mapM (fun q => selectedField l.widths q v)
      packedWord a bp selected

def traceSpec (plan : Plan) (a : Arithmetic) (bp : Int)
    (input : Nat → Option TV) (T : Nat) : Array (Array (Option Word)) :=
  match plan with
  | .empty => #[]
  | _ => #[(List.range (T+1)).toArray.map fun t => sampleSpec plan a bp (input t)]

/-- The structural requirement used by the interpreter proof is solely that
    every requested source lane exists. It is discharged for every full success. -/
def Source.Plan.Routed : Plan → Prop
  | .split l => ∀ q ∈ l.order, q < l.widths.length
  | _ => True

theorem slice_primitive_contract (ws : List Nat) (q : Nat) (v : TV) :
    ((Prim.sliceU (ws.getD q 0) (-((ws.take q).sum : Int)) false).evalComb [unsigned v]).bind
      (fun x => (Prim.reinterpret .unsigned 0).evalComb [x]) = selectedField ws q v := by
  have hoff : -((ws.take q).sum : Int) ≤ 0 := by omega
  by_cases h : (ws.take q).sum + ws.getD q 0 ≤ v.ty.w
  · have hz : 0 ≤ (v.ty.w : Int) + -((ws.take q).sum : Int) - (ws.getD q 0 : Int) := by omega
    have hn : ((v.ty.w : Int) + -((ws.take q).sum : Int) - (ws.getD q 0 : Int)).toNat =
        v.ty.w - (ws.take q).sum - ws.getD q 0 := by omega
    simp only [Prim.evalComb, Prim.sliceTy, unsigned, selectedField, offset,
      hoff, h, hz, hn, Bool.false_eq_true, not_false_eq_true, true_or,
      and_true, ↓reduceIte, Option.bind]
  · have hz : ¬0 ≤ (v.ty.w : Int) + -((ws.take q).sum : Int) - (ws.getD q 0 : Int) := by omega
    simp only [Prim.evalComb, unsigned, selectedField, offset, hoff, h, hz,
      Bool.false_eq_true, not_false_eq_true, true_or, true_and, and_true,
      ↓reduceIte, Option.bind]

theorem split_route_contract (l : Layout) (q : Nat) (hq : q < l.widths.length) (v : TV) :
    (executeSplit l v).getD q none = selectedField l.widths q v := by
  simp only [executeSplit, splitPrimitives, List.map_map]
  simp only [List.getD, List.getElem?_map, List.getElem?_range, hq,
    Option.map_some, Option.getD_some, Function.comp_apply]
  exact slice_primitive_contract l.widths q v

theorem output_primitive_contract (a : Arithmetic) (bp : Int) (v : TV) :
    executeOutput a bp v = some ⟨v.ty.w, v.bits, a, bp⟩ := by
  simp [executeOutput, Prim.evalComb, tag]

theorem join_primitive_contract (a : Arithmetic) (bp : Int) (vs : List TV) :
    (executeJoin vs).bind (executeOutput a bp) = packedWord a bp vs := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    cases vs with
    | nil => simp [executeJoin, Prim.evalComb, output_primitive_contract, packedWord, Casper.concat]
    | cons w vs =>
      have hf := Casper.Blocks.bc_foldl_concat
        ((v :: w :: vs).map fun x => (x.bits, x.ty.w)) 0
      simp only [zero_mul, zero_add] at hf
      simp only [List.foldl_map] at hf
      simp [executeJoin, Prim.evalComb, Prim.concatOk, unsigned, List.map_map,
        Function.comp_def, output_primitive_contract, packedWord]
      simpa [List.foldl_map, unsigned] using hf

private theorem mapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x (by simp)]
    rw [ih (fun y hy => h y (by simp [hy]))]

/-- Principal data-plane theorem: execution of all generated primitives and
    routed children refines the independent word specification, for arbitrary
    optional inputs, metadata, raw bits, actual width, and all arithmetic tags. -/
theorem step_contract (c : Circuit) (hr : c.plan.Routed) (input : Option TV) :
    c.step input = sampleSpec c.plan c.arithmetic c.binaryPoint input := by
  cases hp : c.plan with
  | empty => simp [Circuit.step, sampleSpec, hp]
  | bypass b =>
    cases input <;> simp [Circuit.step, sampleSpec, hp, output_primitive_contract]
  | split l =>
    have hq : ∀ q ∈ l.order, q < l.widths.length := by simpa [Plan.Routed, hp] using hr
    by_cases hn : l.order.length ≠ l.joinInputs
    · simp [Circuit.step, sampleSpec, hp, hn]
    · cases input with
      | none => simp [Circuit.step, sampleSpec, hp, hn]
      | some v =>
        have hm := mapM_congr l.order (fun q => (executeSplit l v).getD q none)
          (fun q => selectedField l.widths q v) (fun q h => split_route_contract l q (hq q h) v)
        simp only [Circuit.step, sampleSpec, hp, hn, ↓reduceIte]
        change (l.order.mapM (fun q => (executeSplit l v).getD q none)).bind
          (fun vs => (executeJoin vs).bind (executeOutput c.arithmetic c.binaryPoint)) =
          (l.order.mapM (fun q => selectedField l.widths q v)).bind
            (packedWord c.arithmetic c.binaryPoint)
        rw [hm]
        cases l.order.mapM (fun q => selectedField l.widths q v) with
        | none => rfl
        | some vs => exact join_primitive_contract c.arithmetic c.binaryPoint vs

/-- Principal unbounded-history theorem, expressed as all finite prefixes.
    There is no stimulus, fairness, initialization or child-correctness premise. -/
theorem run_contract (c : Circuit) (hr : c.plan.Routed)
    (input : Nat → Option TV) (T : Nat) :
    c.run input T = traceSpec c.plan c.arithmetic c.binaryPoint input T := by
  cases hp : c.plan with
  | empty => simp [Circuit.run, traceSpec, hp]
  | bypass b =>
    simp only [Circuit.run, traceSpec, hp]
    congr 2
    apply Array.map_congr_left
    intro t _
    simpa [hp] using step_contract c hr (input t)
  | split l =>
    simp only [Circuit.run, traceSpec, hp]
    congr 2
    apply Array.map_congr_left
    intro t _
    simpa [hp] using step_contract c hr (input t)

theorem split_primitive_parameters (l : Layout) (q : Nat) (hq : q < l.widths.length) :
    (splitPrimitives l)[q]? =
      some (.sliceU (l.widths.getD q 0) (-((l.widths.take q).sum : Int)) false) := by
  simp [splitPrimitives, hq]

theorem connection_identity (l : Layout) (j : Nat) (hj : j < l.order.length) :
    (connections l)[j]? = some (l.order[j], j) := by
  simp [connections, hj]

theorem state_contract (c : Circuit) (state : Unit) (input : Option TV) :
    c.initial = () ∧ (c.transition state input).1 = () ∧
      (c.transition state input).2 = c.step input := by
  exact ⟨rfl, rfl, rfl⟩

theorem public_interface (c : Circuit) :
    c.inputPorts = (if c.plan = .empty then [] else [("din", 1)]) ∧
    c.outputPorts = (if c.plan = .empty then [] else [("dout", 1)]) := by
  cases hp : c.plan <;> simp [Circuit.inputPorts, Circuit.outputPorts, hp]

theorem no_internal_latency (l : Layout) (p : Prim) (h : p ∈ splitPrimitives l) :
    p.stateful = false ∧ p.latency = 0 := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, rfl⟩

end Casper.Munge

namespace Casper.Munge.Drawing
open Source Mask

/-- Source parameters at the reuse_block boundary. Keep mat2str symbolic
    where the editor decides notation. Position is recorded separately. -/
inductive Arg where
  | literal (value : String)
  | mat2str (value : Int)
  deriving DecidableEq, Repr

structure Node where
  name : String
  ref : String
  rect : List Nat
  params : List (String × Arg)
  deriving DecidableEq, Repr

structure Wire where
  src : String
  output : Nat
  dst : String
  input : Nat
  autorouting : Bool
  deriving DecidableEq, Repr

structure Graph where
  nodes : List Node
  wires : List Wire
  deriving DecidableEq, Repr

def convert (name : String) (rect : List Nat) : Node :=
  ⟨name,"xbsIndex_r4/Reinterpret",rect,[("force_arith_type",.literal "on"),
    ("arith_type",.literal "Unsigned"),("force_bin_pt",.literal "on"),("bin_pt",.literal "0")]⟩

def outputName (n i : Nat) :=
  let j := n-i
  (if j = n then "msb_" else "") ++ (if j = 1 then "lsb_" else "") ++ "out" ++ toString j

def splitLane (ws : List Nat) (i : Nat) : Graph :=
  let id := toString (ws.length-i)
  let y := 100+40*i
  let out := outputName ws.length i
  ⟨[⟨"slice"++id,"xbsIndex_r4/Slice",[300,y,350,y+20],
       [("boolean_output",.literal "off"),("nbits",.literal (toString (ws.getD i 0))),
        ("bit1",.literal (toString (-((ws.take i).sum : Int))))]⟩,
     convert ("reinterpret"++id) [500,y,550,y+20],
     ⟨out,"built-in/outport",[700,y,750,y+20],[("Port",.literal (toString (i+1)))]⟩],
    [⟨"bus_in",1,"slice"++id,1,false⟩,⟨"slice"++id,1,"reinterpret"++id,1,false⟩,
     ⟨"reinterpret"++id,1,out,1,false⟩]⟩

def splitter (ws : List Nat) : Graph :=
  let lanes := (List.range ws.length).map (splitLane ws)
  ⟨⟨"bus_in","built-in/inport",[100,100,150,120],[]⟩ :: lanes.flatMap Graph.nodes,
    lanes.flatMap Graph.wires⟩

def joinLane (n i : Nat) : Graph :=
  let id := toString (i+1)
  let y := 100+40*i
  ⟨[⟨"in"++id,"built-in/inport",[100,y,150,y+20],[]⟩,
     convert ("reinterpret"++id) [300,y,350,y+20]],
   [⟨"in"++id,1,"reinterpret"++id,1,true⟩,
    if n > 1 then ⟨"reinterpret"++id,1,"concatenate",i+1,true⟩
    else ⟨"reinterpret"++id,1,"bus_out",1,true⟩]⟩

def joiner (n : Nat) : Graph :=
  let lanes := (List.range n).map (joinLane n)
  let cat : Node := ⟨"concatenate","xbsIndex_r4/Concat",[500,100,550,80+40*n],
    [("num_inputs",.literal (toString n))]⟩
  ⟨⟨"bus_out","built-in/outport",[700,90+20*n,750,110+20*n],[]⟩ ::
      ((if n > 1 then [cat] else []) ++ lanes.flatMap Graph.nodes),
    (if n > 1 then [⟨"concatenate",1,"bus_out",1,true⟩] else []) ++ lanes.flatMap Graph.wires⟩

def portNodes (a : Arithmetic) (bp : Int) (n m : Nat) : List Node :=
  let y := 10*(n+1)
  let z := 10*(m+1)
  [⟨"din","built-in/inport",[40,10+y,70,30+y],[("Port",.literal "1")]⟩,
   ⟨"reinterpret_out","xbsIndex_r4/Reinterpret",[655,10+z,710,30+z],
    [("force_arith_type",.literal "on"),("arith_type",.literal (label a)),
     ("force_bin_pt",.literal "on"),("bin_pt",.mat2str bp)]⟩,
   ⟨"dout","built-in/outport",[780,10+z,810,30+z],[("Port",.literal "1")]⟩]

def widthString (ws : List Nat) := "[" ++ String.intercalate " " (ws.map toString) ++ "]"
def zeros (n : Nat) := if n = 1 then "0" else widthString (List.replicate n 0)

def parentGraph (a : Arithmetic) (bp : Int) (l : Layout) : Graph :=
  let n := l.widths.length
  let m := l.joinInputs
  ⟨portNodes a bp n m ++
    [convert "reinterpret" [95,12+10*(n+1),160,28+10*(n+1)],
     ⟨"split","casper_library_flow_control/bus_expand",[190,10,270,30+20*n],
       [("mode",.literal "divisions of arbitrary size"),("outputNum",.literal (toString n)),
        ("outputWidth",.literal (widthString l.widths)),("outputBinaryPt",.literal (zeros n)),
        ("outputArithmeticType",.literal (zeros n)),("outputToWorkspace",.literal "off")]⟩,
     ⟨"join","casper_library_flow_control/bus_create",[550,10,630,30+20*m],
       [("inputNum",.literal (toString m))]⟩],
    [⟨"reinterpret_out",1,"dout",1,false⟩,⟨"din",1,"reinterpret",1,false⟩,
     ⟨"reinterpret",1,"split",1,false⟩,⟨"join",1,"reinterpret_out",1,false⟩] ++
    (l.order.zip (List.range l.order.length)).map (fun (q,i) => ⟨"split",q+1,"join",i+1,false⟩)⟩

structure Child where
  name : String
  args : Args
  graph : Graph
  format : Option String

structure Annotation where
  format : String
  widths : List Int
  order : List Int
  arithmetic : String
  bits : Int
  bp : Int

structure Diagram where
  graph : Graph
  children : List Child
  annotation : Option Annotation

def draw (p : Params) (plan : Plan) : Diagram :=
  let note := fun bits => some (Annotation.mk "split:%s\njoin:%s\n%s [%d,%d]"
    p.divSize p.order (label p.arithmetic) bits p.binPt)
  match plan with
  | .empty => ⟨⟨[],[]⟩,[],none⟩
  | .bypass bits =>
    ⟨⟨portNodes p.arithmetic p.binPt 1 1,
      [⟨"reinterpret_out",1,"dout",1,false⟩,⟨"din",1,"reinterpret_out",1,false⟩]⟩,[],note bits⟩
  | .split l =>
    ⟨parentGraph p.arithmetic p.binPt l,
     [⟨"split",splitArgs l.widths,splitter l.widths,some (toString l.widths.length ++ " outputs")⟩,
      ⟨"join",joinArgs l.joinInputs,joiner l.joinInputs,none⟩],note l.annotationWidth⟩

theorem output_name (n i : Nat) (hi : i < n) :
    outputName n i = (if i = 0 then "msb_" else "") ++
      (if i+1 = n then "lsb_" else "") ++ "out" ++ toString (n-i) := by
  simp only [outputName, show n-i = n ↔ i = 0 by omega, show n-i = 1 ↔ i+1 = n by omega]

theorem splitter_inventory (ws : List Nat) :
    splitter ws =
      ⟨⟨"bus_in","built-in/inport",[100,100,150,120],[]⟩ ::
          (List.range ws.length).flatMap (fun i => (splitLane ws i).nodes),
        (List.range ws.length).flatMap (fun i => (splitLane ws i).wires)⟩ := by
  simp [splitter, List.flatMap_map]

theorem splitter_parameters (ws : List Nat) (i : Nat) :
    let id := toString (ws.length-i)
    let y := 100+40*i
    splitLane ws i =
      ⟨[⟨"slice"++id,"xbsIndex_r4/Slice",[300,y,350,y+20],
         [("boolean_output",.literal "off"),("nbits",.literal (toString (ws.getD i 0))),
          ("bit1",.literal (toString (-((ws.take i).sum : Int))))]⟩,
        ⟨"reinterpret"++id,"xbsIndex_r4/Reinterpret",[500,y,550,y+20],
         [("force_arith_type",.literal "on"),("arith_type",.literal "Unsigned"),
          ("force_bin_pt",.literal "on"),("bin_pt",.literal "0")]⟩,
        ⟨outputName ws.length i,"built-in/outport",[700,y,750,y+20],
          [("Port",.literal (toString (i+1)))]⟩],
       [⟨"bus_in",1,"slice"++id,1,false⟩,⟨"slice"++id,1,"reinterpret"++id,1,false⟩,
        ⟨"reinterpret"++id,1,outputName ws.length i,1,false⟩]⟩ := rfl

theorem joiner_inventory (n : Nat) :
    joiner n =
      ⟨⟨"bus_out","built-in/outport",[700,90+20*n,750,110+20*n],[]⟩ ::
        ((if 1 < n then [⟨"concatenate","xbsIndex_r4/Concat",[500,100,550,80+40*n],
          [("num_inputs",.literal (toString n))]⟩] else []) ++
          (List.range n).flatMap (fun i => (joinLane n i).nodes)),
        (if 1 < n then [⟨"concatenate",1,"bus_out",1,true⟩] else []) ++
          (List.range n).flatMap (fun i => (joinLane n i).wires)⟩ := by
  simp [joiner,List.flatMap_map]

theorem joiner_parameters (n i : Nat) :
    let id := toString (i+1)
    let y := 100+40*i
    joinLane n i =
      ⟨[⟨"in"++id,"built-in/inport",[100,y,150,y+20],[]⟩,
        ⟨"reinterpret"++id,"xbsIndex_r4/Reinterpret",[300,y,350,y+20],
          [("force_arith_type",.literal "on"),("arith_type",.literal "Unsigned"),
           ("force_bin_pt",.literal "on"),("bin_pt",.literal "0")]⟩],
       [⟨"in"++id,1,"reinterpret"++id,1,true⟩,
        if 1 < n then ⟨"reinterpret"++id,1,"concatenate",i+1,true⟩
        else ⟨"reinterpret"++id,1,"bus_out",1,true⟩]⟩ := rfl

theorem edge_parameters (a : Arithmetic) (bp : Int) (n m : Nat) :
    portNodes a bp n m =
    [⟨"din","built-in/inport",[40,10+10*(n+1),70,30+10*(n+1)],[("Port",.literal "1")]⟩,
     ⟨"reinterpret_out","xbsIndex_r4/Reinterpret",[655,10+10*(m+1),710,30+10*(m+1)],
      [("force_arith_type",.literal "on"),("arith_type",.literal (label a)),
       ("force_bin_pt",.literal "on"),("bin_pt",.mat2str bp)]⟩,
     ⟨"dout","built-in/outport",[780,10+10*(m+1),810,30+10*(m+1)],[("Port",.literal "1")]⟩] := rfl

theorem parameter_strings (ws : List Nat) (n : Nat) :
    widthString ws = "[" ++ String.intercalate " " (ws.map toString) ++ "]" ∧
    zeros n = (if n = 1 then "0" else widthString (List.replicate n 0)) := ⟨rfl,rfl⟩

theorem parent_inventory (a : Arithmetic) (bp : Int) (l : Layout) :
    let n := l.widths.length
    let m := l.joinInputs
    parentGraph a bp l =
    ⟨portNodes a bp n m ++
     [⟨"reinterpret","xbsIndex_r4/Reinterpret",[95,12+10*(n+1),160,28+10*(n+1)],
       [("force_arith_type",.literal "on"),("arith_type",.literal "Unsigned"),
        ("force_bin_pt",.literal "on"),("bin_pt",.literal "0")]⟩,
      ⟨"split","casper_library_flow_control/bus_expand",[190,10,270,30+20*n],
       [("mode",.literal "divisions of arbitrary size"),("outputNum",.literal (toString n)),
        ("outputWidth",.literal (widthString l.widths)),("outputBinaryPt",.literal (zeros n)),
        ("outputArithmeticType",.literal (zeros n)),("outputToWorkspace",.literal "off")]⟩,
      ⟨"join","casper_library_flow_control/bus_create",[550,10,630,30+20*m],
        [("inputNum",.literal (toString m))]⟩],
     [⟨"reinterpret_out",1,"dout",1,false⟩,⟨"din",1,"reinterpret",1,false⟩,
      ⟨"reinterpret",1,"split",1,false⟩,⟨"join",1,"reinterpret_out",1,false⟩] ++
       (connections l).map (fun pair => ⟨"split",pair.1+1,"join",pair.2+1,false⟩)⟩ := rfl

theorem routed_wire (a : Arithmetic) (bp : Int) (l : Layout) (i : Nat) (hi : i < l.order.length) :
    (parentGraph a bp l).wires[4+i]? = some ⟨"split",l.order[i]+1,"join",i+1,false⟩ := by
  rw [parent_inventory]
  simp only [List.cons_append, List.nil_append, Nat.add_comm 4 i, List.getElem?_cons_succ,
    List.getElem?_map, connection_identity l i hi, Option.map_some]

theorem diagram_inventory (p : Params) (l : Layout) (b : Int) :
    draw p .empty = ⟨⟨[],[]⟩,[],none⟩ ∧
    draw p (.bypass b) =
      ⟨⟨portNodes p.arithmetic p.binPt 1 1,
        [⟨"reinterpret_out",1,"dout",1,false⟩,⟨"din",1,"reinterpret_out",1,false⟩]⟩,[],
        some ⟨"split:%s\njoin:%s\n%s [%d,%d]",p.divSize,p.order,label p.arithmetic,b,p.binPt⟩⟩ ∧
    draw p (.split l) =
      ⟨parentGraph p.arithmetic p.binPt l,
        [⟨"split",splitArgs l.widths,splitter l.widths,some (toString l.widths.length ++ " outputs")⟩,
         ⟨"join",joinArgs l.joinInputs,joiner l.joinInputs,none⟩],
        some ⟨"split:%s\njoin:%s\n%s [%d,%d]",p.divSize,p.order,label p.arithmetic,
          l.annotationWidth,p.binPt⟩⟩ := ⟨rfl,rfl,rfl⟩

theorem parameters_contract (l : Layout) :
    childParameters l = (l.equalMode,l.widths.length,l.widths,
      List.replicate l.widths.length 0,List.replicate l.widths.length 0,l.joinInputs) := rfl

end Casper.Munge.Drawing
