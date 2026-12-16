import CasperLean.Blocks.BusScaleComplete

namespace Casper.Blocks
open Casper.HW

/-- Primary executed model accepts EVERY effective lane/factor list, regardless
of how raw MATLAB scalar/row/column/matrix preprocessing produced those values. -/
def busScaleEffective (lanes : List BusScaleLane) (misc : Bool) : Netlist BS :=
  busScaleDrawing lanes misc

theorem busScale_effective_run (lanes : List BusScaleLane) (misc : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busScaleEffective lanes misc).run ins T=busScaleRunStreams lanes misc ins T :=
  busScaleDrawing_run lanes misc ins T

/-- For scalar broadcasts, repmat produces a row even if the original1x1 value
was described as a column. A genuine column vector keeps column orientation. -/
def busScaleExpandVector (complex column : Bool) (originalLength : ℕ) (xs : List ℤ) : List ℤ :=
  if complex then if column && decide (1<originalLength) then xs++xs else dup xs else xs

structure BusScaleShapedP where
  values : BusScaleP
  widthColumn : Bool := false
  bpColumn : Bool := false
  typeColumn : Bool := false
  factorColumn : Bool := false

/-- Independent vector orientations are expanded BEFORE cross-field validation.
This includes legal column-complex graphs and the resulting mixed-orientation
format errors. General raw matrices resolve to effective linear prefixes or
initialization errors outside this one-dimensional frontend adapter. -/
def busScaleShapedResolve (p : BusScaleShapedP) : Except String (Option BusScaleChecked) := do
  let v := p.values
  if v.nBitsIn.isEmpty then return none
  let n ← compCount [v.nBitsIn.length,v.binPtIn.length,v.typeIn.length,v.scaleFactor.length] "input"
  let ws ← repTo v.nBitsIn n
  let bps ← repTo v.binPtIn n
  let ats ← repTo v.typeIn n
  let fs ← repTo v.scaleFactor n
  let ws := busScaleExpandVector v.cmplx p.widthColumn v.nBitsIn.length ws
  let bps := busScaleExpandVector v.cmplx p.bpColumn v.binPtIn.length bps
  let ats := busScaleExpandVector v.cmplx p.typeColumn v.typeIn.length ats
  let fs := busScaleExpandVector v.cmplx p.factorColumn v.scaleFactor.length fs
  let fields ← busExpandDecodeVector ws bps ats
  if fields.any (fun l => l.val.kind=.ignored) then
    throw "Invalid Simulink object name: debus output port after discarded division"
  let lanes := (fields.zip fs).map fun (l,f) =>
    (⟨⟨l.val.width,l.val.bp,l.val.kind=.signed⟩,f⟩ : BusScaleLane)
  have hv : ∀ (l : BusScaleLane), l∈lanes → l.Valid := by
    intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact ⟨a.1.property.1,a.1.property.2.1⟩
  if hn : 0<lanes.length then return some ⟨lanes,hn,hv⟩
  else throw "Input parameter normalization has no components"

def busScaleShaped (p : BusScaleShapedP) : Except String (Netlist BS) := do
  let r ← busScaleShapedResolve p
  match r with
  | none => return Netlist.mk [] [] (busScaleDrawing [] p.values.misc).name
  | some ls => return busScaleEffective ls.val p.values.misc

/-- All independent orientation/complex/misc choices are partitioned, and every
configured graph is an instance of the universal actual effective model. -/
theorem busScale_shaped_run (p : BusScaleShapedP) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    (∃ e, busScaleShaped p=.error e) ∨
    (busScaleShapedResolve p=.ok none ∧ Netlist.sem fuel (busScaleShaped p) ins T=#[]) ∨
    ∃ ls : BusScaleChecked, busScaleShapedResolve p=.ok (some ls) ∧
      Netlist.sem fuel (busScaleShaped p) ins T=busScaleRunStreams ls.val p.values.misc ins T := by
  cases hr : busScaleShapedResolve p with
  | error e => exact Or.inl ⟨e,by simp [busScaleShaped,hr,bind,Except.bind]⟩
  | ok r =>
    cases r with
    | none =>
      right;left
      refine ⟨rfl,?_⟩
      simp [busScaleShaped,hr,bind,pure,Except.bind,Except.pure,Netlist.sem,Netlist.run]
      rfl
    | some ls =>
      right;right
      refine ⟨ls,rfl,?_⟩
      simpa [busScaleShaped,hr,bind,pure,Except.bind,Except.pure,Netlist.sem] using
        busScale_effective_run ls.val p.values.misc ins T

/-- Distinguishes actual column-complex expansion from row adjacency. -/
theorem busScale_column_expansion :
    busScaleExpandVector true true 2 [1,2]=[1,2,1,2] ∧
    busScaleExpandVector true false 2 [1,2]=[1,1,2,2] ∧
    busScaleExpandVector true true 1 [1,1]=[1,1,1,1] := by decide

/-- The legal column example instantiates the ACTUAL executed four-lane graph,
with source factor order [-1,-2,-1,-2], not adjacent row duplication. -/
theorem busScale_column_graph (misc : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busScaleEffective [⟨⟨1,0,false⟩,(-1)⟩,⟨⟨2,0,false⟩,(-2)⟩,
      ⟨⟨1,0,false⟩,(-1)⟩,⟨⟨2,0,false⟩,(-2)⟩] misc).run ins T =
    busScaleRunStreams [⟨⟨1,0,false⟩,(-1)⟩,⟨⟨2,0,false⟩,(-2)⟩,
      ⟨⟨1,0,false⟩,(-1)⟩,⟨⟨2,0,false⟩,(-2)⟩] misc ins T :=
  busScale_effective_run _ misc ins T

/-- Universal legal-configuration witness uses the actual source-compatible
legacy generator; it quantifies all effective widths, binary points, signedness,
and unrestricted integer factors rather than choosing a fixed word format. -/
theorem busScale_effective_admissible (lanes : List BusScaleLane) (misc : Bool)
    (hn : 0<lanes.length) :
    busScale (busScaleParams lanes false misc)=.ok (busScaleEffective lanes misc) :=
  busScale_generate lanes false misc hn

/-- Misc is an immediate, ungated optional channel for every effective graph,
independent of data presence, width, arithmetic mode, and scale factors. -/
theorem busScale_effective_misc (lanes : List BusScaleLane)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t≤T) :
    (((busScaleEffective lanes true).run ins T)[1]?.bind (·[t]?)).getD none =
      (ins[1]?.bind (·[t]?)).getD none := by
  rw [busScale_effective_run]
  simp [busScaleRunStreams,busScaleRunInput,show t<T+1 by omega]

/-- The local source Scale primitive changes exactly the declared binary point;
all raw payload/width/signedness/Boolean bits are retained until packing. -/
theorem busScale_scale_metadata (factor : ℤ) (v : TV) :
    (Prim.scale factor).evalComb [v]=some ⟨{v.ty with bp:=v.ty.bp-factor},v.bits⟩ := rfl

/-- Every effective graph, including nonadjacent column-complex source expansion,
executes the independent all-width optional bit-packing prefix specification. -/
theorem busScale_effective_complete (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ l∈ls,l.Valid) (misc : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busScaleEffective ls misc).run ins T=scaleOptionalStreams ls misc ins T :=
  busScale_optional_prefix ls hn hv misc ins T

theorem busScale_shaped_complete (p : BusScaleShapedP) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    (∃ e,busScaleShaped p=.error e) ∨
    (busScaleShapedResolve p=.ok none ∧ Netlist.sem fuel (busScaleShaped p) ins T=#[]) ∨
    ∃ ls : BusScaleChecked,busScaleShapedResolve p=.ok (some ls) ∧
      Netlist.sem fuel (busScaleShaped p) ins T=scaleOptionalStreams ls.val p.values.misc ins T := by
  rcases busScale_shaped_run p fuel T ins with he | he | ⟨ls,hr,he⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · refine Or.inr (Or.inr ⟨ls,hr,?_⟩)
    rw [he,←busScaleDrawing_run]
    exact busScale_optional_prefix ls.val ls.property.1 ls.property.2 p.values.misc ins T

/-- Column witness is bound to the independent contract, not merely a graph name. -/
theorem busScale_column_complete (misc : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    let ls : List BusScaleLane := [⟨⟨1,0,false⟩,-1⟩,⟨⟨2,0,false⟩,-2⟩,
      ⟨⟨1,0,false⟩,-1⟩,⟨⟨2,0,false⟩,-2⟩]
    (busScaleEffective ls misc).run ins T=scaleOptionalStreams ls misc ins T := by
  apply busScale_effective_complete
  · decide
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> norm_num [BusScaleLane.Valid,BusExpandLane.Valid]

/-- Exact interface and horizon: one public data port plus optional misc, with
one present/absent sample slot per clock and no hidden startup prefix. -/
theorem busScale_effective_shape (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ l∈ls,l.Valid) (misc : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    ((busScaleEffective ls misc).run ins T).size=(if misc then 2 else 1) ∧
      ∀ stream∈(busScaleEffective ls misc).run ins T,stream.size=T+1 := by
  rw [busScale_effective_complete ls hn hv misc ins T]
  cases misc <;> simp [scaleOptionalStreams]

/-- Exact same-cycle independence from every preceding/future optional sample. -/
theorem busScale_effective_same_cycle (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ l∈ls,l.Valid) (misc : Bool) (ins js : Array (Array (Option TV)))
    (T U t u : ℕ) (ht : t≤T) (hu : u≤U)
    (he : (ins[0]?.bind (·[t]?)).getD none=(js[0]?.bind (·[u]?)).getD none) :
    (((busScaleEffective ls misc).run ins T)[0]?.bind (·[t]?)).getD none=
      (((busScaleEffective ls misc).run js U)[0]?.bind (·[u]?)).getD none := by
  unfold busScaleEffective
  rw [busScale_optional_drawing ls hn hv misc ins T t ht,
    busScale_optional_drawing ls hn hv misc js U u hu,he]

end Casper.Blocks
