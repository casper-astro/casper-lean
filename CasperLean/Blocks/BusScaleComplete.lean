import CasperLean.Blocks.BusScaleCompleteOptional
import CasperLean.Blocks.BusExpandComplete

namespace Casper.Blocks
open Casper.HW

abbrev BusScaleChecked := {ls : List BusScaleLane // 0<ls.length ∧ ∀ l∈ls, l.Valid}

/-- Canonical row-vector adapter: scalar/full-length parameters are normalized
before row-complex adjacent duplication. Other effective source shapes use
BusScaleCompleteShapes. Ignored debus divisions are initialization errors:
the source subsequently connects every original index1..N, beyond compact K. -/
def busScaleFullResolve (p : BusScaleP) : Except String (Option BusScaleChecked) := do
  if p.nBitsIn.isEmpty then return none
  let comp ← compCount [p.nBitsIn.length,p.binPtIn.length,p.typeIn.length,p.scaleFactor.length] "input"
  let ws ← repTo p.nBitsIn comp
  let bps ← repTo p.binPtIn comp
  let ats ← repTo p.typeIn comp
  let fs ← repTo p.scaleFactor comp
  let fields ← busExpandDecodeVector ws bps ats
  if fields.any (fun l => l.val.kind=.ignored) then
    throw "Invalid Simulink object name: debus output port after discarded division"
  let pairs := fields.zip fs
  let pairs := if p.cmplx then pairs.flatMap (fun a => [a,a]) else pairs
  let lanes := pairs.map fun (l,f) =>
    (⟨⟨l.val.width,l.val.bp,l.val.kind=.signed⟩,f⟩ : BusScaleLane)
  have hv : ∀ (l : BusScaleLane), l∈lanes → l.Valid := by
    intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact ⟨a.1.property.1,a.1.property.2.1⟩
  if hn : 0<lanes.length then return some ⟨lanes,hn,hv⟩
  else throw "Input parameter normalization has no components"

/-- Resolved row-vector wrapper. Empty initialization is a successful empty
drawing. Boolean1/BP0 divisions are canonically represented as unsigned1 before
Scale→packing; the local metadata erasure theorem below discharges that step. -/
def busScaleFull (p : BusScaleP) : Except String (Netlist BS) := do
  let resolved ← busScaleFullResolve p
  match resolved with
  | none => return Netlist.mk [] [] (busScaleDrawing [] p.misc).name
  | some ls => return busScaleDrawing ls.val p.misc

/-- The physical Scale changes BP, but the source's bus_create reinterpret erases
that metadata. Every raw bit/width is preserved, independent of scale factor. -/
theorem busScale_scale_then_pack (factor : ℤ) (x : TV) :
    ((Prim.scale factor).evalComb [x]).bind (fun y => (Prim.reinterpret .unsigned 0).evalComb [y]) =
      some ⟨{w:=x.ty.w},x.bits⟩ := rfl

/-- Explicit local Boolean erasure law; no metadata-preservation claim is made
about the internal Scale output before its source-mandated reinterpret. -/
theorem busScale_boolean_normalization (factor : ℤ) (b : ℕ) :
    ((Prim.scale factor).evalComb [⟨{w:=1,bool:=true},b⟩]).bind
      (fun y => (Prim.reinterpret .unsigned 0).evalComb [y]) =
    ((Prim.scale factor).evalComb [⟨{w:=1},b⟩]).bind
      (fun y => (Prim.reinterpret .unsigned 0).evalComb [y]) := rfl

/-- The exact source Boolean Slice→Scale→bus_create chain agrees with the
canonical unsigned representation, including missing/invalid slice behavior. -/
theorem busScale_boolean_slice_normalization (offset factor : ℤ) (x : TV) :
    ((Prim.sliceU 1 offset true).evalComb [x]).bind (fun z =>
      ((Prim.scale factor).evalComb [z]).bind (fun y => (Prim.reinterpret .unsigned 0).evalComb [y])) =
    ((Prim.sliceU 1 offset false).evalComb [x]).bind (fun z =>
      ((Prim.scale factor).evalComb [z]).bind (fun y => (Prim.reinterpret .unsigned 0).evalComb [y])) := by
  simp [Prim.evalComb,Prim.sliceTy]
  split_ifs <;> rfl

/-- Total successful/error/empty partition of every represented raw vector and
both complex/misc switches. The positive branch is the actual optimized graph. -/
theorem busScale_full_run (p : BusScaleP) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    (∃ err, busScaleFull p=.error err) ∨
    (busScaleFullResolve p=.ok none ∧ Netlist.sem fuel (busScaleFull p) ins T=#[]) ∨
    ∃ ls : BusScaleChecked, busScaleFullResolve p=.ok (some ls) ∧
      Netlist.sem fuel (busScaleFull p) ins T=busScaleRunStreams ls.val p.misc ins T := by
  cases hr : busScaleFullResolve p with
  | error e => exact Or.inl ⟨e,by simp [busScaleFull,hr,bind,Except.bind]⟩
  | ok resolved =>
    cases resolved with
    | none =>
      right;left
      refine ⟨rfl,?_⟩
      simp [busScaleFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem,Netlist.run]
      rfl
    | some ls =>
      right;right
      refine ⟨ls,rfl,?_⟩
      simpa [busScaleFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem] using
        busScaleDrawing_run ls.val p.misc ins T

/-- Independent public result: raw bits are packed back in the same order,
while all output arithmetic/BP/Boolean metadata is canonical unsigned/BP0. -/
def BusScaleWord (width : ℕ) (input output : TV) : Prop :=
  output.ty={w:=width} ∧ output.bits=input.bits%2^width ∧ output.bits<2^width ∧
  output.val=(output.bits:ℤ) ∧ ∀ j<width, output.bits.testBit j=input.bits.testBit j

theorem busScale_word (width : ℕ) (input : TV) :
    BusScaleWord width input ⟨{w:=width},input.bits%2^width⟩ := by
  refine ⟨rfl,rfl,Nat.mod_lt _ (by positivity),by simp [TV.val,Casper.Fixed.ofBits],?_⟩
  intro j hj
  simp [Nat.testBit_mod_two_pow,hj]

/-- Public complete word theorem. The normalization-success premise is computed
solely from raw mask parameters, never an assumed output or local step contract. -/
theorem busScale_full_value (p : BusScaleP) (ls : BusScaleChecked)
    (hr : busScaleFullResolve p=.ok (some ls)) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (v : TV) (ht : t≤T)
    (hw : v.ty.w=(busScaleWidths ls.val).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none=some v) :
    ∃ y, ((Netlist.sem fuel (busScaleFull p) ins T)[0]?.bind (·[t]?)).getD none=some y ∧
      BusScaleWord (busScaleWidths ls.val).sum v y := by
  have hv := busScale_sem_value ls.val false p.misc ls.property.1 ls.property.2 fuel T t ins v ht
    (by simpa [busScaleExpanded] using hw) hx
  rw [busScale_generate ls.val false p.misc ls.property.1] at hv
  refine ⟨_,?_,busScale_word _ v⟩
  simpa [busScaleFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem,busScaleExpanded,busScaleOutput] using hv

/-- Empty n_bits is the source's successful emptied initialization for all flags. -/
theorem busScale_empty (p : BusScaleP) (he : p.nBitsIn=[]) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) : Netlist.sem fuel (busScaleFull p) ins T=#[] := by
  simp [busScaleFull,busScaleFullResolve,he,bind,pure,Except.bind,Except.pure,Netlist.sem,Netlist.run]
  rfl

/-- Complete independent finite-prefix contract for every represented raw mask.
The positive branch allows arbitrary actual input widths/tags, absence and
history; each output is the mathematical optional field packing specification. -/
theorem busScale_full_complete (p : BusScaleP) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    (∃ err,busScaleFull p=.error err) ∨
    (busScaleFullResolve p=.ok none ∧ Netlist.sem fuel (busScaleFull p) ins T=#[]) ∨
    ∃ ls : BusScaleChecked,busScaleFullResolve p=.ok (some ls) ∧
      Netlist.sem fuel (busScaleFull p) ins T=scaleOptionalStreams ls.val p.misc ins T := by
  rcases busScale_full_run p fuel T ins with he | he | ⟨ls,hr,he⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · refine Or.inr (Or.inr ⟨ls,hr,?_⟩)
    rw [he,←busScaleDrawing_run]
    exact busScale_optional_prefix ls.val ls.property.1 ls.property.2 p.misc ins T

/-- No preceding/future input or scale-factor-dependent metadata can affect the
public current sample: exact all-width same-cycle production/absence. -/
theorem busScale_full_sample (p : BusScaleP) (ls : BusScaleChecked)
    (hr : busScaleFullResolve p=.ok (some ls)) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t≤T) :
    ((Netlist.sem fuel (busScaleFull p) ins T)[0]?.bind (·[t]?)).getD none=
      scaleOptionalSample ls.val ((ins[0]?.bind (·[t]?)).getD none) := by
  simpa [busScaleFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem] using
    busScale_optional_drawing ls.val ls.property.1 ls.property.2 p.misc ins T t ht

end Casper.Blocks
