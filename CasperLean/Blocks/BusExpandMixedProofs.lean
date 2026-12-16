/- Mixed arbitrary-size bus_expand: source-faithful generator normalization.
   Source: casper-astro/mlib_devel m2021a @ 0b8150e7eac330f9a32a30974579a92c6bc01218,
   casper_library/bus_expand_init.m, SHA-256
   8c427daa6140482e4bab3c393d9b2023523232bd1dfe50c193ed4518a6c2c195.
   The generator model covers the default outputToWorkspace='off' path. -/
import CasperLean.Blocks.BusExpandRunProofs

namespace Casper.Blocks
open Casper.HW

inductive BusExpandMixedKind | unsigned | signed | boolean | ignored
  deriving DecidableEq, Repr

structure BusExpandMixedLane where
  width : ℕ
  bp : ℤ
  kind : BusExpandMixedKind
  deriving Repr

def BusExpandMixedKind.code : BusExpandMixedKind → ℤ
  | .unsigned => 0 | .signed => 1 | .boolean => 2 | .ignored => 9

def BusExpandMixedKind.kept : BusExpandMixedKind → Bool
  | .ignored => false | _ => true

def BusExpandMixedLane.Valid (l : BusExpandMixedLane) : Prop :=
  0 < l.width ∧ l.bp ≤ l.width ∧ (l.kind = .boolean → l.width = 1 ∧ l.bp = 0)

def BusExpandMixedLane.ty (l : BusExpandMixedLane) : Ty :=
  if l.kind = .boolean then {w := 1, bool := true}
  else {w := l.width, arith := if l.kind = .signed then .signed else .unsigned, bp := l.bp}

def busExpandMixedParams (lanes : List BusExpandMixedLane) : BusExpandP :=
  ⟨false,0,lanes.map (fun a => (a.width : ℤ)),lanes.map (·.bp),lanes.map (·.kind.code)⟩

def busExpandMixedWidths (lanes : List BusExpandMixedLane) : List ℕ := lanes.map (·.width)
def busExpandMixedOffset (lanes : List BusExpandMixedLane) (q : ℕ) : ℕ :=
  ((busExpandMixedWidths lanes).take q).sum
/-- The physical output port, 1-based, counts only retained preceding divisions. -/
def busExpandMixedPort (lanes : List BusExpandMixedLane) (q : ℕ) : ℕ :=
  ((lanes.take q).filter (fun l => l.kind.kept)).length + 1

def busExpandMixedLane (lanes : List BusExpandMixedLane) (q : ℕ) : BusExpandMixedLane :=
  lanes.getD q ⟨0,0,.ignored⟩

def busExpandMixedName (N : ℕ) : BE → String
  | .busIn => "bus_in" | .slice k => s!"slice{k}" | .reint k => s!"reinterpret{k}"
  | .out k =>
    let s := s!"out{k}"
    let s := if k = 1 then "lsb_" ++ s else s
    if k = N then "msb_" ++ s else s

def busExpandMixedBlocks (lanes : List BusExpandMixedLane) (q : ℕ) : List (BE × Prim) :=
  let k := lanes.length-q
  let l := busExpandMixedLane lanes q
  if !l.kind.kept then [] else
    [(.slice k,.sliceU l.width (-(busExpandMixedOffset lanes q : ℤ)) (l.kind = .boolean))] ++
    (if l.kind = .boolean then [] else
      [(.reint k,.reinterpret (if l.kind = .signed then .signed else .unsigned) l.bp)]) ++
    [(.out k,.outport (busExpandMixedPort lanes q))]

def busExpandMixedWires (lanes : List BusExpandMixedLane) (q : ℕ) : List (Wire BE) :=
  let k := lanes.length-q
  let l := busExpandMixedLane lanes q
  if !l.kind.kept then [] else
    [⟨.busIn,1,.slice k,1⟩] ++
    (if l.kind = .boolean then [] else [⟨.slice k,1,.reint k,1⟩]) ++
    [⟨if l.kind = .boolean then .slice k else .reint k,1,.out k,1⟩]

/-- Explicit raw drawing; ignored divisions still contribute to the bit offset. -/
def busExpandMixedDrawing (lanes : List BusExpandMixedLane) : Netlist BE :=
  {blocks := [(.busIn,.inport 1)] ++ (List.range lanes.length).flatMap (busExpandMixedBlocks lanes),
   wires := (List.range lanes.length).flatMap (busExpandMixedWires lanes),
   name := busExpandMixedName lanes.length}

private theorem bmx_forIn_congr {α β : Type} (l : List α)
    (f g : α → β → Except String (ForInStep β)) (init : β)
    (h : ∀ a ∈ l, ∀ s, f a s = g a s) : forIn l init f = forIn l init g := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons]
    rw [h a (by simp)]
    congr 1
    funext s
    cases s with
    | done s => rfl
    | yield s => exact ih s (fun x hx => h x (by simp [hx]))

private def bmxAt (l : List ℤ) (i : ℕ) : Except String ℤ :=
  match l[i]? with | some v => pure v | none => throw "Index exceeds the number of array elements"

private def bmxValidStep (lanes : List BusExpandMixedLane) (d : ℕ) (_ : PUnit) :
    Except String (ForInStep PUnit) := do
  let w ← bmxAt (lanes.map (fun a => (a.width : ℤ))) d
  let bp ← bmxAt (lanes.map (·.bp)) d
  let t ← bmxAt (lanes.map (·.kind.code)) d
  if w ≤ 0 then throw "Need non-zero output width!"
  if bp > w then throw "Binary point > output width makes no sense!"
  if t ∉ [9,2,1,0] then throw "Arithmetic type must be one of 0,1,2,9!"
  if t = 2 ∧ (w ≠ 1 ∨ bp ≠ 0) then throw "Division width must be 1 and binary point 0 for Boolean"
  return .yield PUnit.unit

private abbrev BmxState := List (BE × Prim) × List (Wire BE) × ℤ × ℕ
private def bmxMakeStep (lanes : List BusExpandMixedLane) (q : ℕ) (s : BmxState) :
    Except String (ForInStep BmxState) := do
  let mut blocks := s.1
  let mut wires := s.2.1
  let mut acc := s.2.2.1
  let mut port := s.2.2.2
  let w ← bmxAt (lanes.map (fun a => (a.width : ℤ))) q
  let bp ← bmxAt (lanes.map (·.bp)) q
  let t ← bmxAt (lanes.map (·.kind.code)) q
  if t ≠ 9 then
    let k := lanes.length-q
    blocks := blocks ++ [(.slice k,.sliceU w.toNat (-acc) (t = 2))]
    wires := wires ++ [⟨.busIn,1,.slice k,1⟩]
    let src := if t = 2 then BE.slice k else BE.reint k
    if t ≠ 2 then
      blocks := blocks ++ [(.reint k,.reinterpret (if t = 1 then .signed else .unsigned) bp)]
      wires := wires ++ [⟨.slice k,1,.reint k,1⟩]
    blocks := blocks ++ [(.out k,.outport port)]
    wires := wires ++ [⟨src,1,.out k,1⟩]
    port := port+1
  acc := acc+w
  return .yield (blocks,wires,acc,port)

private def bmxProgram (lanes : List BusExpandMixedLane) : Except String (Netlist BE) := do
  let _ ← forIn (List.range lanes.length) PUnit.unit (bmxValidStep lanes)
  let s ← forIn (List.range lanes.length) ([(BE.busIn,Prim.inport 1)],[],0,1) (bmxMakeStep lanes)
  return (Netlist.mk s.1 s.2.1 (busExpandMixedName lanes.length)).clean

private theorem bmx_eq_program (lanes : List BusExpandMixedLane) :
    busExpand (busExpandMixedParams lanes) = bmxProgram lanes := by
  by_cases h1 : lanes.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h1
    cases a with
    | mk w bp k =>
      cases k <;> simp [busExpand,busExpandMixedParams,bmxProgram,bmxValidStep,
        bmxMakeStep,bmxAt,BusExpandMixedKind.code,List.forIn_cons] <;> rfl
  · simp only [busExpand,busExpandMixedParams,bmxProgram,Bool.not_false,Bool.false_eq_true,
      List.length_map,ne_eq,not_true_eq_false,false_and,false_or,↓reduceIte,Int.toNat_natCast,h1]
    rfl

private theorem bmx_lane_get (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length) :
    lanes[q]? = some (busExpandMixedLane lanes q) := by
  simp [List.getElem?_eq_getElem hq,busExpandMixedLane]

private theorem bmx_valid_step (lanes : List BusExpandMixedLane)
    (hv : ∀ l ∈ lanes, l.Valid) (q : ℕ) (hq : q < lanes.length) (s : PUnit) :
    bmxValidStep lanes q s = .ok (.yield s) := by
  have hl : (busExpandMixedLane lanes q).Valid := by
    apply hv
    simp [busExpandMixedLane,List.getElem?_eq_getElem hq]
  have hb : ¬ (busExpandMixedLane lanes q).bp > ((busExpandMixedLane lanes q).width : ℤ) := not_lt.mpr hl.2.1
  cases s
  cases hk : (busExpandMixedLane lanes q).kind <;>
    simp [bmxValidStep,bmxAt,List.getElem?_map,bmx_lane_get lanes q hq,hb,hk,
      BusExpandMixedKind.code,hl.1.ne'] <;> try rfl
  case boolean =>
    obtain ⟨hw,hbp⟩ := hl.2.2 hk
    simp [hw,hbp]
    rfl

private def bmxDrawStep (lanes : List BusExpandMixedLane) (q : ℕ) (s : BmxState) : BmxState :=
  let l := busExpandMixedLane lanes q
  let k := lanes.length-q
  if !l.kind.kept then (s.1,s.2.1,s.2.2.1+l.width,s.2.2.2)
  else (s.1 ++ [(.slice k,.sliceU l.width (-s.2.2.1) (l.kind = .boolean))] ++
      (if l.kind = .boolean then [] else [(.reint k,.reinterpret (if l.kind = .signed then .signed else .unsigned) l.bp)]) ++
      [(.out k,.outport s.2.2.2)],
    s.2.1 ++ [⟨.busIn,1,.slice k,1⟩] ++
      (if l.kind = .boolean then [] else [⟨.slice k,1,.reint k,1⟩]) ++
      [⟨if l.kind = .boolean then .slice k else .reint k,1,.out k,1⟩],s.2.2.1+l.width,s.2.2.2+1)

private theorem bmx_make_step (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q < lanes.length) (s : BmxState) :
    bmxMakeStep lanes q s = .ok (.yield (bmxDrawStep lanes q s)) := by
  cases hk : (busExpandMixedLane lanes q).kind <;>
    simp [bmxMakeStep,bmxDrawStep,bmxAt,List.getElem?_map,bmx_lane_get lanes q hq,
      BusExpandMixedKind.code,BusExpandMixedKind.kept,hk,List.append_assoc] <;> rfl

private theorem bmx_validation (lanes : List BusExpandMixedLane) (hv : ∀ l ∈ lanes, l.Valid) :
    forIn (List.range lanes.length) PUnit.unit (bmxValidStep lanes) = .ok PUnit.unit := by
  rw [bmx_forIn_congr _ _ (fun _ s => pure (.yield s)) _
    (by intro q hq s; exact bmx_valid_step lanes hv q (List.mem_range.mp hq) s)]
  simp [List.forIn_pure_yield_eq_foldl]
  rfl

private theorem bmx_offset_succ (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length) :
    busExpandMixedOffset lanes (q+1) = busExpandMixedOffset lanes q + (busExpandMixedLane lanes q).width := by
  have hqw : q < (busExpandMixedWidths lanes).length := by simpa [busExpandMixedWidths] using hq
  unfold busExpandMixedOffset
  rw [List.sum_take_succ _ q hqw]
  simp [busExpandMixedWidths,busExpandMixedLane,List.getElem?_eq_getElem hq]

private theorem bmx_port_succ (lanes : List BusExpandMixedLane) (q : ℕ) (hq : q < lanes.length) :
    busExpandMixedPort lanes (q+1) = busExpandMixedPort lanes q +
      if (busExpandMixedLane lanes q).kind.kept then 1 else 0 := by
  unfold busExpandMixedPort
  rw [List.take_succ_eq_append_getElem hq,List.filter_append]
  cases hk : (busExpandMixedLane lanes q).kind <;>
    simp [busExpandMixedLane,List.getElem?_eq_getElem hq] at hk
  all_goals simp [hk,BusExpandMixedKind.kept]

private theorem bmx_fold (lanes : List BusExpandMixedLane) (n : ℕ) (hn : n ≤ lanes.length) :
    (List.range n).foldl (fun s q => bmxDrawStep lanes q s)
        ([(BE.busIn, Prim.inport 1)], [], 0, 1) =
      ([(BE.busIn, Prim.inport 1)] ++ (List.range n).flatMap (busExpandMixedBlocks lanes),
       (List.range n).flatMap (busExpandMixedWires lanes),
       (busExpandMixedOffset lanes n : ℤ), busExpandMixedPort lanes n) := by
  induction n with
  | zero => simp [busExpandMixedOffset,busExpandMixedPort,busExpandMixedWidths]
  | succ n ih =>
    have hq : n < lanes.length := by omega
    rw [List.range_succ,List.foldl_append,ih (by omega)]
    cases hk : (busExpandMixedLane lanes n).kind <;>
      simp [bmxDrawStep,busExpandMixedBlocks,busExpandMixedWires,
        bmx_offset_succ lanes n hq,bmx_port_succ lanes n hq,hk,
        BusExpandMixedKind.kept,List.flatMap_append,Nat.cast_add,List.append_assoc]

/-- For legal full-length vectors the actual initializer returns its mixed
raw drawing after its standard cleanup, including discarded divisions. -/
theorem busExpandMixed_generate_clean (lanes : List BusExpandMixedLane)
    (hv : ∀ l ∈ lanes, l.Valid) :
    busExpand (busExpandMixedParams lanes) = .ok (busExpandMixedDrawing lanes).clean := by
  rw [bmx_eq_program]
  unfold bmxProgram
  rw [bmx_validation lanes hv]
  change (do
    let s ← forIn (List.range lanes.length) ([(BE.busIn,Prim.inport 1)],[],0,1)
      (bmxMakeStep lanes)
    pure (Netlist.mk s.1 s.2.1 (busExpandMixedName lanes.length)).clean) = _
  rw [bmx_forIn_congr _ _ (fun q s => pure (.yield (bmxDrawStep lanes q s))) _
    (by intro q hq s; exact bmx_make_step lanes q (List.mem_range.mp hq) s)]
  rw [List.forIn_pure_yield_eq_foldl,bmx_fold lanes lanes.length (by omega)]
  rfl

end Casper.Blocks
