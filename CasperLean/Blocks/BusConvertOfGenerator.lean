/- Exact initializer normalization for overflow-enabled bus_convert. -/
import CasperLean.Blocks.BusConvertOfStructure

namespace Casper.Blocks
open Casper.HW Casper.Fixed Casper.Convert

private def bvoVectors (lanes : List BusConvertLane) : List (List ℤ) :=
  [lanes.map (fun l => (l.input.width : ℤ)),lanes.map (fun l => l.input.bp),
   lanes.map (fun l => if l.input.signed then 1 else 0),lanes.map (fun l => (l.outputWidth : ℤ)),
   lanes.map (fun l => l.outputBp),lanes.map BusConvertLane.outputTypeCode,
   lanes.map BusConvertLane.overflowCode,lanes.map (fun l => l.quant.code)]

private theorem bvo_expand (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (hn : 0 < lanes.length) :
    (busConvertOfParams lanes L m).expand = .ok (bvoVectors lanes) := by
  have h := busConvertParams_expand lanes L m hn
  change (busConvertOfParams lanes L m).expand = .ok (bvoVectors lanes) at h
  exact h

private abbrev BVOState := List (BV × Prim) × List (Wire BV) × Option Quant

private def bvoStep (lanes : List BusConvertLane) (L : ℕ) (i : ℕ) (s : BVOState) :
    Except String (ForInStep BVOState) := do
  let mut blocks := s.1
  let mut wires := s.2.1
  let mut quant := s.2.2
  let t := (lanes.map BusConvertLane.outputTypeCode).getD i 0
  if t ≠ 0 ∧ t ≠ 1 then throw "bus_convert_init: unknown arithmetic type"
  match (lanes.map (fun l => l.quant.code)).getD i 0 with
  | 0 => quant := some .truncate | 1 => quant := some .roundInf | 2 => quant := some .roundEven
  | _ => pure ()
  let some q := quant | throw "Unrecognized function or variable 'quant'"
  let o ← match (lanes.map BusConvertLane.overflowCode).getD i 0 with
    | 0 => pure Ovf.wrap | 1 => pure Ovf.saturate
    | 2 => throw "Flag as error: not modelled" | _ => throw "Unrecognized function or variable 'oflow'"
  let bi := (lanes.map (fun l => (l.input.width : ℤ))).getD i 0
  let pi := (lanes.map (fun l => l.input.bp)).getD i 0
  let bo := (lanes.map (fun l => (l.outputWidth : ℤ))).getD i 0
  let po := (lanes.map (fun l => l.outputBp)).getD i 0
  let conv : Prim := .lib "casper_library_misc/convert_of"
    [("bit_width_i",toString bi),("binary_point_i",toString pi),
     ("bit_width_o",toString bo),("binary_point_o",toString po),
     ("csp_latency",toString L),("overflow",ovfStr o),
     ("quantization",if q = .roundEven then "Round  (unbiased: even values)" else quantStr q)]
    1 2 (Netlist.sem 64 (convertOfNl ⟨bi,pi,bo,po,q,o,L⟩))
  blocks := blocks ++ [(.conv (i+1),conv)]
  wires := wires ++ [⟨.debus,i+1,.conv (i+1),1⟩]
  return .yield (blocks,wires,quant)

private def bvoDrawStep (lanes : List BusConvertLane) (L : ℕ) (i : ℕ) (s : BVOState) : BVOState :=
  (s.1 ++ [(.conv (i+1),(busConvertOfAt lanes i).convertOfPrim L)],
   s.2.1 ++ [⟨.debus,i+1,.conv (i+1),1⟩],some (busConvertOfAt lanes i).quant.mode)

private theorem bvoStep_ok (lanes : List BusConvertLane) (L i : ℕ) (hi : i < lanes.length)
    (s : BVOState) : bvoStep lanes L i s = .ok (.yield (bvoDrawStep lanes L i s)) := by
  cases hq : (lanes[i]'hi).quant <;> cases ho : (lanes[i]'hi).overflow <;>
    cases ht : (lanes[i]'hi).outputSigned <;>
    simp [bvoStep,bvoDrawStep,busConvertOfAt,busConvertOfDefault,BusConvertLane.convertOfPrim,
      BusConvertLane.convertOfParams,BusConvertLane.outputTypeCode,BusConvertLane.overflowCode,
      BusConvertQuant.code,BusConvertQuant.mode,List.getElem?_map,List.getElem?_eq_getElem hi,hq,ho,ht] <;> rfl

private theorem bvoForIn_congr {α β : Type} (l : List α)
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

private theorem bvoFold_components (lanes : List BusConvertLane) (L : ℕ) (is : List ℕ)
    (bs : List (BV × Prim)) (ws : List (Wire BV)) (q : Option Quant) :
    let s := is.foldl (fun s i => bvoDrawStep lanes L i s) (bs,ws,q)
    s.1 = bs ++ is.map (fun i => (.conv (i+1),(busConvertOfAt lanes i).convertOfPrim L)) ∧
    s.2.1 = ws ++ is.map (fun i => ⟨.debus,i+1,.conv (i+1),1⟩) := by
  induction is generalizing bs ws q with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons,List.map_cons,bvoDrawStep]
    obtain ⟨h1,h2⟩ := ih (bs ++ [(.conv (i+1),(busConvertOfAt lanes i).convertOfPrim L)])
      (ws ++ [⟨.debus,i+1,.conv (i+1),1⟩]) (some (busConvertOfAt lanes i).quant.mode)
    constructor
    · calc
        _ = (bs ++ [(.conv (i+1),(busConvertOfAt lanes i).convertOfPrim L)]) ++
          is.map (fun i => (.conv (i+1),(busConvertOfAt lanes i).convertOfPrim L)) := h1
        _ = _ := by simp [List.append_assoc]
    · calc
        _ = (ws ++ [⟨.debus,i+1,.conv (i+1),1⟩]) ++
          is.map (fun i => ⟨.debus,i+1,.conv (i+1),1⟩) := h2
        _ = _ := by simp [List.append_assoc]

private theorem bvoForIn_components (lanes : List BusConvertLane) (L : ℕ)
    (bs : List (BV × Prim)) (ws : List (Wire BV)) (q : Option Quant) :
    ∃ q', forIn (List.range lanes.length) (bs,ws,q) (bvoStep lanes L) =
      .ok (bs ++ (List.range lanes.length).map (fun i => (.conv (i+1),(busConvertOfAt lanes i).convertOfPrim L)),
        ws ++ (List.range lanes.length).map (fun i => ⟨.debus,i+1,.conv (i+1),1⟩), q') := by
  rw [bvoForIn_congr _ _ (fun i s => pure (.yield (bvoDrawStep lanes L i s))) _
    (by intro i hi s; exact bvoStep_ok lanes L i (List.mem_range.mp hi) s)]
  rw [List.forIn_pure_yield_eq_foldl]
  let s := (List.range lanes.length).foldl (fun s i => bvoDrawStep lanes L i s) (bs,ws,q)
  have hs := bvoFold_components lanes L (List.range lanes.length) bs ws q
  change s.1 = _ ∧ s.2.1 = _ at hs
  refine ⟨s.2.2, ?_⟩
  change Except.ok s = .ok (bs ++ _, ws ++ _, s.2.2)
  apply congrArg Except.ok
  exact Prod.ext hs.1 (Prod.ext hs.2 rfl)

/-- The actual initializer produces the explicit overflow-enabled drawing followed by cleanup. -/
theorem busConvertOf_eq_clean (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) :
    busConvert (busConvertOfParams lanes L m) = .ok (busConvertOfDrawing lanes L m).clean := by
  unfold busConvert
  rw [bvo_expand lanes L m hn]
  dsimp [bvoVectors,busConvertOfParams,busConvertParams]
  cases m <;> simp only [Bind.bind,Except.bind,List.length_map,Bool.false_eq_true,↓reduceIte]
  case false =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.din,.inport 1),(.debus,busConvertOfExpand lanes)], [⟨.din,1,.debus,1⟩], none) : BVOState)
        (bvoStep lanes L)
      _) = _
    obtain ⟨q,hq⟩ := bvoForIn_components lanes L
      [(.din,.inport 1),(.debus,busConvertOfExpand lanes)] [⟨.din,1,.debus,1⟩] none
    rw [hq]
    simp [busConvertOfDrawing,busConvertOfCreate,List.append_assoc]
    rfl
  case true =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.din,.inport 1),(.misci,.inport 2),(.debus,busConvertOfExpand lanes)], [⟨.din,1,.debus,1⟩], none) : BVOState)
        (bvoStep lanes L)
      _) = _
    obtain ⟨q,hq⟩ := bvoForIn_components lanes L
      [(.din,.inport 1),(.misci,.inport 2),(.debus,busConvertOfExpand lanes)] [⟨.din,1,.debus,1⟩] none
    rw [hq]
    simp [busConvertOfDrawing,busConvertOfCreate,List.append_assoc]
    rfl

/-- Exact source generation and cleanup, independent of input signedness. -/
theorem busConvertOf_generate (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) :
    busConvert (busConvertOfParams lanes L m) = .ok (busConvertOfDrawing lanes L m) := by
  rw [busConvertOf_eq_clean lanes L m hn,busConvertOfDrawing_clean lanes L m hn]

end Casper.Blocks
