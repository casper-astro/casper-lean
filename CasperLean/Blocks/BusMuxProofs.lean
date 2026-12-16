/- Actual multi-input bus_mux: independently selected fields, pipeline timing and misc. -/
import CasperLean.Blocks.BusArith
import CasperLean.Blocks.BusExpandEqualRunProofs
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.LibraryLemmas
import CasperLean.Core.RegisteredCombLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Core.BusAlgebra

namespace Casper.Blocks
open Casper.HW

/-- Explicit real-valued bus widths; complex width expansion is handled separately. -/
def busMuxParams (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) : BusMuxP :=
  ⟨n, widths.map (fun w => (w : ℤ)), false, misc, L⟩

def busMuxInputLanes (widths : List ℕ) : List BusExpandLane :=
  widths.map fun w => ⟨w,0,false⟩

private def bmSplit (widths : List ℕ) : Prim :=
  debusPrim (widths.map (fun w => (w : ℤ))) (List.replicate widths.length 0)
    (List.replicate widths.length 0) bracketNum mat2str

private def bmSelSplit (n k : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", toString k),
     ("outputWidth", toString (clog2 n)), ("outputBinaryPt", "0"), ("outputArithmeticType", "0")]
    1 k (Netlist.sem 64 (busExpand ⟨true,k,[clog2 n],[0],[0]⟩))

private def bmName : BM → String
  | .sel => "sel" | .d n => s!"d{n}" | .misci => "misci" | .selExpand => "sel_expand"
  | .expand n => s!"expand{n}" | .mux n => s!"mux{n}" | .dmisc => "dmisc"
  | .bussify => "d_bussify" | .out => "out" | .misco => "misco"

def busMuxDrawing (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) : Netlist BM where
  blocks := [(.sel,.inport 1)] ++
    (List.range n).map (fun k => (.d k,.inport (k+2))) ++
    (if misc then [(.misci,.inport (n+2))] else []) ++
    [(.selExpand,bmSelSplit n widths.length)] ++
    (List.range n).map (fun k => (.expand k,bmSplit widths)) ++
    (List.range widths.length).map (fun q => (.mux q,.mux n L)) ++
    (if misc then [(.dmisc,.delay L true)] else []) ++
    [(.bussify,bussifyPrim widths.length),(.out,.outport 1)] ++
    (if misc then [(.misco,.outport 2)] else [])
  wires := [⟨.sel,1,.selExpand,1⟩] ++
    (List.range n).map (fun k => ⟨.d k,1,.expand k,1⟩) ++
    (List.range widths.length).flatMap (fun q =>
      [⟨.selExpand,q+1,.mux q,1⟩] ++
      (List.range n).map (fun k => ⟨.expand k,q+1,.mux q,k+2⟩)) ++
    (if misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range widths.length).map (fun q => ⟨.mux q,1,.bussify,q+1⟩) ++
    [⟨.bussify,1,.out,1⟩] ++ (if misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name := bmName

private theorem bm_fold_append {α β γ : Type} (xs : List α) (init : List β × List γ)
    (f : α → List β) (g : α → List γ) :
    xs.foldl (fun s x => (s.1 ++ f x, s.2 ++ g x)) init =
      (init.1 ++ xs.flatMap f, init.2 ++ xs.flatMap g) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih,List.append_assoc]

/-- Exact outer generator, including its normal cleanup pass. -/
theorem busMux_multi_generate (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (hn : 2 ≤ n) :
    busMux (busMuxParams n widths L misc) = .ok (busMuxDrawing n widths L misc).clean := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  cases misc <;>
    simp [busMux,busMuxParams,busMuxDrawing,bmSplit,bmSelSplit,hn0,hn1,
      List.forIn_pure_yield_eq_foldl,List.foldl_append_eq_append,bm_fold_append,
      ← List.flatMap_def,← List.map_eq_flatMap,List.append_assoc] <;> rfl

private theorem bm_mem_blocks (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (v : BM × Prim) :
    v ∈ (busMuxDrawing n widths L misc).blocks ↔
      v = (.sel,.inport 1) ∨
      (∃ k < n, v = (.d k,.inport (k+2))) ∨
      (misc = true ∧ v = (.misci,.inport (n+2))) ∨
      v = (.selExpand,bmSelSplit n widths.length) ∨
      (∃ k < n, v = (.expand k,bmSplit widths)) ∨
      (∃ q < widths.length, v = (.mux q,.mux n L)) ∨
      (misc = true ∧ v = (.dmisc,.delay L true)) ∨
      v = (.bussify,bussifyPrim widths.length) ∨ v = (.out,.outport 1) ∨
      (misc = true ∧ v = (.misco,.outport 2)) := by
  cases misc <;> simp [busMuxDrawing,List.mem_map,List.mem_range] <;> aesop

private theorem bm_mem_wires (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (v : Wire BM) :
    v ∈ (busMuxDrawing n widths L misc).wires ↔
      v = ⟨.sel,1,.selExpand,1⟩ ∨
      (∃ k < n, v = ⟨.d k,1,.expand k,1⟩) ∨
      (∃ q < widths.length, v = ⟨.selExpand,q+1,.mux q,1⟩ ∨
        ∃ k < n, v = ⟨.expand k,q+1,.mux q,k+2⟩) ∨
      (misc = true ∧ v = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ q < widths.length, v = ⟨.mux q,1,.bussify,q+1⟩) ∨
      v = ⟨.bussify,1,.out,1⟩ ∨
      (misc = true ∧ v = ⟨.dmisc,1,.misco,1⟩) := by
  cases misc <;> simp [busMuxDrawing,List.mem_map,List.mem_flatMap,List.mem_range] <;> aesop

private def bmPrimSpec (n : ℕ) (widths : List ℕ) (L : ℕ) : BM → Prim
  | .sel => .inport 1 | .d k => .inport (k+2) | .misci => .inport (n+2)
  | .selExpand => bmSelSplit n widths.length | .expand _ => bmSplit widths
  | .mux _ => .mux n L | .dmisc => .delay L true | .bussify => bussifyPrim widths.length
  | .out => .outport 1 | .misco => .outport 2

private theorem bm_prim_mem (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (v : BM × Prim)
    (hv : v ∈ (busMuxDrawing n widths L misc).blocks) : v.2 = bmPrimSpec n widths L v.1 := by
  rcases (bm_mem_blocks n widths L misc v).mp hv with rfl|⟨k,_,rfl⟩|⟨_,rfl⟩|rfl|
    ⟨k,_,rfl⟩|⟨q,_,rfl⟩|⟨_,rfl⟩|rfl|rfl|⟨_,rfl⟩ <;> rfl

private theorem bm_prim (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (vtx : BM)
    (hm : (vtx,bmPrimSpec n widths L vtx) ∈ (busMuxDrawing n widths L misc).blocks) :
    (busMuxDrawing n widths L misc).prim vtx = some (bmPrimSpec n widths L vtx) := by
  apply Netlist.prim_of_unique _ _ _ hm
  intro v hv he
  rw [bm_prim_mem n widths L misc v hv,he]

private def bmDriverSpec : BM → ℕ → Option (BM × ℕ)
  | .selExpand, _ => some (.sel,1)
  | .expand k, _ => some (.d k,1)
  | .mux q, j => if j = 1 then some (.selExpand,q+1) else some (.expand (j-2),q+1)
  | .bussify, j => some (.mux (j-1),1)
  | .dmisc, _ => some (.misci,1) | .out, _ => some (.bussify,1)
  | .misco, _ => some (.dmisc,1) | _, _ => none

private theorem bm_wire_spec (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (v : Wire BM)
    (hv : v ∈ (busMuxDrawing n widths L misc).wires) :
    bmDriverSpec v.dst v.dp = some (v.src,v.sp) := by
  rcases (bm_mem_wires n widths L misc v).mp hv with rfl|⟨k,_,rfl⟩|
    ⟨q,_,rfl|⟨k,_,rfl⟩⟩|⟨_,rfl⟩|⟨q,_,rfl⟩|rfl|⟨_,rfl⟩ <;>
    simp [bmDriverSpec]

private theorem bm_driver (n : ℕ) (widths : List ℕ) (L : ℕ) (misc : Bool) (v : Wire BM)
    (hv : v ∈ (busMuxDrawing n widths L misc).wires) :
    (busMuxDrawing n widths L misc).driver v.dst v.dp = some (v.src,v.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hv
  intro w hw hd hp
  have h := bm_wire_spec n widths L misc w hw
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bm_wire_spec n widths L misc v hv))

private theorem bm_p_sel (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxDrawing n ws L m).prim .sel = some (.inport 1) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec]

private theorem bm_p_d (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (k : ℕ) (hk : k < n) :
    (busMuxDrawing n ws L m).prim (.d k) = some (.inport (k+2)) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec,List.mem_map,hk]

private theorem bm_p_selExpand (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxDrawing n ws L m).prim .selExpand = some (bmSelSplit n ws.length) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec]

private theorem bm_p_expand (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (k : ℕ) (hk : k < n) :
    (busMuxDrawing n ws L m).prim (.expand k) = some (bmSplit ws) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec,List.mem_map,hk]

private theorem bm_p_mux (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (q : ℕ) (hq : q < ws.length) :
    (busMuxDrawing n ws L m).prim (.mux q) = some (.mux n L) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec,List.mem_map,hq]

private theorem bm_p_pack (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxDrawing n ws L m).prim .bussify = some (bussifyPrim ws.length) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec]

private theorem bm_p_out (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxDrawing n ws L m).prim .out = some (.outport 1) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec]

private theorem bm_p_misci (n : ℕ) (ws : List ℕ) (L : ℕ) :
    (busMuxDrawing n ws L true).prim .misci = some (.inport (n+2)) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec]

private theorem bm_p_dmisc (n : ℕ) (ws : List ℕ) (L : ℕ) :
    (busMuxDrawing n ws L true).prim .dmisc = some (.delay L true) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec]

private theorem bm_p_misco (n : ℕ) (ws : List ℕ) (L : ℕ) :
    (busMuxDrawing n ws L true).prim .misco = some (.outport 2) := by
  apply bm_prim; simp [busMuxDrawing,bmPrimSpec]

private theorem bm_w_selExpand (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxDrawing n ws L m).driver .selExpand 1 = some (.sel,1) := by
  apply bm_driver n ws L m ⟨.sel,1,.selExpand,1⟩
  simp [busMuxDrawing]

private theorem bm_w_expand (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (k : ℕ) (hk : k < n) :
    (busMuxDrawing n ws L m).driver (.expand k) 1 = some (.d k,1) := by
  apply bm_driver n ws L m ⟨.d k,1,.expand k,1⟩
  exact (bm_mem_wires n ws L m _).mpr (Or.inr (Or.inl ⟨k,hk,rfl⟩))

private theorem bm_w_mux_sel (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (q : ℕ) (hq : q < ws.length) :
    (busMuxDrawing n ws L m).driver (.mux q) 1 = some (.selExpand,q+1) := by
  apply bm_driver n ws L m ⟨.selExpand,q+1,.mux q,1⟩
  exact (bm_mem_wires n ws L m _).mpr (Or.inr (Or.inr (Or.inl ⟨q,hq,Or.inl rfl⟩)))

private theorem bm_w_mux_data (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (q k : ℕ) (hq : q < ws.length) (hk : k < n) :
    (busMuxDrawing n ws L m).driver (.mux q) (k+2) = some (.expand k,q+1) := by
  apply bm_driver n ws L m ⟨.expand k,q+1,.mux q,k+2⟩
  exact (bm_mem_wires n ws L m _).mpr
    (Or.inr (Or.inr (Or.inl ⟨q,hq,Or.inr ⟨k,hk,rfl⟩⟩)))

private theorem bm_w_pack (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (q : ℕ) (hq : q < ws.length) :
    (busMuxDrawing n ws L m).driver .bussify (q+1) = some (.mux q,1) := by
  apply bm_driver n ws L m ⟨.mux q,1,.bussify,q+1⟩
  exact (bm_mem_wires n ws L m _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q,hq,rfl⟩)))))

private theorem bm_w_out (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxDrawing n ws L m).driver .out 1 = some (.bussify,1) := by
  apply bm_driver n ws L m ⟨.bussify,1,.out,1⟩
  simp [busMuxDrawing]

private theorem bm_w_dmisc (n : ℕ) (ws : List ℕ) (L : ℕ) :
    (busMuxDrawing n ws L true).driver .dmisc 1 = some (.misci,1) := by
  apply bm_driver n ws L true ⟨.misci,1,.dmisc,1⟩
  simp [busMuxDrawing]

private theorem bm_w_misco (n : ℕ) (ws : List ℕ) (L : ℕ) :
    (busMuxDrawing n ws L true).driver .misco 1 = some (.dmisc,1) := by
  apply bm_driver n ws L true ⟨.dmisc,1,.misco,1⟩
  simp [busMuxDrawing]

theorem busMuxDrawing_clean (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxDrawing n ws L m).clean = busMuxDrawing n ws L m := by
  apply Netlist.clean_eq_self
  · intro vtx p hp j hj
    rcases (bm_mem_blocks n ws L m _).mp hp with he|⟨k,hk,he⟩|⟨hm,he⟩|he|
      ⟨k,hk,he⟩|⟨q,hq,he⟩|⟨hm,he⟩|he|he|⟨hm,he⟩ <;> cases he
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [bmSelSplit,Prim.arity] using hj
      subst j; simp [bm_w_selExpand]
    · have : j = 0 := by simpa [bmSplit,debusPrim,Prim.arity] using hj
      subst j; simp [bm_w_expand n ws L m k hk]
    · have hj' : j < n+1 := by simpa [Prim.arity] using hj
      cases j with
      | zero => simp [bm_w_mux_sel n ws L m q hq]
      | succ k =>
        have hk : k < n := by omega
        simpa using
          congrArg Option.isSome (bm_w_mux_data n ws L m q k hq hk)
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; subst m; simp [bm_w_dmisc]
    · have hj' : j < ws.length := by simpa [bussifyPrim,Prim.arity] using hj
      simp [bm_w_pack n ws L m j hj']
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [bm_w_out]
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; subst m; simp [bm_w_misco]
  · intro vtx p hp
    rcases (bm_mem_blocks n ws L m _).mp hp with he|⟨k,hk,he⟩|⟨hm,he⟩|he|
      ⟨k,hk,he⟩|⟨q,hq,he⟩|⟨hm,he⟩|he|he|⟨hm,he⟩ <;> cases he
    · exact ⟨⟨.sel,1,.selExpand,1⟩,by simp [busMuxDrawing],by simp⟩
    · refine ⟨⟨.d k,1,.expand k,1⟩,?_,by simp⟩
      exact (bm_mem_wires n ws L m _).mpr (Or.inr (Or.inl ⟨k,hk,rfl⟩))
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMuxDrawing,hm],by simp⟩
    · exact ⟨⟨.sel,1,.selExpand,1⟩,by simp [busMuxDrawing],by simp⟩
    · refine ⟨⟨.d k,1,.expand k,1⟩,?_,by simp⟩
      exact (bm_mem_wires n ws L m _).mpr (Or.inr (Or.inl ⟨k,hk,rfl⟩))
    · refine ⟨⟨.selExpand,q+1,.mux q,1⟩,?_,by simp⟩
      exact (bm_mem_wires n ws L m _).mpr (Or.inr (Or.inr (Or.inl ⟨q,hq,Or.inl rfl⟩)))
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMuxDrawing,hm],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMuxDrawing],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMuxDrawing],by simp⟩
    · exact ⟨⟨.dmisc,1,.misco,1⟩,by simp [busMuxDrawing,hm],by simp⟩

theorem busMux_multi_eq (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (hn : 2 ≤ n) :
    busMux (busMuxParams n ws L m) = .ok (busMuxDrawing n ws L m) := by
  rw [busMux_multi_generate n ws L m hn,busMuxDrawing_clean]

theorem clog2_pos_of_two_le (n : ℕ) (hn : 2 ≤ n) : 0 < clog2 n := by
  rw [clog2,Nat.log2_eq_log_two]
  exact Nat.log_pos (by decide) (by omega)

/-- The packed select bus supplies one unsigned source index per logical field. -/
def busMuxSelection (n : ℕ) (ws : List ℕ) (sel : TV) (q : ℕ) : ℕ :=
  field (List.replicate ws.length (clog2 n)) sel.bits q

/-- Selected field before registering. Selection may vary independently by field and cycle. -/
def busMuxLaneBits (n : ℕ) (ws : List ℕ) (sel : TV) (xs : ℕ → TV) (q : ℕ) : ℕ :=
  field ws (xs (busMuxSelection n ws sel q)).bits q

def busMuxLaneValue (n : ℕ) (ws : List ℕ) (L : ℕ) (sel : ℕ → TV)
    (xs : ℕ → ℕ → TV) (t q : ℕ) : TV :=
  ⟨{w := ws.getD q 0}, delayed L 0 (fun s => busMuxLaneBits n ws (sel s) (fun k => xs k s) q) t⟩

def busMuxOutput (n : ℕ) (ws : List ℕ) (L : ℕ) (sel : ℕ → TV)
    (xs : ℕ → ℕ → TV) (t : ℕ) : TV :=
  let vs := (List.range ws.length).map (busMuxLaneValue n ws L sel xs t)
  ⟨{w := ws.sum}, Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩

private theorem bm_comb (n L : ℕ) (hn : 0 < n) (sel : TV) (ty : Ty) (x : ℕ → ℕ)
    (hb : sel.ty.bp = 0) (hs : sel.bits < n) :
    (Prim.mux n L).evalComb (sel :: (List.range n).map (fun k => (⟨ty,x k⟩ : TV))) =
      some ⟨ty,x sel.bits⟩ := by
  cases he : (List.range n).map (fun k => (⟨ty,x k⟩ : TV)) with
  | nil =>
    have := congrArg List.length he
    simp at this
    omega
  | cons d ds =>
    have hm : d ∈ (List.range n).map (fun k => (⟨ty,x k⟩ : TV)) := by rw [he]; simp
    obtain ⟨k,hk,hd⟩ := List.mem_map.mp hm
    have hdty : d.ty = ty := by rw [← hd]
    have hl : (d::ds).length = n := by rw [← he]; simp
    have hall : (d::ds).all (fun v => v.ty = d.ty) = true := by
      rw [← he,hdty]
      simp
    simp only [Prim.evalComb,hl,hb,hs,and_self,↓reduceIte,hall]
    rw [← he]
    simp [List.getElem?_eq_getElem (show sel.bits < (List.range n).length by simpa using hs)]

private theorem bm_lanes_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ a ∈ busMuxInputLanes ws, a.Valid := by
  intro a ha
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp ha
  exact ⟨hw w hw',by simp⟩

private theorem bm_eval_sel (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0 < ws.length) (inp : ℕ → ℕ → Option TV) (v : TV)
    (g t q : ℕ) (hq : q < ws.length) (hv : v.ty.w = ws.length * clog2 n)
    (hx : inp 1 t = some v) :
    (busMuxDrawing n ws L m).eval inp (g+2) t .selExpand (q+1) =
      some ⟨{w := clog2 n},busMuxSelection n ws v q⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (bm_p_selExpand n ws L m)
    (bm_w_selExpand n ws L m) (g+1) t (q+1) v
  · rw [Netlist.eval_inport _ inp (bm_p_sel n ws L m)]
    exact hx
  · intro ins hins
    simpa [bmSelSplit,busMuxSelection] using busExpandEqual_sem_value ws.length (clog2 n)
      0 false hN (clog2_pos_of_two_le n hn) (by omega) q 64 t t hq (by omega) ins v hv hins

private theorem bm_eval_data (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (inp : ℕ → ℕ → Option TV) (v : TV)
    (g t k q : ℕ) (hk : k < n) (hq : q < ws.length) (hv : v.ty.w = ws.sum)
    (hx : inp (k+2) t = some v) :
    (busMuxDrawing n ws L m).eval inp (g+2) t (.expand k) (q+1) =
      some ⟨{w := ws[q]},field ws v.bits q⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (bm_p_expand n ws L m k hk)
    (bm_w_expand n ws L m k hk) (g+1) t (q+1) v
  · rw [Netlist.eval_inport _ inp (bm_p_d n ws L m k hk)]
    exact hx
  · intro ins hins
    have h := busExpand_sem_value (busMuxInputLanes ws) (by simpa [busMuxInputLanes] using hN)
      (bm_lanes_valid ws hw) q 64 t t (by simpa [busMuxInputLanes] using hq) (by omega) ins v
      (by simpa [busExpandWidths,busMuxInputLanes,List.map_map,Function.comp_def] using hv) hins
    simpa [bmSplit,debusPrim,busMuxInputLanes,busExpandParams,busExpandWidths,
      BusExpandLane.ty,List.map_map,Function.comp_def,← List.map_eq_flatMap] using h

private theorem bm_eval_mux (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = ws.length * clog2 n)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hxw : ∀ k < n, ∀ t, (xs k t).ty.w = ws.sum)
    (hx : ∀ k < n, ∀ t, inp (k+2) t = some (xs k t))
    (hselect : ∀ t q, q < ws.length → busMuxSelection n ws (sel t) q < n)
    (g t q : ℕ) (hq : q < ws.length) :
    (busMuxDrawing n ws L m).eval inp (g+3) t (.mux q) 1 =
      some (busMuxLaneValue n ws L sel xs t q) := by
  let selVal (s : ℕ) : TV := ⟨{w := clog2 n}, busMuxSelection n ws (sel s) q⟩
  let dataVal (s k : ℕ) : TV := ⟨{w := ws[q]},field ws (xs k s).bits q⟩
  let vals (s : ℕ) : List TV := selVal s :: (List.range n).map (dataVal s)
  have hin (s : ℕ) : (busMuxDrawing n ws L m).inputsAll inp (g+2) (.mux q) (n+1) s =
      some (vals s) := by
    let value (j : ℕ) : TV := if j = 0 then selVal s else dataVal s (j-1)
    have hm : (List.range (n+1)).mapM (fun j => do
        let (src,p) ← (busMuxDrawing n ws L m).driver (.mux q) (j+1)
        (busMuxDrawing n ws L m).eval inp (g+2) s src p) =
          some ((List.range (n+1)).map value) := by
      apply bc_mapM_some
      intro j hj
      have hj' : j < n+1 := List.mem_range.mp hj
      cases j with
      | zero =>
        rw [bm_w_mux_sel n ws L m q hq]
        exact bm_eval_sel n ws L m hn hN inp (sel s) g s q hq (hsw s) (hs s)
      | succ k =>
        have hk : k < n := by omega
        change (do
          let (src,p) ← (busMuxDrawing n ws L m).driver (.mux q) (k+2)
          (busMuxDrawing n ws L m).eval inp (g+2) s src p) = some (dataVal s k)
        rw [bm_w_mux_data n ws L m q k hq hk]
        exact bm_eval_data n ws L m hN hw inp (xs k s) g s k q hk hq (hxw k hk s) (hx k hk s)
    simpa [Netlist.inputsAll,value,vals,List.range_succ_eq_map,List.map_map,
      Function.comp_def] using hm
  have hc (s : ℕ) : (Prim.mux n L).evalComb (vals s) =
      some ⟨{w := ws[q]},busMuxLaneBits n ws (sel s) (fun k => xs k s) q⟩ := by
    exact bm_comb n L (by omega) (selVal s) {w := ws[q]}
      (fun k => field ws (xs k s).bits q) rfl (hselect s q hq)
  have h := Netlist.eval_comb_delayed (busMuxDrawing n ws L m) inp
    (bm_p_mux n ws L m q hq) rfl rfl (by intro k he; cases he) (g+2) vals {w := ws[q]}
    (fun s => busMuxLaneBits n ws (sel s) (fun k => xs k s) q) hin hc t 1
  simpa [Prim.latency,busMuxLaneValue,List.getElem?_eq_getElem hq] using h

private theorem bm_lane_widths (n : ℕ) (ws : List ℕ) (L : ℕ) (sel : ℕ → TV)
    (xs : ℕ → ℕ → TV) (t : ℕ) :
    (List.range ws.length).map (fun q => (busMuxLaneValue n ws L sel xs t q).ty.w) = ws := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [busMuxLaneValue,List.getElem?_eq_getElem hi']

private theorem bm_eval_out (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = ws.length * clog2 n)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hxw : ∀ k < n, ∀ t, (xs k t).ty.w = ws.sum)
    (hx : ∀ k < n, ∀ t, inp (k+2) t = some (xs k t))
    (hselect : ∀ t q, q < ws.length → busMuxSelection n ws (sel t) q < n)
    (g t : ℕ) :
    (busMuxDrawing n ws L m).eval inp (g+5) t .out 1 =
      some (busMuxOutput n ws L sel xs t) := by
  rw [Netlist.eval_outport _ inp (bm_p_out n ws L m) (bm_w_out n ws L m)]
  apply Netlist.eval_lib_values _ inp (bm_p_pack n ws L m) (g+3) t 1
    (busMuxLaneValue n ws L sel xs t)
  · intro q hq
    rw [bm_w_pack n ws L m q hq]
    exact bm_eval_mux n ws L m hn hN hw inp sel xs hsw hs hxw hx hselect g t q hq
  · intro ins hins
    have h := busCreate_sem_value ws.length hN 64 t t ins (busMuxLaneValue n ws L sel xs t)
      (by omega) hins
    simpa [busMuxOutput,List.map_map,Function.comp_def,bm_lane_widths] using h

/-- Common multi-input generator and its data contract. Each packed selector
chooses the corresponding field from one input bus, with requested latency and
zero startup. The theorem uses actual nested splitter and packer runners. -/
theorem busMux_multi_correct (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = ws.length * clog2 n)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hxw : ∀ k < n, ∀ t, (xs k t).ty.w = ws.sum)
    (hx : ∀ k < n, ∀ t, inp (k+2) t = some (xs k t))
    (hselect : ∀ t q, q < ws.length → busMuxSelection n ws (sel t) q < n)
    (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busMux (busMuxParams n ws L m) = .ok nl ∧
      ∀ t, nl.eval inp f t .out 1 = some (busMuxOutput n ws L sel xs t) := by
  refine ⟨busMuxDrawing n ws L m,busMux_multi_eq n ws L m hn,?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5,by omega⟩
  exact fun t => bm_eval_out n ws L m hn hN hw inp sel xs hsw hs hxw hx hselect g t

theorem busMux_multi_eval (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = ws.length * clog2 n)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hxw : ∀ k < n, ∀ t, (xs k t).ty.w = ws.sum)
    (hx : ∀ k < n, ∀ t, inp (k+2) t = some (xs k t))
    (hselect : ∀ t q, q < ws.length → busMuxSelection n ws (sel t) q < n)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BM)
    (hg : busMux (busMuxParams n ws L m) = .ok nl) (t : ℕ) :
    nl.eval inp f t .out 1 = some (busMuxOutput n ws L sel xs t) := by
  rw [busMux_multi_eq n ws L m hn] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5,by omega⟩
  exact bm_eval_out n ws L m hn hN hw inp sel xs hsw hs hxw hx hselect g t

theorem busMuxLaneValue_fitted (n : ℕ) (ws : List ℕ) (L : ℕ) (sel : ℕ → TV)
    (xs : ℕ → ℕ → TV) (t q : ℕ) :
    (busMuxLaneValue n ws L sel xs t q).bits < 2^(ws.getD q 0) := by
  simp only [busMuxLaneValue,delayed]
  split
  · exact Nat.mod_lt _ (by positivity)
  · positivity

theorem busMuxOutput_field (n : ℕ) (ws : List ℕ) (L : ℕ) (sel : ℕ → TV)
    (xs : ℕ → ℕ → TV) (t q : ℕ) (hq : q < ws.length) :
    field ws (busMuxOutput n ws L sel xs t).bits q =
      delayed L 0 (fun s => busMuxLaneBits n ws (sel s) (fun k => xs k s) q) t := by
  let vs := (List.range ws.length).map (busMuxLaneValue n ws L sel xs t)
  have hfit : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    rintro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact busMuxLaneValue_fitted n ws L sel xs t i
  have hws : (vs.map fun v => (v.bits,v.ty.w)).map Prod.snd = ws := by
    simpa [vs,List.map_map,Function.comp_def] using bm_lane_widths n ws L sel xs t
  have h := Casper.field_concat (vs.map fun v => (v.bits,v.ty.w)) hfit q (by simpa [vs] using hq)
  rw [hws] at h
  simpa [busMuxOutput,vs,busMuxLaneValue,List.getElem?_eq_getElem hq] using h

theorem busMuxOutput_fitted (n : ℕ) (ws : List ℕ) (L : ℕ) (sel : ℕ → TV)
    (xs : ℕ → ℕ → TV) (t : ℕ) :
    (busMuxOutput n ws L sel xs t).bits < 2^ws.sum := by
  have h := Casper.concat_lt
    (((List.range ws.length).map (busMuxLaneValue n ws L sel xs t)).map fun v => (v.bits,v.ty.w)) (by
      rintro p hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact busMuxLaneValue_fitted n ws L sel xs t i)
  simpa [busMuxOutput,List.map_map,Function.comp_def,bm_lane_widths] using h

private theorem bm_concat_zero (vs : List TV) (hv : ∀ v ∈ vs, v.bits = 0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h := hv v (by simp)
    have hs := ih (fun a ha => hv a (by simp [ha]))
    simp [Casper.concat,h,hs]

theorem busMuxOutput_startup (n : ℕ) (ws : List ℕ) (L : ℕ) (sel : ℕ → TV)
    (xs : ℕ → ℕ → TV) (t : ℕ) (ht : t < L) :
    busMuxOutput n ws L sel xs t = ⟨{w := ws.sum},0⟩ := by
  unfold busMuxOutput
  dsimp only
  congr 1
  apply bm_concat_zero
  intro v hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  simp [busMuxLaneValue,delayed,show ¬ L ≤ t by omega]

theorem busMux_multi_eval_field (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = ws.length * clog2 n)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hxw : ∀ k < n, ∀ t, (xs k t).ty.w = ws.sum)
    (hx : ∀ k < n, ∀ t, inp (k+2) t = some (xs k t))
    (hselect : ∀ t q, q < ws.length → busMuxSelection n ws (sel t) q < n)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BM)
    (hg : busMux (busMuxParams n ws L m) = .ok nl) (t q : ℕ) (hq : q < ws.length) :
    (nl.eval inp f t .out 1).map (fun v => field ws v.bits q) =
      some (delayed L 0 (fun s => busMuxLaneBits n ws (sel s) (fun k => xs k s) q) t) := by
  rw [busMux_multi_eval n ws L m hn hN hw inp sel xs hsw hs hxw hx hselect f hf nl hg t]
  simp only [Option.map_some,busMuxOutput_field n ws L sel xs t q hq]

theorem busMux_multi_eval_startup (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = ws.length * clog2 n)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hxw : ∀ k < n, ∀ t, (xs k t).ty.w = ws.sum)
    (hx : ∀ k < n, ∀ t, inp (k+2) t = some (xs k t))
    (hselect : ∀ t q, q < ws.length → busMuxSelection n ws (sel t) q < n)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BM)
    (hg : busMux (busMuxParams n ws L m) = .ok nl) (t : ℕ) (ht : t < L) :
    nl.eval inp f t .out 1 = some ⟨{w := ws.sum},0⟩ := by
  rw [busMux_multi_eval n ws L m hn hN hw inp sel xs hsw hs hxw hx hselect f hf nl hg t,
    busMuxOutput_startup n ws L sel xs t ht]

/-- The misc input is a separate delay of the same latency, independent of selectors. -/
theorem busMux_multi_eval_misc (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2 ≤ n)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp (n+2) t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BM) (hg : busMux (busMuxParams n ws L true) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMux_multi_eq n ws L true hn] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [Netlist.eval_outport _ inp (bm_p_misco n ws L) (bm_w_misco n ws L)]
  apply Netlist.eval_delay_delayed _ inp (bm_p_dmisc n ws L) (bm_w_dmisc n ws L) (g+1) _ t 1
  intro s
  rw [Netlist.eval_inport _ inp (bm_p_misci n ws L)]
  exact hx s

end Casper.Blocks
