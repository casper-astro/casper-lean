/- Synchronous bus_delay: actual generated lane delays and nested pack/split runners. -/
import CasperLean.Blocks.Delay
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.LibraryLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Core.BusAlgebra

namespace Casper.Blocks
open Casper.HW

/-- Explicit real fields and a nonnegative synchronous latency. -/
def busDelaySyncParams (ws : List ℕ) (L : ℕ) (misc retiming : Bool) : BusDelayP :=
  ⟨ws.map (fun w => (w : ℤ)), false, false, L, misc, retiming⟩

private def bdLanes (ws : List ℕ) : List BusExpandLane := ws.map fun w => ⟨w,0,false⟩

private def bdSplit (ws : List ℕ) : Prim :=
  debusPrim (ws.map (fun w => (w : ℤ))) (List.replicate ws.length 0)
    (List.replicate ws.length 0) bracketNum

private def bdName : BusDelayV → String
  | .din => "din" | .en => "en" | .misci => "misci" | .dinExpand => "din_expand"
  | .enExpand => "en_expand" | .del k => s!"del{k}" | .dmisc => "dmisc"
  | .doutCompress => "dout_compress" | .dout => "dout" | .misco => "misco"

def busDelaySyncDrawing (ws : List ℕ) (L : ℕ) (m r : Bool) : Netlist BusDelayV where
  blocks := [(.din,.inport 1)] ++ (if m then [(.misci,.inport 2)] else []) ++
    [(.dinExpand,bdSplit ws)] ++
    (List.range ws.length).map (fun q => (.del (q+1),.delay L r)) ++
    (if m then [(.dmisc,.delay L true)] else []) ++
    [(.doutCompress,bussifyPrim ws.length),(.dout,.outport 1)] ++
    (if m then [(.misco,.outport 2)] else [])
  wires := [⟨.din,1,.dinExpand,1⟩] ++
    (List.range ws.length).map (fun q => ⟨.dinExpand,q+1,.del (q+1),1⟩) ++
    (if m then [⟨.misci,1,.dmisc,1⟩,⟨.dmisc,1,.misco,1⟩] else []) ++
    (List.range ws.length).map (fun q => ⟨.del (q+1),1,.doutCompress,q+1⟩) ++
    [⟨.doutCompress,1,.dout,1⟩]
  name := bdName

/-- The actual generator returns this drawing for every nonnegative latency. -/
theorem busDelaySync_generate (ws : List ℕ) (L : ℕ) (m r : Bool) :
    busDelay (busDelaySyncParams ws L m r) = .ok (busDelaySyncDrawing ws L m r) := by
  have hn : (L : ℤ) ≠ -1 := by omega
  have hz : ¬ (L : ℤ) < 0 := by omega
  cases m <;> simp [busDelay,busDelaySyncParams,busDelaySyncDrawing,bdSplit,hn,hz,
    ← List.map_eq_flatMap,List.map_map,Function.comp_def] <;> rfl

private theorem bd_mem_blocks (ws : List ℕ) (L : ℕ) (m r : Bool) (v : BusDelayV × Prim) :
    v ∈ (busDelaySyncDrawing ws L m r).blocks ↔
      v = (.din,.inport 1) ∨ (m = true ∧ v = (.misci,.inport 2)) ∨
      v = (.dinExpand,bdSplit ws) ∨
      (∃ q < ws.length, v = (.del (q+1),.delay L r)) ∨
      (m = true ∧ v = (.dmisc,.delay L true)) ∨
      v = (.doutCompress,bussifyPrim ws.length) ∨ v = (.dout,.outport 1) ∨
      (m = true ∧ v = (.misco,.outport 2)) := by
  cases m <;> simp [busDelaySyncDrawing,List.mem_map,List.mem_range] <;> aesop

private theorem bd_mem_wires (ws : List ℕ) (L : ℕ) (m r : Bool) (v : Wire BusDelayV) :
    v ∈ (busDelaySyncDrawing ws L m r).wires ↔
      v = ⟨.din,1,.dinExpand,1⟩ ∨
      (∃ q < ws.length, v = ⟨.dinExpand,q+1,.del (q+1),1⟩) ∨
      (m = true ∧ (v = ⟨.misci,1,.dmisc,1⟩ ∨ v = ⟨.dmisc,1,.misco,1⟩)) ∨
      (∃ q < ws.length, v = ⟨.del (q+1),1,.doutCompress,q+1⟩) ∨
      v = ⟨.doutCompress,1,.dout,1⟩ := by
  cases m <;> simp [busDelaySyncDrawing,List.mem_map,List.mem_range] <;> aesop

private def bdPrimSpec (ws : List ℕ) (L : ℕ) (r : Bool) : BusDelayV → Prim
  | .din => .inport 1 | .misci => .inport 2 | .dinExpand => bdSplit ws
  | .del _ => .delay L r | .dmisc => .delay L true
  | .doutCompress => bussifyPrim ws.length | .dout => .outport 1 | .misco => .outport 2
  | _ => .inport 0

private theorem bd_prim_spec (ws : List ℕ) (L : ℕ) (m r : Bool) (v : BusDelayV × Prim)
    (hv : v ∈ (busDelaySyncDrawing ws L m r).blocks) : v.2 = bdPrimSpec ws L r v.1 := by
  rcases (bd_mem_blocks ws L m r v).mp hv with rfl|⟨_,rfl⟩|rfl|⟨q,_,rfl⟩|
    ⟨_,rfl⟩|rfl|rfl|⟨_,rfl⟩ <;> rfl

private theorem bd_prim (ws : List ℕ) (L : ℕ) (m r : Bool) (b : BusDelayV)
    (hb : (b,bdPrimSpec ws L r b) ∈ (busDelaySyncDrawing ws L m r).blocks) :
    (busDelaySyncDrawing ws L m r).prim b = some (bdPrimSpec ws L r b) := by
  apply Netlist.prim_of_unique _ _ _ hb
  intro v hv he
  rw [bd_prim_spec ws L m r v hv,he]

private def bdDriverSpec : BusDelayV → ℕ → Option (BusDelayV × ℕ)
  | .dinExpand, _ => some (.din,1) | .del k, _ => some (.dinExpand,k)
  | .doutCompress, k => some (.del k,1) | .dout, _ => some (.doutCompress,1)
  | .dmisc, _ => some (.misci,1) | .misco, _ => some (.dmisc,1) | _, _ => none

private theorem bd_wire_spec (ws : List ℕ) (L : ℕ) (m r : Bool) (v : Wire BusDelayV)
    (hv : v ∈ (busDelaySyncDrawing ws L m r).wires) :
    bdDriverSpec v.dst v.dp = some (v.src,v.sp) := by
  rcases (bd_mem_wires ws L m r v).mp hv with rfl|⟨q,_,rfl⟩|⟨_,rfl|rfl⟩|⟨q,_,rfl⟩|rfl <;> rfl

private theorem bd_driver (ws : List ℕ) (L : ℕ) (m r : Bool) (v : Wire BusDelayV)
    (hv : v ∈ (busDelaySyncDrawing ws L m r).wires) :
    (busDelaySyncDrawing ws L m r).driver v.dst v.dp = some (v.src,v.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hv
  intro v' hv' hd hp
  have h := bd_wire_spec ws L m r v' hv'
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bd_wire_spec ws L m r v hv))

private theorem bd_p_din (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelaySyncDrawing ws L m r).prim .din = some (.inport 1) := by
  apply bd_prim; simp [busDelaySyncDrawing,bdPrimSpec]

private theorem bd_p_split (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelaySyncDrawing ws L m r).prim .dinExpand = some (bdSplit ws) := by
  apply bd_prim; simp [busDelaySyncDrawing,bdPrimSpec]

private theorem bd_p_delay (ws : List ℕ) (L : ℕ) (m r : Bool) (q : ℕ) (hq : q < ws.length) :
    (busDelaySyncDrawing ws L m r).prim (.del (q+1)) = some (.delay L r) := by
  apply bd_prim
  simp [busDelaySyncDrawing,bdPrimSpec,List.mem_map,hq]

private theorem bd_p_pack (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelaySyncDrawing ws L m r).prim .doutCompress = some (bussifyPrim ws.length) := by
  apply bd_prim; simp [busDelaySyncDrawing,bdPrimSpec]

private theorem bd_p_out (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelaySyncDrawing ws L m r).prim .dout = some (.outport 1) := by
  apply bd_prim; simp [busDelaySyncDrawing,bdPrimSpec]

private theorem bd_w_split (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelaySyncDrawing ws L m r).driver .dinExpand 1 = some (.din,1) := by
  apply bd_driver ws L m r ⟨.din,1,.dinExpand,1⟩; simp [busDelaySyncDrawing]

private theorem bd_w_delay (ws : List ℕ) (L : ℕ) (m r : Bool) (q : ℕ) (hq : q < ws.length) :
    (busDelaySyncDrawing ws L m r).driver (.del (q+1)) 1 = some (.dinExpand,q+1) := by
  apply bd_driver ws L m r ⟨.dinExpand,q+1,.del (q+1),1⟩
  simp [busDelaySyncDrawing,List.mem_map,hq]

private theorem bd_w_pack (ws : List ℕ) (L : ℕ) (m r : Bool) (q : ℕ) (hq : q < ws.length) :
    (busDelaySyncDrawing ws L m r).driver .doutCompress (q+1) = some (.del (q+1),1) := by
  apply bd_driver ws L m r ⟨.del (q+1),1,.doutCompress,q+1⟩
  simp [busDelaySyncDrawing,List.mem_map,hq]

private theorem bd_w_out (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelaySyncDrawing ws L m r).driver .dout 1 = some (.doutCompress,1) := by
  apply bd_driver ws L m r ⟨.doutCompress,1,.dout,1⟩; simp [busDelaySyncDrawing]

private theorem bd_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ a ∈ bdLanes ws, a.Valid := by
  intro a ha
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp ha
  exact ⟨hw w hw',by simp⟩

private theorem bd_eval_split (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (v : TV) (hv : v.ty.w = ws.sum)
    (g t q : ℕ) (hq : q < ws.length) (hx : inp 1 t = some v) :
    (busDelaySyncDrawing ws L m r).eval inp (g+2) t .dinExpand (q+1) =
      some ⟨{w := ws[q]},field ws v.bits q⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (bd_p_split ws L m r)
    (bd_w_split ws L m r) (g+1) t (q+1) v
  · rw [Netlist.eval_inport _ inp (bd_p_din ws L m r)]; exact hx
  · intro ins hins
    have h := busExpand_sem_value (bdLanes ws) (by simpa [bdLanes] using hn)
      (bd_valid ws hw) q 64 t t (by simpa [bdLanes] using hq) (by omega) ins v
      (by simpa [busExpandWidths,bdLanes,List.map_map,Function.comp_def] using hv) hins
    simpa [bdSplit,debusPrim,bdLanes,busExpandParams,busExpandWidths,
      BusExpandLane.ty,List.map_map,Function.comp_def,← List.map_eq_flatMap] using h

private def bdLaneValue (ws : List ℕ) (L : ℕ) (x : ℕ → ℕ) (t q : ℕ) : TV :=
  ⟨{w := ws.getD q 0},delayed L 0 (fun s => field ws (x s) q) t⟩

private theorem bd_eval_delay (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → TV) (hxw : ∀ t, (x t).ty.w = ws.sum)
    (hx : ∀ t, inp 1 t = some (x t)) (g t q : ℕ) (hq : q < ws.length) :
    (busDelaySyncDrawing ws L m r).eval inp (g+3) t (.del (q+1)) 1 =
      some (bdLaneValue ws L (fun s => (x s).bits) t q) := by
  have h := Netlist.eval_delay_delayed _ inp (bd_p_delay ws L m r q hq)
    (bd_w_delay ws L m r q hq) (g+2)
    (fun s => bd_eval_split ws L m r hn hw inp (x s) (hxw s) g s q hq (hx s)) t 1
  simpa [bdLaneValue,List.getElem?_eq_getElem hq] using h

private theorem bd_widths (ws : List ℕ) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    (List.range ws.length).map (fun q => (bdLaneValue ws L x t q).ty.w) = ws := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'; simp [bdLaneValue,List.getElem?_eq_getElem hi']

private theorem bd_fields (ws : List ℕ) (x : ℕ) :
    (List.range ws.length).map (fun q => (field ws x q,ws.getD q 0)) = busFields ws x := by
  apply List.ext_getElem
  · simp [busFields]
  · intro i hi hi'
    simp only [List.length_map,List.length_range] at hi
    simp [busFields,List.getElem?_eq_getElem hi]

private theorem bd_concat (ws : List ℕ) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    concat ((List.range ws.length).map (fun q =>
      ((bdLaneValue ws L x t q).bits,(bdLaneValue ws L x t q).ty.w))) =
      delayed L 0 (fun s => x s % 2 ^ ws.sum) t := by
  by_cases ht : L ≤ t
  · simp only [bdLaneValue,delayed,ht,↓reduceIte]
    rw [bd_fields,concat_busFields]
  · have he : (List.range ws.length).map (fun q => (0,ws.getD q 0)) = busFields ws 0 := by
      simpa [field] using bd_fields ws 0
    simp only [bdLaneValue,delayed,ht,↓reduceIte]
    rw [he,concat_busFields]
    simp

private theorem bd_eval_out (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → TV) (hxw : ∀ t, (x t).ty.w = ws.sum)
    (hx : ∀ t, inp 1 t = some (x t)) (g t : ℕ) :
    (busDelaySyncDrawing ws L m r).eval inp (g+5) t .dout 1 =
      some ⟨{w := ws.sum},delayed L 0 (fun s => (x s).bits % 2 ^ ws.sum) t⟩ := by
  rw [Netlist.eval_outport _ inp (bd_p_out ws L m r) (bd_w_out ws L m r)]
  apply Netlist.eval_lib_values _ inp (bd_p_pack ws L m r) (g+3) t 1
    (bdLaneValue ws L (fun s => (x s).bits) t)
  · intro q hq
    rw [bd_w_pack ws L m r q hq]
    exact bd_eval_delay ws L m r hn hw inp x hxw hx g t q hq
  · intro ins hins
    have h := busCreate_sem_value ws.length hn 64 t t ins
      (bdLaneValue ws L (fun s => (x s).bits) t) (by omega) hins
    simpa [List.map_map,Function.comp_def,bd_widths,bd_concat] using h

/-- The generated synchronous block delays the low declared-width bits by `L`
cycles, with zero startup. Input metadata may vary over time except for width. -/
theorem busDelaySync_eval (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → TV) (hxw : ∀ t, (x t).ty.w = ws.sum)
    (hx : ∀ t, inp 1 t = some (x t)) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelaySyncParams ws L m r) = .ok nl) (t : ℕ) :
    nl.eval inp f t .dout 1 =
      some ⟨{w := ws.sum},delayed L 0 (fun s => (x s).bits % 2 ^ ws.sum) t⟩ := by
  rw [busDelaySync_generate] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5,by omega⟩
  exact bd_eval_out ws L m r hn hw inp x hxw hx g t

theorem busDelaySync_correct (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → TV) (hxw : ∀ t, (x t).ty.w = ws.sum)
    (hx : ∀ t, inp 1 t = some (x t)) (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busDelay (busDelaySyncParams ws L m r) = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 =
        some ⟨{w := ws.sum},delayed L 0 (fun s => (x s).bits % 2 ^ ws.sum) t⟩ := by
  refine ⟨busDelaySyncDrawing ws L m r,busDelaySync_generate ws L m r,?_⟩
  exact fun t => busDelaySync_eval ws L m r hn hw inp x hxw hx f hf _
    (busDelaySync_generate ws L m r) t

private theorem bd_field_mask (ws : List ℕ) (x q : ℕ) (hq : q < ws.length) :
    field ws (x % 2 ^ ws.sum) q = field ws x q := by
  have h := field_concat (busFields ws x) (busFields_fits ws x) q
    (by simpa [busFields] using hq)
  rw [busFields_widths,concat_busFields] at h
  simpa [busFields] using h

/-- Every field keeps its position and receives the same synchronous delay. -/
theorem busDelaySync_eval_field (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → TV) (hxw : ∀ t, (x t).ty.w = ws.sum)
    (hx : ∀ t, inp 1 t = some (x t)) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelaySyncParams ws L m r) = .ok nl)
    (t q : ℕ) (hq : q < ws.length) :
    (nl.eval inp f t .dout 1).map (fun v => field ws v.bits q) =
      some (delayed L 0 (fun s => field ws (x s).bits q) t) := by
  rw [busDelaySync_eval ws L m r hn hw inp x hxw hx f hf nl hg t]
  by_cases ht : L ≤ t
  · simp [delayed,ht,bd_field_mask ws _ q hq]
  · simp [delayed,ht,field]

/-- Legal-width words pass through unchanged after the requested latency. -/
theorem busDelaySync_eval_fitted (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → TV) (hxw : ∀ t, (x t).ty.w = ws.sum)
    (hx : ∀ t, inp 1 t = some (x t)) (hfit : ∀ t, (x t).bits < 2 ^ ws.sum)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelaySyncParams ws L m r) = .ok nl) (t : ℕ) :
    nl.eval inp f t .dout 1 = some ⟨{w := ws.sum},delayed L 0 (fun s => (x s).bits) t⟩ := by
  rw [busDelaySync_eval ws L m r hn hw inp x hxw hx f hf nl hg t]
  simp_rw [Nat.mod_eq_of_lt (hfit _)]

theorem busDelaySync_eval_startup (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → TV) (hxw : ∀ t, (x t).ty.w = ws.sum)
    (hx : ∀ t, inp 1 t = some (x t)) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelaySyncParams ws L m r) = .ok nl)
    (t : ℕ) (ht : t < L) :
    nl.eval inp f t .dout 1 = some ⟨{w := ws.sum},0⟩ := by
  rw [busDelaySync_eval ws L m r hn hw inp x hxw hx f hf nl hg t]
  simp [delayed,show ¬ L ≤ t by omega]

/-- Misc has the same cycle latency; its type and unmasked bits are preserved. -/
theorem busDelaySync_eval_misc (ws : List ℕ) (L : ℕ) (r : Bool)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 2 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelaySyncParams ws L true r) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busDelaySync_generate] at hg
  cases Except.ok.inj hg
  have hpi : (busDelaySyncDrawing ws L true r).prim .misci = some (.inport 2) := by
    apply bd_prim; simp [busDelaySyncDrawing,bdPrimSpec]
  have hpd : (busDelaySyncDrawing ws L true r).prim .dmisc = some (.delay L true) := by
    apply bd_prim; simp [busDelaySyncDrawing,bdPrimSpec]
  have hpo : (busDelaySyncDrawing ws L true r).prim .misco = some (.outport 2) := by
    apply bd_prim; simp [busDelaySyncDrawing,bdPrimSpec]
  have hwd : (busDelaySyncDrawing ws L true r).driver .dmisc 1 = some (.misci,1) := by
    apply bd_driver ws L true r ⟨.misci,1,.dmisc,1⟩; simp [busDelaySyncDrawing]
  have hwo : (busDelaySyncDrawing ws L true r).driver .misco 1 = some (.dmisc,1) := by
    apply bd_driver ws L true r ⟨.dmisc,1,.misco,1⟩; simp [busDelaySyncDrawing]
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [Netlist.eval_outport _ inp hpo hwo]
  apply Netlist.eval_delay_delayed _ inp hpd hwd (g+1) _ t 1
  intro s
  rw [Netlist.eval_inport _ inp hpi]
  exact hx s

end Casper.Blocks
