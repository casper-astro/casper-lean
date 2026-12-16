/- Enabled bus_delay: actual generated lane delays and nested pack/split runners. -/
import CasperLean.Blocks.DelayEnableProofs
import CasperLean.Blocks.BusExpandEqualBoolRunProofs
import CasperLean.Core.LibraryStreamLemmas
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.LibraryLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Core.BusAlgebra

namespace Casper.Blocks
open Casper.HW

/-- Explicit real fields with a positive enabled latency. -/
def busDelayEnabledParams (ws : List ℕ) (L : ℕ) (misc retiming : Bool) : BusDelayP :=
  ⟨ws.map (fun w => (w : ℤ)), false, true, L, misc, retiming⟩

private def bdeLanes (ws : List ℕ) : List BusExpandLane := ws.map fun w => ⟨w,0,false⟩

private def bdeSplit (ws : List ℕ) : Prim :=
  debusPrim (ws.map (fun w => (w : ℤ))) (List.replicate ws.length 0)
    (List.replicate ws.length 0) bracketNum

private def bdeEnSplit (ws : List ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", toString ws.length),
     ("outputWidth", "1"), ("outputBinaryPt", "0"), ("outputArithmeticType", "2")]
    1 ws.length (Netlist.sem 64 (busExpand ⟨true,ws.length,[1],[0],[2]⟩))

private def bdeEnabled (L : ℕ) (r : Bool) : Prim :=
  .lib "xbsIndex_r4/Delay" [("latency",toString L),("en","on"),
    ("reg_retiming",Prim.onOff r)] 2 1 (delayEnLSem L)

/-- Public unfold equations for the original private child constructors. -/
theorem busDelayEnabledSplit_eq (ws : List ℕ) :
    bdeSplit ws = debusPrim (ws.map (fun w => (w : ℤ)))
      (List.replicate ws.length 0) (List.replicate ws.length 0) bracketNum := rfl

theorem busDelayEnabledEnSplit_eq (ws : List ℕ) :
    bdeEnSplit ws = .lib "casper_library_flow_control/bus_expand"
      [("mode","divisions of equal size"),("outputNum",toString ws.length),
       ("outputWidth","1"),("outputBinaryPt","0"),("outputArithmeticType","2")]
      1 ws.length (Netlist.sem 64 (busExpand ⟨true,ws.length,[1],[0],[2]⟩)) := rfl

theorem busDelayEnabledDelay_eq (L : ℕ) (r : Bool) :
    bdeEnabled L r = .lib "xbsIndex_r4/Delay" [("latency",toString L),("en","on"),
      ("reg_retiming",Prim.onOff r)] 2 1 (delayEnLSem L) := rfl

private def bdeName : BusDelayV → String
  | .din => "din" | .en => "en" | .misci => "misci" | .dinExpand => "din_expand"
  | .enExpand => "en_expand" | .del k => s!"del{k}" | .dmisc => "dmisc"
  | .doutCompress => "dout_compress" | .dout => "dout" | .misco => "misco"

def busDelayEnabledDrawing (ws : List ℕ) (L : ℕ) (m r : Bool) : Netlist BusDelayV where
  blocks := [(.din,.inport 1),(.en,.inport 2)] ++ (if m then [(.misci,.inport 3)] else []) ++
    [(.dinExpand,bdeSplit ws),(.enExpand,bdeEnSplit ws)] ++
    (List.range ws.length).map (fun q => (.del (q+1),bdeEnabled L r)) ++
    (if m then [(.dmisc,.delay L true)] else []) ++
    [(.doutCompress,bussifyPrim ws.length),(.dout,.outport 1)] ++
    (if m then [(.misco,.outport 2)] else [])
  wires := [⟨.din,1,.dinExpand,1⟩,⟨.en,1,.enExpand,1⟩] ++
    (List.range ws.length).map (fun q => ⟨.dinExpand,q+1,.del (q+1),1⟩) ++
    (List.range ws.length).map (fun q => ⟨.enExpand,q+1,.del (q+1),2⟩) ++
    (if m then [⟨.misci,1,.dmisc,1⟩,⟨.dmisc,1,.misco,1⟩] else []) ++
    (List.range ws.length).map (fun q => ⟨.del (q+1),1,.doutCompress,q+1⟩) ++
    [⟨.doutCompress,1,.dout,1⟩]
  name := bdeName

/-- The actual generator returns this drawing for every positive latency. -/
theorem busDelayEnabled_generate (ws : List ℕ) (L : ℕ) (m r : Bool) (hL : 0 < L) :
    busDelay (busDelayEnabledParams ws L m r) = .ok (busDelayEnabledDrawing ws L m r) := by
  have hn : (L : ℤ) ≠ -1 := by omega
  have hz : ¬ (L : ℤ) < 0 := by omega
  have hL0 : L ≠ 0 := by omega
  cases m <;> simp [busDelay,busDelayEnabledParams,busDelayEnabledDrawing,bdeSplit,bdeEnSplit,bdeEnabled,hn,hz,hL0,
    ← List.map_eq_flatMap,List.map_map,Function.comp_def] <;> rfl

private theorem bde_mem_blocks (ws : List ℕ) (L : ℕ) (m r : Bool) (v : BusDelayV × Prim) :
    v ∈ (busDelayEnabledDrawing ws L m r).blocks ↔
      v = (.din,.inport 1) ∨ v = (.en,.inport 2) ∨ (m = true ∧ v = (.misci,.inport 3)) ∨
      v = (.dinExpand,bdeSplit ws) ∨ v = (.enExpand,bdeEnSplit ws) ∨
      (∃ q < ws.length, v = (.del (q+1),bdeEnabled L r)) ∨
      (m = true ∧ v = (.dmisc,.delay L true)) ∨
      v = (.doutCompress,bussifyPrim ws.length) ∨ v = (.dout,.outport 1) ∨
      (m = true ∧ v = (.misco,.outport 2)) := by
  cases m <;> simp [busDelayEnabledDrawing,List.mem_map,List.mem_range] <;> aesop

private theorem bde_mem_wires (ws : List ℕ) (L : ℕ) (m r : Bool) (v : Wire BusDelayV) :
    v ∈ (busDelayEnabledDrawing ws L m r).wires ↔
      v = ⟨.din,1,.dinExpand,1⟩ ∨ v = ⟨.en,1,.enExpand,1⟩ ∨
      (∃ q < ws.length, v = ⟨.dinExpand,q+1,.del (q+1),1⟩) ∨
      (∃ q < ws.length, v = ⟨.enExpand,q+1,.del (q+1),2⟩) ∨
      (m = true ∧ (v = ⟨.misci,1,.dmisc,1⟩ ∨ v = ⟨.dmisc,1,.misco,1⟩)) ∨
      (∃ q < ws.length, v = ⟨.del (q+1),1,.doutCompress,q+1⟩) ∨
      v = ⟨.doutCompress,1,.dout,1⟩ := by
  cases m <;> simp [busDelayEnabledDrawing,List.mem_map,List.mem_range] <;> aesop

private def bdePrimSpec (ws : List ℕ) (L : ℕ) (r : Bool) : BusDelayV → Prim
  | .din => .inport 1 | .en => .inport 2 | .misci => .inport 3 | .dinExpand => bdeSplit ws
  | .enExpand => bdeEnSplit ws | .del _ => bdeEnabled L r | .dmisc => .delay L true
  | .doutCompress => bussifyPrim ws.length | .dout => .outport 1 | .misco => .outport 2

private theorem bde_prim_spec (ws : List ℕ) (L : ℕ) (m r : Bool) (v : BusDelayV × Prim)
    (hv : v ∈ (busDelayEnabledDrawing ws L m r).blocks) : v.2 = bdePrimSpec ws L r v.1 := by
  rcases (bde_mem_blocks ws L m r v).mp hv with rfl|rfl|⟨_,rfl⟩|rfl|rfl|⟨q,_,rfl⟩|
    ⟨_,rfl⟩|rfl|rfl|⟨_,rfl⟩ <;> rfl

private theorem bde_prim (ws : List ℕ) (L : ℕ) (m r : Bool) (b : BusDelayV)
    (hb : (b,bdePrimSpec ws L r b) ∈ (busDelayEnabledDrawing ws L m r).blocks) :
    (busDelayEnabledDrawing ws L m r).prim b = some (bdePrimSpec ws L r b) := by
  apply Netlist.prim_of_unique _ _ _ hb
  intro v hv he
  rw [bde_prim_spec ws L m r v hv,he]

private def bdeDriverSpec : BusDelayV → ℕ → Option (BusDelayV × ℕ)
  | .dinExpand, _ => some (.din,1) | .enExpand, _ => some (.en,1)
  | .del k, j => if j = 1 then some (.dinExpand,k) else some (.enExpand,k)
  | .doutCompress, k => some (.del k,1) | .dout, _ => some (.doutCompress,1)
  | .dmisc, _ => some (.misci,1) | .misco, _ => some (.dmisc,1) | _, _ => none

private theorem bde_wire_spec (ws : List ℕ) (L : ℕ) (m r : Bool) (v : Wire BusDelayV)
    (hv : v ∈ (busDelayEnabledDrawing ws L m r).wires) :
    bdeDriverSpec v.dst v.dp = some (v.src,v.sp) := by
  rcases (bde_mem_wires ws L m r v).mp hv with rfl|rfl|⟨q,_,rfl⟩|⟨q,_,rfl⟩|
    ⟨_,rfl|rfl⟩|⟨q,_,rfl⟩|rfl <;> rfl

private theorem bde_driver (ws : List ℕ) (L : ℕ) (m r : Bool) (v : Wire BusDelayV)
    (hv : v ∈ (busDelayEnabledDrawing ws L m r).wires) :
    (busDelayEnabledDrawing ws L m r).driver v.dst v.dp = some (v.src,v.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hv
  intro v' hv' hd hp
  have h := bde_wire_spec ws L m r v' hv'
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bde_wire_spec ws L m r v hv))

private theorem bde_p_din (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).prim .din = some (.inport 1) := by
  apply bde_prim; simp [busDelayEnabledDrawing,bdePrimSpec]

private theorem bde_p_split (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).prim .dinExpand = some (bdeSplit ws) := by
  apply bde_prim; simp [busDelayEnabledDrawing,bdePrimSpec]

private theorem bde_p_delay (ws : List ℕ) (L : ℕ) (m r : Bool) (q : ℕ) (hq : q < ws.length) :
    (busDelayEnabledDrawing ws L m r).prim (.del (q+1)) = some (bdeEnabled L r) := by
  apply bde_prim
  simp [busDelayEnabledDrawing,bdePrimSpec,List.mem_map,hq]

private theorem bde_p_pack (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).prim .doutCompress = some (bussifyPrim ws.length) := by
  apply bde_prim; simp [busDelayEnabledDrawing,bdePrimSpec]

private theorem bde_p_out (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).prim .dout = some (.outport 1) := by
  apply bde_prim; simp [busDelayEnabledDrawing,bdePrimSpec]

private theorem bde_w_split (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).driver .dinExpand 1 = some (.din,1) := by
  apply bde_driver ws L m r ⟨.din,1,.dinExpand,1⟩; simp [busDelayEnabledDrawing]

private theorem bde_w_delay (ws : List ℕ) (L : ℕ) (m r : Bool) (q : ℕ) (hq : q < ws.length) :
    (busDelayEnabledDrawing ws L m r).driver (.del (q+1)) 1 = some (.dinExpand,q+1) := by
  apply bde_driver ws L m r ⟨.dinExpand,q+1,.del (q+1),1⟩
  simp [busDelayEnabledDrawing,List.mem_map,hq]

private theorem bde_p_en (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).prim .en = some (.inport 2) := by
  apply bde_prim; simp [busDelayEnabledDrawing,bdePrimSpec]
private theorem bde_p_enSplit (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).prim .enExpand = some (bdeEnSplit ws) := by
  apply bde_prim; simp [busDelayEnabledDrawing,bdePrimSpec]
private theorem bde_w_enSplit (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).driver .enExpand 1 = some (.en,1) := by
  apply bde_driver ws L m r ⟨.en,1,.enExpand,1⟩; simp [busDelayEnabledDrawing]
private theorem bde_w_enable (ws : List ℕ) (L : ℕ) (m r : Bool) (q : ℕ) (hq : q < ws.length) :
    (busDelayEnabledDrawing ws L m r).driver (.del (q+1)) 2 = some (.enExpand,q+1) := by
  apply bde_driver ws L m r ⟨.enExpand,q+1,.del (q+1),2⟩
  simp [busDelayEnabledDrawing,List.mem_map,hq]

private theorem bde_w_pack (ws : List ℕ) (L : ℕ) (m r : Bool) (q : ℕ) (hq : q < ws.length) :
    (busDelayEnabledDrawing ws L m r).driver .doutCompress (q+1) = some (.del (q+1),1) := by
  apply bde_driver ws L m r ⟨.del (q+1),1,.doutCompress,q+1⟩
  simp [busDelayEnabledDrawing,List.mem_map,hq]

private theorem bde_w_out (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).driver .dout 1 = some (.doutCompress,1) := by
  apply bde_driver ws L m r ⟨.doutCompress,1,.dout,1⟩; simp [busDelayEnabledDrawing]



private theorem bde_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ a ∈ bdeLanes ws, a.Valid := by
  intro a ha
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp ha
  exact ⟨hw w hw',by simp⟩

private theorem bde_eval_split (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (v : TV) (hv : v.ty.w = ws.sum)
    (g t q : ℕ) (hq : q < ws.length) (hx : inp 1 t = some v) :
    (busDelayEnabledDrawing ws L m r).eval inp (g+2) t .dinExpand (q+1) =
      some ⟨{w := ws[q]},field ws v.bits q⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (bde_p_split ws L m r)
    (bde_w_split ws L m r) (g+1) t (q+1) v
  · rw [Netlist.eval_inport _ inp (bde_p_din ws L m r)]; exact hx
  · intro ins hins
    have h := busExpand_sem_value (bdeLanes ws) (by simpa [bdeLanes] using hn)
      (bde_valid ws hw) q 64 t t (by simpa [bdeLanes] using hq) (by omega) ins v
      (by simpa [busExpandWidths,bdeLanes,List.map_map,Function.comp_def] using hv) hins
    simpa [bdeSplit,debusPrim,bdeLanes,busExpandParams,busExpandWidths,
      BusExpandLane.ty,List.map_map,Function.comp_def,← List.map_eq_flatMap] using h

/-- The actual enable splitter uses the MSB-first bit corresponding to lane `q`. -/
def busDelayEnabledEnable (ws : List ℕ) (e : ℕ → TV) (q t : ℕ) : Bool :=
  (e t).bits / 2^(ws.length-1-q) % 2 != 0

private theorem bde_eval_enSplit (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (inp : ℕ → ℕ → Option TV) (v : TV) (hv : v.ty.w = ws.length)
    (g t q : ℕ) (hq : q < ws.length) (he : inp 2 t = some v) :
    (busDelayEnabledDrawing ws L m r).eval inp (g+2) t .enExpand (q+1) =
      some ⟨{w := 1,bool := true}, v.bits / 2^(ws.length-1-q) % 2⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (bde_p_enSplit ws L m r)
    (bde_w_enSplit ws L m r) (g+1) t (q+1) v
  · rw [Netlist.eval_inport _ inp (bde_p_en ws L m r)]; exact he
  · intro ins hins
    have h := busExpandEqualBool_sem_value ws.length hn q 64 t t hq (by omega) ins v hv hins
    simpa [bdeEnSplit] using h

/-- One lane after its own enable-gated pipeline. -/
def busDelayEnabledLaneValue (ws : List ℕ) (L : ℕ) (x e : ℕ → TV) (t q : ℕ) : TV :=
  ⟨{w := ws.getD q 0},
    enabledPipeline L (fun s => field ws (x s).bits q) (busDelayEnabledEnable ws e q) t⟩

/-- The generated bus-create packs all enabled lane streams in order. -/
def busDelayEnabledOutput (ws : List ℕ) (L : ℕ) (x e : ℕ → TV) (t : ℕ) : TV :=
  let vs := (List.range ws.length).map (fun q => busDelayEnabledLaneValue ws L x e t q)
  ⟨{w := (vs.map (·.ty.w)).sum},Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩

private theorem bde_eval_delay (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (g t q : ℕ) (hq : q < ws.length) :
    (busDelayEnabledDrawing ws L m r).eval inp (g+3) t (.del (q+1)) 1 =
      some (busDelayEnabledLaneValue ws L x e t q) := by
  apply Netlist.eval_lib_binary_prefix _ inp (bde_p_delay ws L m r q hq)
    (bde_w_delay ws L m r q hq) (bde_w_enable ws L m r q hq) (g+2) t 1
    (fun s => ⟨{w := ws[q]},field ws (x s).bits q⟩)
    (fun s => ⟨{w := 1,bool := true}, (e s).bits / 2^(ws.length-1-q) % 2⟩)
  · intro s hs
    exact bde_eval_split ws L m r hn hw inp (x s) (hxw s) g s q hq (hx s)
  · intro s hs
    exact bde_eval_enSplit ws L m r hn inp (e s) (hew s) g s q hq (he s)
  · intro ins ha hb
    have ha' : ∀ s ≤ t, delayEnInput ins 0 s = some ⟨{w := ws[q]},field ws (x s).bits q⟩ := by
      intro s hs
      rw [delayEnInput_eq_sample]
      exact ha s hs
    have hb' : ∀ s ≤ t, delayEnEnabled ins s = busDelayEnabledEnable ws e q s := by
      intro s hs
      simp [delayEnEnabled,delayEnInput_eq_sample,hb s hs,busDelayEnabledEnable]
    have h := delayEnLSem_value L ins t {w := ws[q]}
      (fun s => field ws (x s).bits q) (busDelayEnabledEnable ws e q) ha' hb' t (by omega)
    simpa [bdeEnabled,busDelayEnabledLaneValue,List.getElem?_eq_getElem hq] using h

private theorem bde_widths (ws : List ℕ) (L : ℕ) (x e : ℕ → TV) (t : ℕ) :
    (List.range ws.length).map (fun q => (busDelayEnabledLaneValue ws L x e t q).ty.w) = ws := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'; simp [busDelayEnabledLaneValue,List.getElem?_eq_getElem hi']

/-- Each enabled lane value fits the width set by its actual input splitter. -/
theorem busDelayEnabledLaneValue_fitted (ws : List ℕ) (L : ℕ) (x e : ℕ → TV) (t q : ℕ) :
    (busDelayEnabledLaneValue ws L x e t q).bits < 2^(busDelayEnabledLaneValue ws L x e t q).ty.w := by
  apply enabledPipeline_lt _ _ _ _ (by positivity)
  intro s
  exact field_lt ws (x s).bits q

/-- The packed enabled output retains the total declared bus width. -/
theorem busDelayEnabledOutput_width (ws : List ℕ) (L : ℕ) (x e : ℕ → TV) (t : ℕ) :
    (busDelayEnabledOutput ws L x e t).ty.w = ws.sum := by
  simp [busDelayEnabledOutput,List.map_map,Function.comp_def,bde_widths]

private theorem bde_eval_out (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t)) (g t : ℕ) :
    (busDelayEnabledDrawing ws L m r).eval inp (g+5) t .dout 1 =
      some (busDelayEnabledOutput ws L x e t) := by
  rw [Netlist.eval_outport _ inp (bde_p_out ws L m r) (bde_w_out ws L m r)]
  apply Netlist.eval_lib_values _ inp (bde_p_pack ws L m r) (g+3) t 1
    (busDelayEnabledLaneValue ws L x e t)
  · intro q hq
    rw [bde_w_pack ws L m r q hq]
    exact bde_eval_delay ws L m r hn hw inp x e hxw hew hx he g t q hq
  · intro ins hins
    have h := busCreate_sem_value ws.length hn 64 t t ins
      (busDelayEnabledLaneValue ws L x e t) (by omega) hins
    simpa [busDelayEnabledOutput,List.map_map,Function.comp_def] using h

/-- The actual enabled generator succeeds and packs each independently enabled
lane. Data and enable words may have unrestricted raw bits; each is sliced by
its real generated bus-expand runner. -/
theorem busDelayEnabled_correct (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busDelay (busDelayEnabledParams ws L m r) = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 = some (busDelayEnabledOutput ws L x e t) := by
  refine ⟨busDelayEnabledDrawing ws L m r,busDelayEnabled_generate ws L m r hL,?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5,by omega⟩
  exact fun t => bde_eval_out ws L m r hn hw inp x e hxw hew hx he g t

/-- Data contract for every netlist returned by the enabled generator. -/
theorem busDelayEnabled_eval (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledParams ws L m r) = .ok nl) (t : ℕ) :
    nl.eval inp f t .dout 1 = some (busDelayEnabledOutput ws L x e t) := by
  rw [busDelayEnabled_generate ws L m r hL] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5,by omega⟩
  exact bde_eval_out ws L m r hn hw inp x e hxw hew hx he g t


/-- A physical output field is its own enabled pipeline, in original bus order. -/
theorem busDelayEnabledOutput_field (ws : List ℕ) (L : ℕ) (x e : ℕ → TV)
    (t q : ℕ) (hq : q < ws.length) :
    field ws (busDelayEnabledOutput ws L x e t).bits q =
      enabledPipeline L (fun s => field ws (x s).bits q) (busDelayEnabledEnable ws e q) t := by
  let vs := (List.range ws.length).map (fun j => busDelayEnabledLaneValue ws L x e t j)
  have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact busDelayEnabledLaneValue_fitted ws L x e t j
  have hw : ws = (vs.map (fun v => (v.bits,v.ty.w))).map Prod.snd := by
    simpa [vs,List.map_map,Function.comp_def] using (bde_widths ws L x e t).symm
  change field ws (Casper.concat (vs.map fun v => (v.bits,v.ty.w))) q = _
  conv_lhs => rw [hw]
  rw [Casper.field_concat _ hf q (by simp [vs,hq])]
  simp [vs,busDelayEnabledLaneValue,List.getElem?_eq_getElem hq]

/-- Each generated output field follows its own enable-gated pipeline. -/
theorem busDelayEnabled_eval_field (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledParams ws L m r) = .ok nl) (t q : ℕ) (hq : q < ws.length) :
    (nl.eval inp f t .dout 1).map (fun v => field ws v.bits q) =
      some (enabledPipeline L (fun s => field ws (x s).bits q) (busDelayEnabledEnable ws e q) t) := by
  rw [busDelayEnabled_eval ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg t]
  simp only [Option.map_some,busDelayEnabledOutput_field ws L x e t q hq]

/-- A disabled physical lane holds its exact output field for the next cycle. -/
theorem busDelayEnabled_eval_hold (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledParams ws L m r) = .ok nl)
    (t q : ℕ) (hq : q < ws.length) (heq : busDelayEnabledEnable ws e q t = false) :
    (nl.eval inp f (t+1) .dout 1).map (fun v => field ws v.bits q) =
      (nl.eval inp f t .dout 1).map (fun v => field ws v.bits q) := by
  rw [busDelayEnabled_eval_field ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg (t+1) q hq,
    busDelayEnabled_eval_field ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg t q hq,
    enabledPipeline_hold L _ _ hL t heq]

private theorem bde_concat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits = 0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits = 0 := h v (by simp)
    have ht : ∀ x ∈ vs, x.bits = 0 := by intro x hx; exact h x (by simp [hx])
    simp [Casper.concat,hv,ih ht]

/-- The packed output starts at zero independently of all enable bits. -/
theorem busDelayEnabledOutput_initial (ws : List ℕ) (L : ℕ) (x e : ℕ → TV) (hL : 0 < L) :
    busDelayEnabledOutput ws L x e 0 = ⟨{w := ws.sum},0⟩ := by
  have hz : (busDelayEnabledOutput ws L x e 0).bits = 0 := by
    change Casper.concat (((List.range ws.length).map (fun q => busDelayEnabledLaneValue ws L x e 0 q)).map
      fun v => (v.bits,v.ty.w)) = 0
    apply bde_concat_zero
    intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    simp [busDelayEnabledLaneValue,enabledPipeline_initial _ _ _ hL]
  have hw := busDelayEnabledOutput_width ws L x e 0
  cases h : busDelayEnabledOutput ws L x e 0 with
  | mk ty bits =>
    cases ht' : ty with
    | mk w a bp b =>
      simp [h,ht'] at hw hz
      simp [busDelayEnabledOutput] at h
      simp_all

/-- Every enabled generated output bit starts at zero. -/
theorem busDelayEnabled_eval_initial (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (x e : ℕ → TV)
    (hxw : ∀ t, (x t).ty.w = ws.sum) (hew : ∀ t, (e t).ty.w = ws.length)
    (hx : ∀ t, inp 1 t = some (x t)) (he : ∀ t, inp 2 t = some (e t))
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayEnabledParams ws L m r) = .ok nl) :
    nl.eval inp f 0 .dout 1 = some ⟨{w := ws.sum},0⟩ := by
  rw [busDelayEnabled_eval ws L m r hn hw hL inp x e hxw hew hx he f hf nl hg 0,
    busDelayEnabledOutput_initial ws L x e hL]

/-- Miscellaneous data is delayed by L clock cycles without enable gating. -/
theorem busDelayEnabled_eval_misc (ws : List ℕ) (L : ℕ) (r : Bool) (hL : 0 < L)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 3 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelayEnabledParams ws L true r) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busDelayEnabled_generate ws L true r hL] at hg
  cases Except.ok.inj hg
  have hpi : (busDelayEnabledDrawing ws L true r).prim .misci = some (.inport 3) := by
    apply bde_prim; simp [busDelayEnabledDrawing,bdePrimSpec]
  have hpd : (busDelayEnabledDrawing ws L true r).prim .dmisc = some (.delay L true) := by
    apply bde_prim; simp [busDelayEnabledDrawing,bdePrimSpec]
  have hpo : (busDelayEnabledDrawing ws L true r).prim .misco = some (.outport 2) := by
    apply bde_prim; simp [busDelayEnabledDrawing,bdePrimSpec]
  have hwd : (busDelayEnabledDrawing ws L true r).driver .dmisc 1 = some (.misci,1) := by
    apply bde_driver ws L true r ⟨.misci,1,.dmisc,1⟩; simp [busDelayEnabledDrawing]
  have hwo : (busDelayEnabledDrawing ws L true r).driver .misco 1 = some (.dmisc,1) := by
    apply bde_driver ws L true r ⟨.dmisc,1,.misco,1⟩; simp [busDelayEnabledDrawing]
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [Netlist.eval_outport _ inp hpo hwo]
  apply Netlist.eval_delay_delayed _ inp hpd hwd (g+1) _ t 1
  intro s
  rw [Netlist.eval_inport _ inp hpi]
  exact hx s

end Casper.Blocks
