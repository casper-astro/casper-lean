import CasperLean.Blocks.BusMuxProofs
import CasperLean.Blocks.BusMuxComplexProofs

namespace Casper.Blocks
open Casper.HW

private def bmsSplit (ws : List ℕ) : Prim :=
  debusPrim (ws.map (fun w => (w : ℤ))) (List.replicate ws.length 0)
    (List.replicate ws.length 0) bracketNum mat2str

private def bmsSelSplit (k : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", "1"),
     ("outputWidth", toString (clog2 k)), ("outputBinaryPt", "0"), ("outputArithmeticType", "0")]
    1 1 (Netlist.sem 64 (busExpand ⟨true,1,[clog2 k],[0],[0]⟩))

private def bmsName : BM → String
  | .sel => "sel" | .d n => s!"d{n}" | .misci => "misci" | .selExpand => "sel_expand"
  | .expand n => s!"expand{n}" | .mux n => s!"mux{n}" | .dmisc => "dmisc"
  | .bussify => "d_bussify" | .out => "out" | .misco => "misco"

/-- Actual single-data-input drawing, with one selector, one splitter, and one mux. -/
def busMuxSingleDrawing (ws : List ℕ) (L : ℕ) (m : Bool) : Netlist BM where
  blocks := [(.sel,.inport 1),(.d 0,.inport 2)] ++
    (if m then [(.misci,.inport 3)] else []) ++
    [(.selExpand,bmsSelSplit ws.length),(.expand 0,bmsSplit ws),
     (.mux 0,.mux ws.length L)] ++
    (if m then [(.dmisc,.delay L true)] else []) ++
    [(.bussify,bussifyPrim 1),(.out,.outport 1)] ++
    (if m then [(.misco,.outport 2)] else [])
  wires := [⟨.sel,1,.selExpand,1⟩,⟨.d 0,1,.expand 0,1⟩,
    ⟨.selExpand,1,.mux 0,1⟩] ++
    (List.range ws.length).map (fun i => ⟨.expand 0,i+1,.mux 0,i+2⟩) ++
    (if m then [⟨.misci,1,.dmisc,1⟩] else []) ++
    [⟨.mux 0,1,.bussify,1⟩,⟨.bussify,1,.out,1⟩] ++
    (if m then [⟨.dmisc,1,.misco,1⟩] else [])
  name := bmsName

/-- Generator equality before cleanup. -/
theorem busMux_single_generate (ws : List ℕ) (L : ℕ) (m : Bool) :
    busMux (busMuxParams 1 ws L m) = .ok (busMuxSingleDrawing ws L m).clean := by
  cases m <;>
    simp [busMux,busMuxParams,busMuxSingleDrawing,bmsSplit,bmsSelSplit,
      List.forIn_pure_yield_eq_foldl,← List.map_eq_flatMap,List.append_assoc] <;> rfl


private theorem bms_mem_blocks (ws : List ℕ) (L : ℕ) (m : Bool) (v : BM × Prim) :
    v ∈ (busMuxSingleDrawing ws L m).blocks ↔
      v = (.sel,.inport 1) ∨ v = (.d 0,.inport 2) ∨
      (m = true ∧ v = (.misci,.inport 3)) ∨
      v = (.selExpand,bmsSelSplit ws.length) ∨
      v = (.expand 0,bmsSplit ws) ∨
      v = (.mux 0,.mux ws.length L) ∨
      (m = true ∧ v = (.dmisc,.delay L true)) ∨
      v = (.bussify,bussifyPrim 1) ∨ v = (.out,.outport 1) ∨
      (m = true ∧ v = (.misco,.outport 2)) := by
  cases m <;> simp [busMuxSingleDrawing]

private theorem bms_mem_wires (ws : List ℕ) (L : ℕ) (m : Bool) (v : Wire BM) :
    v ∈ (busMuxSingleDrawing ws L m).wires ↔
      v = ⟨.sel,1,.selExpand,1⟩ ∨
      v = ⟨.d 0,1,.expand 0,1⟩ ∨
      v = ⟨.selExpand,1,.mux 0,1⟩ ∨
      (∃ i < ws.length, v = ⟨.expand 0,i+1,.mux 0,i+2⟩) ∨
      (m = true ∧ v = ⟨.misci,1,.dmisc,1⟩) ∨
      v = ⟨.mux 0,1,.bussify,1⟩ ∨
      v = ⟨.bussify,1,.out,1⟩ ∨
      (m = true ∧ v = ⟨.dmisc,1,.misco,1⟩) := by
  cases m <;> simp [busMuxSingleDrawing,List.mem_map,List.mem_range] <;> aesop


private def bmsPrimSpec (ws : List ℕ) (L : ℕ) : BM → Prim
  | .sel => .inport 1 | .d 0 => .inport 2 | .misci => .inport 3
  | .selExpand => bmsSelSplit ws.length | .expand 0 => bmsSplit ws
  | .mux 0 => .mux ws.length L | .dmisc => .delay L true
  | .bussify => bussifyPrim 1 | .out => .outport 1 | .misco => .outport 2
  | _ => .inport 0

private theorem bms_prim_mem (ws : List ℕ) (L : ℕ) (m : Bool) (v : BM × Prim)
    (hv : v ∈ (busMuxSingleDrawing ws L m).blocks) :
    v.2 = bmsPrimSpec ws L v.1 := by
  rcases (bms_mem_blocks ws L m v).mp hv with
    rfl|rfl|⟨_,rfl⟩|rfl|rfl|rfl|⟨_,rfl⟩|rfl|rfl|⟨_,rfl⟩ <;> rfl

private theorem bms_prim (ws : List ℕ) (L : ℕ) (m : Bool) (vtx : BM)
    (hm : (vtx,bmsPrimSpec ws L vtx) ∈ (busMuxSingleDrawing ws L m).blocks) :
    (busMuxSingleDrawing ws L m).prim vtx = some (bmsPrimSpec ws L vtx) := by
  apply Netlist.prim_of_unique _ _ _ hm
  intro v hv he
  rw [bms_prim_mem ws L m v hv,he]

private def bmsDriverSpec : BM → ℕ → Option (BM × ℕ)
  | .selExpand, _ => some (.sel,1)
  | .expand 0, _ => some (.d 0,1)
  | .mux 0, j => if j = 1 then some (.selExpand,1) else some (.expand 0,j-1)
  | .dmisc, _ => some (.misci,1)
  | .bussify, _ => some (.mux 0,1)
  | .out, _ => some (.bussify,1)
  | .misco, _ => some (.dmisc,1)
  | _, _ => none

private theorem bms_wire_spec (ws : List ℕ) (L : ℕ) (m : Bool) (v : Wire BM)
    (hv : v ∈ (busMuxSingleDrawing ws L m).wires) :
    bmsDriverSpec v.dst v.dp = some (v.src,v.sp) := by
  rcases (bms_mem_wires ws L m v).mp hv with
    rfl|rfl|rfl|⟨i,_,rfl⟩|⟨_,rfl⟩|rfl|rfl|⟨_,rfl⟩ <;>
    simp [bmsDriverSpec]

private theorem bms_driver (ws : List ℕ) (L : ℕ) (m : Bool) (v : Wire BM)
    (hv : v ∈ (busMuxSingleDrawing ws L m).wires) :
    (busMuxSingleDrawing ws L m).driver v.dst v.dp = some (v.src,v.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hv
  intro w hw hd hp
  have h := bms_wire_spec ws L m w hw
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bms_wire_spec ws L m v hv))


private theorem bms_p_sel (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).prim .sel = some (.inport 1) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]
private theorem bms_p_d (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).prim (.d 0) = some (.inport 2) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]
private theorem bms_p_selExpand (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).prim .selExpand = some (bmsSelSplit ws.length) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]
private theorem bms_p_expand (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).prim (.expand 0) = some (bmsSplit ws) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]
private theorem bms_p_mux (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).prim (.mux 0) = some (.mux ws.length L) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]
private theorem bms_p_pack (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).prim .bussify = some (bussifyPrim 1) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]
private theorem bms_p_out (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).prim .out = some (.outport 1) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]
private theorem bms_p_misci (ws : List ℕ) (L : ℕ) :
    (busMuxSingleDrawing ws L true).prim .misci = some (.inport 3) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]
private theorem bms_p_dmisc (ws : List ℕ) (L : ℕ) :
    (busMuxSingleDrawing ws L true).prim .dmisc = some (.delay L true) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]
private theorem bms_p_misco (ws : List ℕ) (L : ℕ) :
    (busMuxSingleDrawing ws L true).prim .misco = some (.outport 2) := by
  apply bms_prim; simp [bms_mem_blocks,bmsPrimSpec]

private theorem bms_w_selExpand (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver .selExpand 1 = some (.sel,1) := by
  apply bms_driver ws L m ⟨.sel,1,.selExpand,1⟩
  simp [bms_mem_wires]
private theorem bms_w_expand (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver (.expand 0) 1 = some (.d 0,1) := by
  apply bms_driver ws L m ⟨.d 0,1,.expand 0,1⟩
  simp [bms_mem_wires]
private theorem bms_w_mux_sel (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver (.mux 0) 1 = some (.selExpand,1) := by
  apply bms_driver ws L m ⟨.selExpand,1,.mux 0,1⟩
  simp [bms_mem_wires]
private theorem bms_w_mux_data (ws : List ℕ) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < ws.length) :
    (busMuxSingleDrawing ws L m).driver (.mux 0) (i+2) = some (.expand 0,i+1) := by
  apply bms_driver ws L m ⟨.expand 0,i+1,.mux 0,i+2⟩
  exact (bms_mem_wires ws L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
private theorem bms_w_pack (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver .bussify 1 = some (.mux 0,1) := by
  apply bms_driver ws L m ⟨.mux 0,1,.bussify,1⟩
  simp [bms_mem_wires]
private theorem bms_w_out (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).driver .out 1 = some (.bussify,1) := by
  apply bms_driver ws L m ⟨.bussify,1,.out,1⟩
  simp [bms_mem_wires]
private theorem bms_w_dmisc (ws : List ℕ) (L : ℕ) :
    (busMuxSingleDrawing ws L true).driver .dmisc 1 = some (.misci,1) := by
  apply bms_driver ws L true ⟨.misci,1,.dmisc,1⟩
  simp [bms_mem_wires]
private theorem bms_w_misco (ws : List ℕ) (L : ℕ) :
    (busMuxSingleDrawing ws L true).driver .misco 1 = some (.dmisc,1) := by
  apply bms_driver ws L true ⟨.dmisc,1,.misco,1⟩
  simp [bms_mem_wires]

/-- The generated single-input drawing passes the actual cleanup unchanged. -/
theorem busMuxSingleDrawing_clean (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busMuxSingleDrawing ws L m).clean = busMuxSingleDrawing ws L m := by
  apply Netlist.clean_eq_self
  · intro vtx p hp j hj
    rcases (bms_mem_blocks ws L m _).mp hp with he|he|⟨hm,he⟩|he|he|he|
      ⟨hm,he⟩|he|he|⟨hm,he⟩ <;> cases he
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [bmsSelSplit,Prim.arity] using hj
      subst j; simp [bms_w_selExpand]
    · have : j = 0 := by simpa [bmsSplit,debusPrim,Prim.arity] using hj
      subst j; simp [bms_w_expand]
    · have hj' : j < ws.length+1 := by simpa [Prim.arity] using hj
      cases j with
      | zero => simp [bms_w_mux_sel]
      | succ k =>
        have hk : k < ws.length := by omega
        simpa using congrArg Option.isSome (bms_w_mux_data ws L m k hk)
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; subst m; simp [bms_w_dmisc]
    · have : j = 0 := by simpa [bussifyPrim,Prim.arity] using hj
      subst j; simp [bms_w_pack]
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [bms_w_out]
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; subst m; simp [bms_w_misco]
  · intro vtx p hp
    rcases (bms_mem_blocks ws L m _).mp hp with he|he|⟨hm,he⟩|he|he|he|
      ⟨hm,he⟩|he|he|⟨hm,he⟩ <;> cases he
    · exact ⟨⟨.sel,1,.selExpand,1⟩,by simp [busMuxSingleDrawing],by simp⟩
    · exact ⟨⟨.d 0,1,.expand 0,1⟩,by simp [busMuxSingleDrawing],by simp⟩
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMuxSingleDrawing,hm],by simp⟩
    · exact ⟨⟨.sel,1,.selExpand,1⟩,by simp [busMuxSingleDrawing],by simp⟩
    · exact ⟨⟨.d 0,1,.expand 0,1⟩,by simp [busMuxSingleDrawing],by simp⟩
    · exact ⟨⟨.selExpand,1,.mux 0,1⟩,by simp [busMuxSingleDrawing],by simp⟩
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMuxSingleDrawing,hm],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMuxSingleDrawing],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMuxSingleDrawing],by simp⟩
    · exact ⟨⟨.dmisc,1,.misco,1⟩,by simp [busMuxSingleDrawing,hm],by simp⟩

theorem busMux_single_eq (ws : List ℕ) (L : ℕ) (m : Bool) :
    busMux (busMuxParams 1 ws L m) = .ok (busMuxSingleDrawing ws L m) := by
  rw [busMux_single_generate,busMuxSingleDrawing_clean]

/-- Physical fields produced by the generated unsigned zero-binary-point splitter. -/
def busMuxSingleFields (ws : List ℕ) (x : TV) : List TV :=
  (List.range ws.length).map fun i =>
    ⟨{w := ws.getD i 0},field ws x.bits i⟩

def busMuxSingleSelection (ws : List ℕ) (sel : TV) : ℕ :=
  field [clog2 ws.length] sel.bits 0

/-- The actual scalar mux conversion, including full-precision promotion of
unequal input field types. -/
def busMuxSingleCombValue (ds : List TV) (h0 : 0 < ds.length)
    (i : ℕ) (hi : i < ds.length) : TV :=
  let d := ds[0]'h0
  let x := ds[i]'hi
  if ds.all (·.ty = d.ty) then x
  else
    let s := ds.any (·.ty.arith = .signed)
    let b := (ds.map (·.ty.bp)).foldl max d.ty.bp
    let ib (t : Ty) : ℤ := (t.w : ℤ) - t.bp + (if s ∧ t.arith = .unsigned then 1 else 0)
    let w := ((ds.map (ib ·.ty)).foldl max (ib d.ty) + b).toNat
    ⟨{w := w, arith := if s then .signed else .unsigned, bp := b},
      Casper.Fixed.toBits w (x.val * 2 ^ (b - x.ty.bp).toNat)⟩

private theorem bms_mux_comb (n L : ℕ) (hn : 0 < n) (sel : TV) (ds : List TV)
    (hlen : ds.length = n) (hbp : sel.ty.bp = 0) (hi : sel.bits < n) :
    (Prim.mux n L).evalComb (sel :: ds) =
      some (busMuxSingleCombValue ds (by omega) sel.bits (by omega)) := by
  cases ds with
  | nil => simp at hlen; omega
  | cons d tail =>
    have hidx : sel.bits < (d::tail).length := by omega
    simp [Prim.evalComb,hlen,hbp,hi,busMuxSingleCombValue]
    split_ifs <;> rfl


private theorem bms_lanes_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ a ∈ busMuxInputLanes ws, a.Valid := by
  intro a ha
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp ha
  exact ⟨hw w hw',by simp⟩

private theorem bms_eval_sel (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (inp : ℕ → ℕ → Option TV) (v : TV)
    (g t : ℕ) (hv : v.ty.w = clog2 ws.length) (hx : inp 1 t = some v) :
    (busMuxSingleDrawing ws L m).eval inp (g+2) t .selExpand 1 =
      some ⟨{w := clog2 ws.length},busMuxSingleSelection ws v⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (bms_p_selExpand ws L m)
    (bms_w_selExpand ws L m) (g+1) t 1 v
  · rw [Netlist.eval_inport _ inp (bms_p_sel ws L m)]
    exact hx
  · intro ins hins
    have h := busExpandEqual_sem_value 1 (clog2 ws.length) 0 false
      (by omega) (clog2_pos_of_two_le ws.length hN) (by omega)
      0 64 t t (by omega) (by omega) ins v (by simpa using hv) hins
    simpa [bmsSelSplit,busMuxSingleSelection] using h

private theorem bms_eval_data (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (v : TV) (g t q : ℕ)
    (hq : q < ws.length) (hv : v.ty.w = ws.sum) (hx : inp 2 t = some v) :
    (busMuxSingleDrawing ws L m).eval inp (g+2) t (.expand 0) (q+1) =
      some ⟨{w := ws[q]},field ws v.bits q⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (bms_p_expand ws L m)
    (bms_w_expand ws L m) (g+1) t (q+1) v
  · rw [Netlist.eval_inport _ inp (bms_p_d ws L m)]
    exact hx
  · intro ins hins
    have h := busExpand_sem_value (busMuxInputLanes ws)
      (by simpa [busMuxInputLanes] using (show 0 < ws.length by omega))
      (bms_lanes_valid ws hw) q 64 t t
      (by simpa [busMuxInputLanes] using hq) (by omega) ins v
      (by simpa [busExpandWidths,busMuxInputLanes,List.map_map,Function.comp_def] using hv) hins
    simpa [bmsSplit,debusPrim,busMuxInputLanes,busExpandParams,busExpandWidths,
      BusExpandLane.ty,List.map_map,Function.comp_def,← List.map_eq_flatMap] using h

/-- Scalar value selected by the actual mux combinational primitive. A proof
that the selector is in range accompanies the value. -/
def busMuxSingleSelectedValue (ws : List ℕ) (hN : 2 ≤ ws.length)
    (sel x : TV) (hsel : busMuxSingleSelection ws sel < ws.length) : TV :=
  busMuxSingleCombValue (busMuxSingleFields ws x)
    (by simp [busMuxSingleFields]; omega) (busMuxSingleSelection ws sel)
    (by simpa [busMuxSingleFields] using hsel)

/-- Output of the registered scalar mux before the generated bus_create erases
the arithmetic and binary-point tags. -/
def busMuxSingleMuxValue (ws : List ℕ) (hN : 2 ≤ ws.length) (L : ℕ)
    (sel data : ℕ → TV)
    (hselect : ∀ t, busMuxSingleSelection ws (sel t) < ws.length) (t : ℕ) : TV :=
  let now := busMuxSingleSelectedValue ws hN (sel t) (data t) (hselect t)
  if L = 0 then now
  else if L ≤ t then
    busMuxSingleSelectedValue ws hN (sel (t-L)) (data (t-L)) (hselect (t-L))
  else {now with bits := 0}

/-- Physical output after the one-input generated bus_create. -/
def busMuxSingleOutput (ws : List ℕ) (hN : 2 ≤ ws.length) (L : ℕ)
    (sel data : ℕ → TV)
    (hselect : ∀ t, busMuxSingleSelection ws (sel t) < ws.length) (t : ℕ) : TV :=
  let v := busMuxSingleMuxValue ws hN L sel data hselect t
  ⟨{w := v.ty.w},v.bits⟩

private theorem bms_eval_mux (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel data : ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = clog2 ws.length)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hdw : ∀ t, (data t).ty.w = ws.sum)
    (hd : ∀ t, inp 2 t = some (data t))
    (hselect : ∀ t, busMuxSingleSelection ws (sel t) < ws.length)
    (g t : ℕ) :
    (busMuxSingleDrawing ws L m).eval inp (g+3) t (.mux 0) 1 =
      some (busMuxSingleMuxValue ws hN L sel data hselect t) := by
  let selVal (s : ℕ) : TV := ⟨{w := clog2 ws.length},busMuxSingleSelection ws (sel s)⟩
  let vals (s : ℕ) : List TV := selVal s :: busMuxSingleFields ws (data s)
  have hin (s : ℕ) :
      (busMuxSingleDrawing ws L m).inputsAll inp (g+2) (.mux 0) (ws.length+1) s =
        some (vals s) := by
    let value (j : ℕ) : TV := if j = 0 then selVal s else
      ⟨{w := ws.getD (j-1) 0},field ws (data s).bits (j-1)⟩
    have hm : (List.range (ws.length+1)).mapM (fun j => do
        let (src,p) ← (busMuxSingleDrawing ws L m).driver (.mux 0) (j+1)
        (busMuxSingleDrawing ws L m).eval inp (g+2) s src p) =
          some ((List.range (ws.length+1)).map value) := by
      apply bc_mapM_some
      intro j hj
      have hj' : j < ws.length+1 := List.mem_range.mp hj
      cases j with
      | zero =>
        rw [bms_w_mux_sel ws L m]
        exact bms_eval_sel ws L m hN inp (sel s) g s (hsw s) (hs s)
      | succ k =>
        have hk : k < ws.length := by omega
        change (do
          let (src,p) ← (busMuxSingleDrawing ws L m).driver (.mux 0) (k+2)
          (busMuxSingleDrawing ws L m).eval inp (g+2) s src p) = some
            ⟨{w := ws.getD k 0},field ws (data s).bits k⟩
        rw [bms_w_mux_data ws L m k hk]
        simpa [List.getElem?_eq_getElem hk] using
          bms_eval_data ws L m hN hw inp (data s) g s k hk (hdw s) (hd s)
    simpa [Netlist.inputsAll,value,vals,busMuxSingleFields,
      List.range_succ_eq_map,List.map_map,Function.comp_def] using hm
  have hcomb (s : ℕ) : (Prim.mux ws.length L).evalComb (vals s) =
      some (busMuxSingleSelectedValue ws hN (sel s) (data s) (hselect s)) := by
    simpa [vals,selVal,busMuxSingleSelectedValue,busMuxSingleFields] using
      bms_mux_comb ws.length L (by omega) (selVal s)
        (busMuxSingleFields ws (data s)) (by simp [busMuxSingleFields]) rfl (hselect s)
  rw [(busMuxSingleDrawing ws L m).eval_comb inp (bms_p_mux ws L m)
    rfl rfl (by intro k he; cases he)]
  simp only [Prim.arity,Prim.latency]
  by_cases hz : L = 0
  · subst L
    simp [hin,hcomb,busMuxSingleMuxValue]
  · by_cases ht : L ≤ t
    · simp [hz,ht,hin,hcomb,busMuxSingleMuxValue]
    · simp [hz,ht,hin,hcomb,busMuxSingleMuxValue]


private theorem bms_eval_out (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel data : ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = clog2 ws.length)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hdw : ∀ t, (data t).ty.w = ws.sum)
    (hd : ∀ t, inp 2 t = some (data t))
    (hselect : ∀ t, busMuxSingleSelection ws (sel t) < ws.length)
    (g t : ℕ) :
    (busMuxSingleDrawing ws L m).eval inp (g+5) t .out 1 =
      some (busMuxSingleOutput ws hN L sel data hselect t) := by
  rw [Netlist.eval_outport _ inp (bms_p_out ws L m) (bms_w_out ws L m)]
  apply Netlist.eval_lib_unary_value _ inp (bms_p_pack ws L m)
    (bms_w_pack ws L m) (g+3) t 1
    (busMuxSingleMuxValue ws hN L sel data hselect t)
  · exact bms_eval_mux ws L m hN hw inp sel data hsw hs hdw hd hselect g t
  · intro ins hins
    have h := busCreate_sem_value 1 (by omega) 64 t t ins
      (fun _ => busMuxSingleMuxValue ws hN L sel data hselect t) (by omega)
      (by
        intro q hq
        have hq0 : q = 0 := by omega
        subst q
        exact hins)
    simpa [bussifyPrim,busMuxSingleOutput,Casper.concat] using h

/-- The generated one-input bus mux selects one field of its single data bus.
Unequal field types follow the actual full-precision scalar-mux promotion. -/
theorem busMux_single_eval (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel data : ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = clog2 ws.length)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hdw : ∀ t, (data t).ty.w = ws.sum)
    (hd : ∀ t, inp 2 t = some (data t))
    (hselect : ∀ t, busMuxSingleSelection ws (sel t) < ws.length)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BM)
    (hgen : busMux (busMuxParams 1 ws L m) = .ok nl) (t : ℕ) :
    nl.eval inp f t .out 1 =
      some (busMuxSingleOutput ws hN L sel data hselect t) := by
  rw [busMux_single_eq] at hgen
  cases Except.ok.inj hgen
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5,by omega⟩
  exact bms_eval_out ws L m hN hw inp sel data hsw hs hdw hd hselect g t

/-- Miscellaneous data follows a separate actual delay; it keeps its source type. -/
theorem busMux_single_eval_misc (ws : List ℕ) (L : ℕ)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 3 t = some ⟨ty,x t⟩)
    (f : ℕ) (hf : 3 ≤ f) (nl : Netlist BM)
    (hgen : busMux (busMuxParams 1 ws L true) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMux_single_eq] at hgen
  cases Except.ok.inj hgen
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [Netlist.eval_outport _ inp (bms_p_misco ws L) (bms_w_misco ws L)]
  apply Netlist.eval_delay_delayed _ inp (bms_p_dmisc ws L) (bms_w_dmisc ws L) (g+1) _ t 1
  intro s
  rw [Netlist.eval_inport _ inp (bms_p_misci ws L)]
  exact hx s


private theorem bms_fold_max_seed (xs : List ℤ) (z : ℤ) :
    z ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

private theorem bms_fold_max_of_mem (xs : List ℤ) (z x : ℤ) (hx : x ∈ xs) :
    x ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact le_trans (le_max_right _ _) (bms_fold_max_seed ys _)
    · exact ih _ hx

private theorem bms_fold_zero (n : ℕ) :
    (List.replicate n (0 : ℤ)).foldl max 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, List.foldl_cons] using ih

/-- For unequal or equal field widths, the actual scalar mux preserves the selected raw field. -/
theorem busMuxSingleSelected_bits (ws : List ℕ) (hN : 2 ≤ ws.length)
    (sel x : TV) (hsel : busMuxSingleSelection ws sel < ws.length) :
    (busMuxSingleSelectedValue ws hN sel x hsel).bits =
      field ws x.bits (busMuxSingleSelection ws sel) := by
  have hmem : (ws.getD (busMuxSingleSelection ws sel) 0 : ℤ) ∈
      (List.range ws.length).map (fun j => (ws.getD j 0 : ℤ)) := by
    exact List.mem_map.mpr ⟨busMuxSingleSelection ws sel,List.mem_range.mpr hsel,rfl⟩
  let W : ℤ := ((List.range ws.length).map (fun j => (ws.getD j 0 : ℤ))).foldl max (ws.getD 0 0 : ℤ)
  have hleInt : (ws.getD (busMuxSingleSelection ws sel) 0 : ℤ) ≤ W :=
    bms_fold_max_of_mem _ _ _ hmem
  have hnonneg : 0 ≤ W := by
    have : 0 ≤ (ws.getD (busMuxSingleSelection ws sel) 0 : ℤ) := by omega
    omega
  have hle : ws.getD (busMuxSingleSelection ws sel) 0 ≤ W.toNat := by omega
  have hbits := field_lt ws x.bits (busMuxSingleSelection ws sel)
  have hlt : field ws x.bits (busMuxSingleSelection ws sel) < 2 ^ W.toNat := by
    exact lt_of_lt_of_le hbits (pow_le_pow_right₀ (by omega) hle)
  simp [busMuxSingleSelectedValue,busMuxSingleCombValue,busMuxSingleFields,
    TV.val,Fixed.ofBits,List.map_map,Function.comp_def,bms_fold_zero,
    List.getElem_map]
  split_ifs
  · rfl
  · have hmod : ((field ws x.bits (busMuxSingleSelection ws sel) : ℤ) %
        (2 : ℤ)^W.toNat) = field ws x.bits (busMuxSingleSelection ws sel) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
    simpa [W,Fixed.toBits] using congrArg Int.toNat hmod


/-- The scalar mux gives its selected unsigned field zero binary point and enough width. -/
theorem busMuxSingleSelected_type (ws : List ℕ) (hN : 2 ≤ ws.length)
    (sel x : TV) (hsel : busMuxSingleSelection ws sel < ws.length) :
    (busMuxSingleSelectedValue ws hN sel x hsel).ty.arith = .unsigned ∧
    (busMuxSingleSelectedValue ws hN sel x hsel).ty.bp = 0 ∧
    ws.getD (busMuxSingleSelection ws sel) 0 ≤
      (busMuxSingleSelectedValue ws hN sel x hsel).ty.w := by
  have hmem : (ws.getD (busMuxSingleSelection ws sel) 0 : ℤ) ∈
      (List.range ws.length).map (fun j => (ws.getD j 0 : ℤ)) := by
    exact List.mem_map.mpr ⟨busMuxSingleSelection ws sel,List.mem_range.mpr hsel,rfl⟩
  have hleInt := bms_fold_max_of_mem _ (ws.getD 0 0 : ℤ) _ hmem
  have hle : ws.getD (busMuxSingleSelection ws sel) 0 ≤
      (((List.range ws.length).map (fun j => (ws.getD j 0 : ℤ))).foldl max (ws.getD 0 0 : ℤ)).toNat := by
    omega
  simp [busMuxSingleSelectedValue,busMuxSingleCombValue,busMuxSingleFields,
    List.map_map,Function.comp_def,bms_fold_zero]
  split_ifs
  · simp
  · exact ⟨rfl,rfl,hle⟩

/-- At startup the registered mux emits zero bits; later it emits the delayed selected field. -/
theorem busMuxSingleOutput_bits (ws : List ℕ) (hN : 2 ≤ ws.length) (L : ℕ)
    (sel data : ℕ → TV)
    (hselect : ∀ t, busMuxSingleSelection ws (sel t) < ws.length) (t : ℕ) :
    (busMuxSingleOutput ws hN L sel data hselect t).bits =
      if L = 0 then field ws (data t).bits (busMuxSingleSelection ws (sel t))
      else if L ≤ t then
        field ws (data (t-L)).bits (busMuxSingleSelection ws (sel (t-L)))
      else 0 := by
  by_cases hz : L = 0
  · simp [busMuxSingleOutput,busMuxSingleMuxValue,hz,busMuxSingleSelected_bits]
  · by_cases ht : L ≤ t
    · simp [busMuxSingleOutput,busMuxSingleMuxValue,hz,ht,busMuxSingleSelected_bits]
    · simp [busMuxSingleOutput,busMuxSingleMuxValue,hz,ht]

/-- Before a positive mux latency elapses, zero bits carry the current selection's width. -/
theorem busMuxSingleOutput_startup (ws : List ℕ) (hN : 2 ≤ ws.length) (L : ℕ)
    (sel data : ℕ → TV)
    (hselect : ∀ t, busMuxSingleSelection ws (sel t) < ws.length)
    (t : ℕ) (ht : t < L) :
    busMuxSingleOutput ws hN L sel data hselect t =
      ⟨{w := (busMuxSingleSelectedValue ws hN (sel t) (data t) (hselect t)).ty.w},0⟩ := by
  have hz : L ≠ 0 := by omega
  have hnot : ¬ L ≤ t := by omega
  simp [busMuxSingleOutput,busMuxSingleMuxValue,hz,hnot]

/-- Complex single-input mode is the same generated graph with doubled field widths. -/
theorem busMux_single_complex_generate (ws : List ℕ) (L : ℕ) (m : Bool) :
    busMux (busMuxComplexParams 1 ws L m) =
      .ok (busMuxSingleDrawing (busMuxComplexWidths ws) L m) := by
  rw [busMux_complex_eq_real,busMux_single_eq]

private theorem bms_complex_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ w ∈ busMuxComplexWidths ws, 0 < w := by
  intro w h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have := hw v hv
  omega

/-- Select one packed complex field, preserving both components together. -/
theorem busMux_single_complex_eval (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (sel data : ℕ → TV)
    (hsw : ∀ t, (sel t).ty.w = clog2 ws.length)
    (hs : ∀ t, inp 1 t = some (sel t))
    (hdw : ∀ t, (data t).ty.w = (busMuxComplexWidths ws).sum)
    (hd : ∀ t, inp 2 t = some (data t))
    (hselect : ∀ t, busMuxSingleSelection ws (sel t) < ws.length)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BM)
    (hgen : busMux (busMuxComplexParams 1 ws L m) = .ok nl) (t : ℕ) :
    nl.eval inp f t .out 1 =
      some (busMuxSingleOutput (busMuxComplexWidths ws) (by simpa [busMuxComplexWidths] using hN)
        L sel data (by simpa [busMuxSingleSelection,busMuxComplexWidths] using hselect) t) := by
  rw [busMux_complex_eq_real] at hgen
  apply busMux_single_eval (busMuxComplexWidths ws) L m
    (by simpa [busMuxComplexWidths] using hN) (bms_complex_valid ws hw)
    inp sel data ?_ hs hdw hd ?_ f hf nl hgen t
  · simpa [busMuxComplexWidths] using hsw
  · simpa [busMuxSingleSelection,busMuxComplexWidths] using hselect

/-- Miscellaneous complex-mode data follows the same independent delay. -/
theorem busMux_single_complex_eval_misc (ws : List ℕ) (L : ℕ)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 3 t = some ⟨ty,x t⟩)
    (f : ℕ) (hf : 3 ≤ f) (nl : Netlist BM)
    (hgen : busMux (busMuxComplexParams 1 ws L true) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMux_complex_eq_real] at hgen
  exact busMux_single_eval_misc (busMuxComplexWidths ws) L inp ty x hx f hf nl hgen t

end Casper.Blocks
