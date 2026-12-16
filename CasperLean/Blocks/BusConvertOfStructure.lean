/- Matched-vector bus_convert with the actual convert_of children and overflow port. -/
import CasperLean.Blocks.BusConvertComplexProofs
import CasperLean.Blocks.ConvertOfStageValueProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed Casper.Convert

/-- Full-length arithmetic vectors with the source overflow port enabled. -/
def busConvertOfParams (lanes : List BusConvertLane) (L : ℕ) (misc : Bool) : BusConvertP :=
  {busConvertParams lanes L misc with of := true}

def busConvertOfDefault : BusConvertLane := ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
def busConvertOfAt (lanes : List BusConvertLane) (i : ℕ) : BusConvertLane := lanes.getD i busConvertOfDefault

def BusConvertLane.convertOfParams (l : BusConvertLane) (L : ℕ) : ConvertOfP :=
  ⟨l.input.width,l.input.bp,l.outputWidth,l.outputBp,l.quant.mode,l.overflow,L⟩

def busConvertOfExpand (lanes : List BusConvertLane) : Prim :=
  let nbi := lanes.map (fun l => (l.input.width : ℤ))
  let bpi := lanes.map (fun l => l.input.bp)
  let tyi := lanes.map (fun l => if l.input.signed then (1 : ℤ) else 0)
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"), ("outputWidth", mat2str nbi),
     ("outputBinaryPt", mat2str bpi), ("outputArithmeticType", mat2str tyi)]
    1 lanes.length (Netlist.sem 64 (busExpand ⟨false,0,nbi,bpi,tyi⟩))

def busConvertOfCreate (lanes : List BusConvertLane) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString lanes.length)]
    lanes.length 1 (Netlist.sem 64 (busCreate lanes.length))

/-- The source's actual two-output convert_of library and mask strings. -/
def BusConvertLane.convertOfPrim (l : BusConvertLane) (L : ℕ) : Prim :=
  let p := l.convertOfParams L
  .lib "casper_library_misc/convert_of"
    [("bit_width_i",toString p.bitWidthI),("binary_point_i",toString p.binaryPointI),
     ("bit_width_o",toString p.bitWidthO),("binary_point_o",toString p.binaryPointO),
     ("csp_latency",toString L),("overflow",ovfStr l.overflow),
     ("quantization",if l.quant.mode = .roundEven then "Round  (unbiased: even values)" else quantStr l.quant.mode)]
    1 2 (Netlist.sem 64 (convertOfNl p))

def busConvertOfName : BV → String
  | .din => "din" | .misci => "misci" | .debus => "debus" | .conv i => s!"conv{i}"
  | .dmisc => "dmisc" | .bussify => "bussify" | .ofBussify => "of_bussify" | .dout => "dout"
  | .overflow => "overflow" | .misco => "misco"

/-- Exact source drawing before cleanup, including both packed physical outputs. -/
def busConvertOfDrawing (lanes : List BusConvertLane) (L : ℕ) (misc : Bool) : Netlist BV where
  blocks := [(.din,.inport 1)] ++ (if misc then [(.misci,.inport 2)] else []) ++
    [(.debus,busConvertOfExpand lanes)] ++
    (List.range lanes.length).map (fun i => (.conv (i+1),(busConvertOfAt lanes i).convertOfPrim L)) ++
    (if misc then [(.dmisc,.delay L true)] else []) ++
    [(.bussify,busConvertOfCreate lanes),(.ofBussify,busConvertOfCreate lanes),
      (.dout,.outport 1),(.overflow,.outport 2)] ++
    (if misc then [(.misco,.outport 3)] else [])
  wires := [⟨.din,1,.debus,1⟩] ++
    (List.range lanes.length).map (fun i => ⟨.debus,i+1,.conv (i+1),1⟩) ++
    (if misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range lanes.length).map (fun i => ⟨.conv (i+1),1,.bussify,i+1⟩) ++
    (List.range lanes.length).map (fun i => ⟨.conv (i+1),2,.ofBussify,i+1⟩) ++
    [⟨.bussify,1,.dout,1⟩,⟨.ofBussify,1,.overflow,1⟩] ++
    (if misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name := busConvertOfName

private theorem bvo_mem_blocks (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (v : BV × Prim) :
    v ∈ (busConvertOfDrawing lanes L m).blocks ↔
      v = (.din,.inport 1) ∨ (m = true ∧ v = (.misci,.inport 2)) ∨
      v = (.debus,busConvertOfExpand lanes) ∨
      (∃ i < lanes.length, v = (.conv (i+1),(busConvertOfAt lanes i).convertOfPrim L)) ∨
      (m = true ∧ v = (.dmisc,.delay L true)) ∨ v = (.bussify,busConvertOfCreate lanes) ∨
      v = (.ofBussify,busConvertOfCreate lanes) ∨ v = (.dout,.outport 1) ∨
      v = (.overflow,.outport 2) ∨ (m = true ∧ v = (.misco,.outport 3)) := by
  cases m <;> simp [busConvertOfDrawing,List.mem_map,List.mem_range] <;> aesop

private theorem bvo_mem_wires (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (w : Wire BV) :
    w ∈ (busConvertOfDrawing lanes L m).wires ↔
      w = ⟨.din,1,.debus,1⟩ ∨ (∃ i < lanes.length, w = ⟨.debus,i+1,.conv (i+1),1⟩) ∨
      (m = true ∧ w = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < lanes.length, w = ⟨.conv (i+1),1,.bussify,i+1⟩) ∨
      (∃ i < lanes.length, w = ⟨.conv (i+1),2,.ofBussify,i+1⟩) ∨
      w = ⟨.bussify,1,.dout,1⟩ ∨ w = ⟨.ofBussify,1,.overflow,1⟩ ∨
      (m = true ∧ w = ⟨.dmisc,1,.misco,1⟩) := by
  cases m <;> simp [busConvertOfDrawing,List.mem_map,List.mem_range] <;> aesop

private def bvoPrimSpec (lanes : List BusConvertLane) (L : ℕ) : BV → Prim
  | .din => .inport 1 | .misci => .inport 2 | .debus => busConvertOfExpand lanes
  | .conv i => (busConvertOfAt lanes (i-1)).convertOfPrim L
  | .dmisc => .delay L true | .bussify | .ofBussify => busConvertOfCreate lanes
  | .dout => .outport 1 | .overflow => .outport 2 | .misco => .outport 3
private theorem bvo_mem_spec (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (v : BV × Prim)
    (hv : v ∈ (busConvertOfDrawing lanes L m).blocks) : v.2 = bvoPrimSpec lanes L v.1 := by
  rcases (bvo_mem_blocks lanes L m v).mp hv with rfl | ⟨_,rfl⟩ | rfl | ⟨i,_,rfl⟩ |
    ⟨_,rfl⟩ | rfl | rfl | rfl | rfl | ⟨_,rfl⟩ <;> simp [bvoPrimSpec]
private theorem bvo_prim_of_mem (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (vtx : BV)
    (hb : (vtx,bvoPrimSpec lanes L vtx) ∈ (busConvertOfDrawing lanes L m).blocks) :
    (busConvertOfDrawing lanes L m).prim vtx = some (bvoPrimSpec lanes L vtx) := by
  apply Netlist.prim_of_unique _ _ _ hb
  intro v hv he
  rw [bvo_mem_spec lanes L m v hv,he]

private def bvoDriverSpec : BV → ℕ → Option (BV × ℕ)
  | .debus, _ => some (.din,1)
  | .conv k, _ => some (.debus,k)
  | .dmisc, _ => some (.misci,1)
  | .bussify, k => some (.conv k,1)
  | .ofBussify, k => some (.conv k,2)
  | .dout, _ => some (.bussify,1)
  | .overflow, _ => some (.ofBussify,1)
  | .misco, _ => some (.dmisc,1)
  | _, _ => none
private theorem bvo_wire_spec (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (w : Wire BV)
    (hw : w ∈ (busConvertOfDrawing lanes L m).wires) :
    bvoDriverSpec w.dst w.dp = some (w.src,w.sp) := by
  rcases (bvo_mem_wires lanes L m w).mp hw with rfl | ⟨i,_,rfl⟩ | ⟨_,rfl⟩ | ⟨i,_,rfl⟩ |
    ⟨i,_,rfl⟩ | rfl | rfl | ⟨_,rfl⟩ <;> rfl
private theorem bvo_driver_of_mem (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (w : Wire BV)
    (hw : w ∈ (busConvertOfDrawing lanes L m).wires) :
    (busConvertOfDrawing lanes L m).driver w.dst w.dp = some (w.src,w.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro v hv hd hp
  have h := bvo_wire_spec lanes L m v hv
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bvo_wire_spec lanes L m w hw))

theorem busConvertOf_prim_din (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing lanes L m).prim .din = some (.inport 1) := by
  apply bvo_prim_of_mem; simp [busConvertOfDrawing,bvoPrimSpec]
theorem busConvertOf_prim_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing lanes L m).prim .debus = some (busConvertOfExpand lanes) := by
  apply bvo_prim_of_mem; simp [busConvertOfDrawing,bvoPrimSpec]
theorem busConvertOf_prim_bussify (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing lanes L m).prim .bussify = some (busConvertOfCreate lanes) := by
  apply bvo_prim_of_mem; simp [busConvertOfDrawing,bvoPrimSpec]
theorem busConvertOf_prim_ofBussify (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing lanes L m).prim .ofBussify = some (busConvertOfCreate lanes) := by
  apply bvo_prim_of_mem; simp [busConvertOfDrawing,bvoPrimSpec]
theorem busConvertOf_prim_dout (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing lanes L m).prim .dout = some (.outport 1) := by
  apply bvo_prim_of_mem; simp [busConvertOfDrawing,bvoPrimSpec]
theorem busConvertOf_prim_overflow (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing lanes L m).prim .overflow = some (.outport 2) := by
  apply bvo_prim_of_mem; simp [busConvertOfDrawing,bvoPrimSpec]
theorem busConvertOf_prim_misci (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing lanes L true).prim .misci = some (.inport 2) := by
  apply bvo_prim_of_mem; simp [busConvertOfDrawing,bvoPrimSpec]
theorem busConvertOf_prim_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing lanes L true).prim .dmisc = some (.delay L true) := by
  apply bvo_prim_of_mem; simp [busConvertOfDrawing,bvoPrimSpec]
theorem busConvertOf_prim_misco (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing lanes L true).prim .misco = some (.outport 3) := by
  apply bvo_prim_of_mem; simp [busConvertOfDrawing,bvoPrimSpec]
theorem busConvertOf_prim_conv (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertOfDrawing lanes L m).prim (.conv (i+1)) = some ((lanes[i]'hi).convertOfPrim L) := by
  have h := bvo_prim_of_mem lanes L m (.conv (i+1))
  have hm : (.conv (i+1),bvoPrimSpec lanes L (.conv (i+1))) ∈ (busConvertOfDrawing lanes L m).blocks := by
    apply (bvo_mem_blocks lanes L m _).mpr
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,by simp [bvoPrimSpec]⟩)))
  simpa [bvoPrimSpec,busConvertOfAt,List.getElem?_eq_getElem hi] using h hm

theorem busConvertOf_driver_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing lanes L m).driver .debus 1 = some (.din,1) := by
  apply bvo_driver_of_mem lanes L m ⟨.din,1,.debus,1⟩
  simp [busConvertOfDrawing]
theorem busConvertOf_driver_dout (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing lanes L m).driver .dout 1 = some (.bussify,1) := by
  apply bvo_driver_of_mem lanes L m ⟨.bussify,1,.dout,1⟩
  simp [busConvertOfDrawing]
theorem busConvertOf_driver_overflow (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertOfDrawing lanes L m).driver .overflow 1 = some (.ofBussify,1) := by
  apply bvo_driver_of_mem lanes L m ⟨.ofBussify,1,.overflow,1⟩
  simp [busConvertOfDrawing]
theorem busConvertOf_driver_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing lanes L true).driver .dmisc 1 = some (.misci,1) := by
  apply bvo_driver_of_mem lanes L true ⟨.misci,1,.dmisc,1⟩
  simp [busConvertOfDrawing]
theorem busConvertOf_driver_misco (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertOfDrawing lanes L true).driver .misco 1 = some (.dmisc,1) := by
  apply bvo_driver_of_mem lanes L true ⟨.dmisc,1,.misco,1⟩
  simp [busConvertOfDrawing]
theorem busConvertOf_driver_conv (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertOfDrawing lanes L m).driver (.conv (i+1)) 1 = some (.debus,i+1) := by
  apply bvo_driver_of_mem lanes L m ⟨.debus,i+1,.conv (i+1),1⟩
  simp [busConvertOfDrawing,List.mem_map,hi]
theorem busConvertOf_driver_bussify (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertOfDrawing lanes L m).driver .bussify (i+1) = some ((.conv (i+1)),1) := by
  apply bvo_driver_of_mem lanes L m ⟨.conv (i+1),1,.bussify,i+1⟩
  simp [busConvertOfDrawing,List.mem_map,hi]
theorem busConvertOf_driver_ofBussify (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertOfDrawing lanes L m).driver .ofBussify (i+1) = some ((.conv (i+1)),2) := by
  apply bvo_driver_of_mem lanes L m ⟨.conv (i+1),2,.ofBussify,i+1⟩
  simp [busConvertOfDrawing,List.mem_map,hi]

private theorem bvo_driven (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (vtx : BV) (p : Prim) (hb : (vtx,p) ∈ (busConvertOfDrawing lanes L m).blocks)
    (j : ℕ) (hj : j < p.arity) : ((busConvertOfDrawing lanes L m).driver vtx (j+1)).isSome = true := by
  rcases (bvo_mem_blocks lanes L m (vtx,p)).mp hb with h | ⟨hm,h⟩ | h | ⟨i,hi,h⟩ |
    ⟨hm,h⟩ | h | h | h | h | ⟨hm,h⟩ <;> cases h
  · simp [Prim.arity] at hj
  · simp [Prim.arity] at hj
  · have : j = 0 := by simpa [busConvertOfExpand,Prim.arity] using hj
    subst j; simp [busConvertOf_driver_debus]
  · have : j = 0 := by simpa [BusConvertLane.convertOfPrim,Prim.arity] using hj
    subst j; simp [busConvertOf_driver_conv,hi]
  · subst m
    have : j = 0 := by simpa [Prim.arity] using hj
    subst j; simp [busConvertOf_driver_dmisc]
  · have hj' : j < lanes.length := by simpa [busConvertOfCreate,Prim.arity] using hj
    simp [busConvertOf_driver_bussify,hj']
  · have hj' : j < lanes.length := by simpa [busConvertOfCreate,Prim.arity] using hj
    simp [busConvertOf_driver_ofBussify,hj']
  · have : j = 0 := by simpa [Prim.arity] using hj
    subst j; simp [busConvertOf_driver_dout]
  · have : j = 0 := by simpa [Prim.arity] using hj
    subst j; simp [busConvertOf_driver_overflow]
  · subst m
    have : j = 0 := by simpa [Prim.arity] using hj
    subst j; simp [busConvertOf_driver_misco]

private theorem bvo_connected_of_driver (nl : Netlist BV) (b : BV) (j : ℕ)
    (h : (nl.driver b j).isSome = true) : ∃ w ∈ nl.wires, w.src = b ∨ w.dst = b := by
  have he : (nl.wires.find? fun w => w.dst = b ∧ w.dp = j).isSome = true := by
    simpa [Netlist.driver] using h
  obtain ⟨w,hw,hp⟩ := List.find?_isSome.mp he
  exact ⟨w,hw,Or.inr (of_decide_eq_true hp).1⟩

/-- Every block of the actual nonempty overflow-enabled drawing survives cleanup. -/
theorem busConvertOfDrawing_clean (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) : (busConvertOfDrawing lanes L m).clean = busConvertOfDrawing lanes L m := by
  apply Netlist.clean_eq_self
  · exact bvo_driven lanes L m
  · intro vtx p hb
    by_cases hp : 0 < p.arity
    · exact bvo_connected_of_driver _ _ 1 (bvo_driven lanes L m vtx p hb 0 hp)
    · have hz : p.arity = 0 := by omega
      rcases (bvo_mem_blocks lanes L m (vtx,p)).mp hb with h | ⟨hm,h⟩ | h | ⟨i,hi,h⟩ |
        ⟨hm,h⟩ | h | h | h | h | ⟨hm,h⟩ <;> cases h
      · exact ⟨⟨.din,1,.debus,1⟩,(bvo_mem_wires lanes L m _).mpr (Or.inl rfl),Or.inl rfl⟩
      · exact ⟨⟨.misci,1,.dmisc,1⟩,(bvo_mem_wires lanes L m _).mpr
          (Or.inr (Or.inr (Or.inl ⟨hm,rfl⟩))),Or.inl rfl⟩
      · simp [busConvertOfExpand,Prim.arity] at hz
      · simp [BusConvertLane.convertOfPrim,Prim.arity] at hz
      · simp [Prim.arity] at hz
      · have h : lanes.length = 0 := by simpa only [busConvertOfCreate,Prim.arity] using hz
        omega
      · have h : lanes.length = 0 := by simpa only [busConvertOfCreate,Prim.arity] using hz
        omega
      · simp [Prim.arity] at hz
      · simp [Prim.arity] at hz
      · simp [Prim.arity] at hz

end Casper.Blocks
