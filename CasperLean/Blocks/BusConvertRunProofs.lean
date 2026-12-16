/- Definitional presentation and driver facts for the original no-flag converter graph. -/
import CasperLean.Blocks.BusConvertComplexProofs
import CasperLean.Core.StructureLemmas
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def bvrsDefault : BusConvertLane := ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
def bvrsAt (lanes : List BusConvertLane) (i : ℕ) : BusConvertLane := lanes.getD i bvrsDefault

private def bvrsName : BV → String
  | .din => "din" | .misci => "misci" | .debus => "debus" | .conv i => s!"conv{i}"
  | .dmisc => "dmisc" | .bussify => "bussify" | .ofBussify => "of_bussify" | .dout => "dout"
  | .overflow => "overflow" | .misco => "misco"

def bvrsExpand (lanes : List BusConvertLane) : Prim :=
  let nbi := lanes.map (fun l => (l.input.width : ℤ))
  let bpi := lanes.map (fun l => l.input.bp)
  let tyi := lanes.map (fun l => if l.input.signed then (1 : ℤ) else 0)
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"), ("outputWidth", mat2str nbi),
     ("outputBinaryPt", mat2str bpi), ("outputArithmeticType", mat2str tyi)]
    1 lanes.length (Netlist.sem 64 (busExpand ⟨false,0,nbi,bpi,tyi⟩))

def bvrsCreate (lanes : List BusConvertLane) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString lanes.length)]
    lanes.length 1 (Netlist.sem 64 (busCreate lanes.length))

def bvrsConvert (l : BusConvertLane) (latency : ℕ) : Prim :=
  .xconvert .signed l.outputWidth l.outputBp l.quant.mode l.overflow latency

/-- Explicit no-overflow-flag drawing, including optional delayed misc path. -/
def busConvertRunDrawing (lanes : List BusConvertLane) (latency : ℕ) (misc : Bool) : Netlist BV where
  blocks := [(.din,.inport 1)] ++ (if misc then [(.misci,.inport 2)] else []) ++
    [(.debus,bvrsExpand lanes)] ++
    (List.range lanes.length).map (fun i => (.conv (i+1), bvrsConvert (bvrsAt lanes i) latency)) ++
    (if misc then [(.dmisc,.delay latency true)] else []) ++
    [(.bussify,bvrsCreate lanes),(.dout,.outport 1)] ++
    (if misc then [(.misco,.outport 2)] else [])
  wires := [⟨.din,1,.debus,1⟩] ++
    (List.range lanes.length).map (fun i => ⟨.debus,i+1,.conv (i+1),1⟩) ++
    (if misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range lanes.length).map (fun i => ⟨.conv (i+1),1,.bussify,i+1⟩) ++
    [⟨.bussify,1,.dout,1⟩] ++ (if misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name := bvrsName

private theorem bvrs_blocks_mem (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (v : BV × Prim) :
    v ∈ (busConvertRunDrawing lanes L m).blocks ↔
      v = (.din,.inport 1) ∨ (m = true ∧ v = (.misci,.inport 2)) ∨
      v = (.debus,bvrsExpand lanes) ∨
      (∃ i < lanes.length, v = (.conv (i+1), bvrsConvert (bvrsAt lanes i) L)) ∨
      (m = true ∧ v = (.dmisc,.delay L true)) ∨ v = (.bussify,bvrsCreate lanes) ∨
      v = (.dout,.outport 1) ∨ (m = true ∧ v = (.misco,.outport 2)) := by
  cases m <;> simp [busConvertRunDrawing, List.mem_map, List.mem_range] <;> aesop

private theorem bvrs_wires_mem (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (w : Wire BV) :
    w ∈ (busConvertRunDrawing lanes L m).wires ↔
      w = ⟨.din,1,.debus,1⟩ ∨
      (∃ i < lanes.length, w = ⟨.debus,i+1,.conv (i+1),1⟩) ∨
      (m = true ∧ w = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < lanes.length, w = ⟨.conv (i+1),1,.bussify,i+1⟩) ∨
      w = ⟨.bussify,1,.dout,1⟩ ∨ (m = true ∧ w = ⟨.dmisc,1,.misco,1⟩) := by
  cases m <;> simp [busConvertRunDrawing, List.mem_map, List.mem_range] <;> aesop

private theorem bvrsPrim_din (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).prim .din = some (.inport 1) := by
  cases m <;> simp [busConvertRunDrawing, Netlist.prim]

private theorem bvrsPrim_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).prim .debus = some (bvrsExpand lanes) := by
  cases m <;> simp [busConvertRunDrawing, Netlist.prim]

private theorem bvrsPrim_bussify (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).prim .bussify = some (bvrsCreate lanes) := by
  have hf : (List.range lanes.length).find? (fun _ => false) = none := by
    apply List.find?_eq_none.mpr; simp
  cases m <;> simp [busConvertRunDrawing, Netlist.prim, hf]

private theorem bvrsPrim_dout (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).prim .dout = some (.outport 1) := by
  have hf : (List.range lanes.length).find? (fun _ => false) = none := by
    apply List.find?_eq_none.mpr; simp
  cases m <;> simp [busConvertRunDrawing, Netlist.prim, hf]

private theorem bvrsPrim_conv (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertRunDrawing lanes L m).prim (.conv (i+1)) = some (bvrsConvert (bvrsAt lanes i) L) := by
  apply Netlist.prim_of_unique
  · exact (bvrs_blocks_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
  · intro v hv heq
    rcases (bvrs_blocks_mem lanes L m v).mp hv with h | ⟨hm,h⟩ | h | ⟨j,hj,h⟩ |
      ⟨hm,h⟩ | h | h | ⟨hm,h⟩
    · cases h; cases heq
    · cases h; cases heq
    · cases h; cases heq
    · cases h
      simp at heq
      have : j = i := by omega
      subst j
      rfl
    · cases h; cases heq
    · cases h; cases heq
    · cases h; cases heq
    · cases h; cases heq

private theorem bvrsDriver_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).driver .debus 1 = some (.din,1) := by
  simp [busConvertRunDrawing, Netlist.driver]

private theorem bvrsDriver_conv (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertRunDrawing lanes L m).driver (.conv (i+1)) 1 = some (.debus,i+1) := by
  apply Netlist.driver_of_unique
  · exact (bvrs_wires_mem lanes L m _).mpr (Or.inr (Or.inl ⟨i,hi,rfl⟩))
  · intro w hw hdst hdp
    rcases (bvrs_wires_mem lanes L m w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
      ⟨j,hj,h⟩ | h | ⟨hm,h⟩
    · cases h; cases hdst
    · cases h
      simp at hdst
      have : j = i := by omega
      subst j
      rfl
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst

private theorem bvrsDriver_bussify (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertRunDrawing lanes L m).driver .bussify (i+1) = some (.conv (i+1),1) := by
  apply Netlist.driver_of_unique
  · exact (bvrs_wires_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
  · intro w hw hdst hdp
    rcases (bvrs_wires_mem lanes L m w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
      ⟨j,hj,h⟩ | h | ⟨hm,h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h
      simp at hdp
      have : j = i := by omega
      subst j
      rfl
    · cases h; cases hdst
    · cases h; cases hdst

private theorem bvrsDriver_dout (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).driver .dout 1 = some (.bussify,1) := by
  apply Netlist.driver_of_unique
  · exact (bvrs_wires_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · intro w hw hdst hdp
    rcases (bvrs_wires_mem lanes L m w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
      ⟨j,hj,h⟩ | h | ⟨hm,h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; rfl
    · cases h; cases hdst

private theorem bvrsPrim_misci (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).prim .misci = some (.inport 2) := by
  simp [busConvertRunDrawing, Netlist.prim]
private theorem bvrsPrim_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).prim .dmisc = some (.delay L true) := by
  have hf : (List.range lanes.length).find? (fun _ => false) = none := by
    apply List.find?_eq_none.mpr; simp
  simp [busConvertRunDrawing, Netlist.prim, hf]
private theorem bvrsPrim_misco (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).prim .misco = some (.outport 2) := by
  have hf : (List.range lanes.length).find? (fun _ => false) = none := by
    apply List.find?_eq_none.mpr; simp
  simp [busConvertRunDrawing, Netlist.prim, hf]

private theorem bvrsDriver_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).driver .dmisc 1 = some (.misci,1) := by
  apply Netlist.driver_of_unique
  · exact (bvrs_wires_mem lanes L true _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  · intro w hw hdst hdp
    rcases (bvrs_wires_mem lanes L true w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
      ⟨j,hj,h⟩ | h | ⟨hm,h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; rfl
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst

private theorem bvrsDriver_misco (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).driver .misco 1 = some (.dmisc,1) := by
  apply Netlist.driver_of_unique
  · exact (bvrs_wires_mem lanes L true _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))
  · intro w hw hdst hdp
    rcases (bvrs_wires_mem lanes L true w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
      ⟨j,hj,h⟩ | h | ⟨hm,h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; rfl


/-- The graph used for the scheduler is definitionally the existing generated drawing. -/
theorem busConvertDrawing_eq_runDrawing (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    busConvertDrawing lanes L m = busConvertRunDrawing lanes L m := rfl

private def bvrExtra (m : Bool) : ℕ := if m then 1 else 0
private def bvrDebus (m : Bool) : ℕ := 1 + bvrExtra m
private def bvrConv (m : Bool) (i : ℕ) : ℕ := 2 + bvrExtra m + i
private def bvrDmisc (lanes : List BusConvertLane) (m : Bool) : ℕ := 2 + bvrExtra m + lanes.length
private def bvrJoin (lanes : List BusConvertLane) (m : Bool) : ℕ := 2 + 2*bvrExtra m + lanes.length
private def bvrOut (lanes : List BusConvertLane) (m : Bool) : ℕ := 3 + 2*bvrExtra m + lanes.length
private def bvrMisco (lanes : List BusConvertLane) (m : Bool) : ℕ := 4 + 2*bvrExtra m + lanes.length

@[simp] private theorem bvr_length (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).blocks.length = 4 + 3*bvrExtra m + lanes.length := by
  cases m <;> simp [busConvertRunDrawing,bvrExtra] <;> omega

private theorem bvr_get_din (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).blocks[0]? = some (.din,.inport 1) := by
  cases m <;> simp [busConvertRunDrawing]
private theorem bvr_get_misci (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).blocks[1]? = some (.misci,.inport 2) := by
  simp [busConvertRunDrawing]
private theorem bvr_get_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).blocks[bvrDebus m]? = some (.debus,bvrsExpand lanes) := by
  cases m <;> simp [busConvertRunDrawing,bvrDebus,bvrExtra]
private theorem bvr_get_neg (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ)
    (hi : i < lanes.length) :
    (busConvertRunDrawing lanes L m).blocks[bvrConv m i]? = some
      (.conv (i+1),bvrsConvert (lanes[i]'hi) L) := by
  cases m <;> simp [busConvertRunDrawing,bvrConv,bvrExtra,Nat.add_comm]
  all_goals rw [List.getElem?_append_left (by simpa using hi)]
  all_goals simp [hi,bvrsAt]
private theorem bvr_get_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).blocks[bvrDmisc lanes true]? = some (.dmisc,.delay L true) := by
  simp [busConvertRunDrawing,bvrDmisc,bvrExtra,Nat.add_comm]
private theorem bvr_get_join (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).blocks[bvrJoin lanes m]? = some (.bussify,bvrsCreate lanes) := by
  cases m <;> simp [busConvertRunDrawing,bvrJoin,bvrExtra,Nat.add_comm]
private theorem bvr_get_out (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).blocks[bvrOut lanes m]? = some (.dout,.outport 1) := by
  cases m <;> simp [busConvertRunDrawing,bvrOut,bvrExtra,Nat.add_comm]
private theorem bvr_get_misco (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).blocks[bvrMisco lanes true]? = some (.misco,.outport 2) := by
  simp [busConvertRunDrawing,bvrMisco,bvrExtra,Nat.add_comm]

private theorem bvr_nodup (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    ((busConvertRunDrawing lanes L m).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => BV.conv (i+1)) := by
    intro i j h
    have h' := BV.conv.inj h
    omega
  have hn : ((List.range lanes.length).map (fun i => BV.conv (i+1))).Nodup :=
    List.Nodup.map hinj List.nodup_range
  cases m <;> simp [busConvertRunDrawing,List.map_append,List.map_map,Function.comp_def,
    List.nodup_append,hn]

private theorem bvr_find (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (v : BV × Prim) (hget : (busConvertRunDrawing lanes L m).blocks[i]? = some v) :
    (busConvertRunDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busConvertRunDrawing lanes L m).blocks.length := by omega
    have hjEq : ((busConvertRunDrawing lanes L m).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busConvertRunDrawing lanes L m).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busConvertRunDrawing lanes L m).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bvr_nodup lanes L m).getElem_inj_iff.mp hids
    omega

private theorem bvr_find_din (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = .din) = some 0 := by
  exact bvr_find lanes L m 0 _ (bvr_get_din lanes L m)
private theorem bvr_find_misci (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).blocks.toArray.findIdx? (fun b => b.1 = .misci) = some 1 := by
  exact bvr_find lanes L true 1 _ (bvr_get_misci lanes L)
private theorem bvr_find_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = .debus) = some (bvrDebus m) := by
  exact bvr_find lanes L m _ _ (bvr_get_debus lanes L m)
private theorem bvr_find_neg (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    (busConvertRunDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = .conv (i+1)) = some (bvrConv m i) := by
  exact bvr_find lanes L m _ _ (bvr_get_neg lanes L m i hi)
private theorem bvr_find_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertRunDrawing lanes L true).blocks.toArray.findIdx? (fun b => b.1 = .dmisc) = some (bvrDmisc lanes true) := by
  exact bvr_find lanes L true _ _ (bvr_get_dmisc lanes L)
private theorem bvr_find_join (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertRunDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = .bussify) = some (bvrJoin lanes m) := by
  exact bvr_find lanes L m _ _ (bvr_get_join lanes L m)

private theorem bvr_prim_din (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertRunDrawing lanes L m) 0 = .inport 1 := by
  cases m <;> simp [runPrim,busConvertRunDrawing]
private theorem bvr_prim_misci (lanes : List BusConvertLane) (L : ℕ) :
    runPrim (busConvertRunDrawing lanes L true) 1 = .inport 2 := by
  simp [runPrim,busConvertRunDrawing]
private theorem bvr_prim_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertRunDrawing lanes L m) (bvrDebus m) = bvrsExpand lanes := by
  cases m <;> simp [runPrim,busConvertRunDrawing,bvrDebus,bvrExtra]
private theorem bvr_prim_neg (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    runPrim (busConvertRunDrawing lanes L m) (bvrConv m i) =
      bvrsConvert (lanes[i]'hi) L := by
  simp [runPrim,bvr_get_neg lanes L m i hi]
private theorem bvr_prim_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    runPrim (busConvertRunDrawing lanes L true) (bvrDmisc lanes true) = .delay L true := by
  simp [runPrim,bvr_get_dmisc lanes L]
private theorem bvr_prim_join (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertRunDrawing lanes L m) (bvrJoin lanes m) = bvrsCreate lanes := by
  simp [runPrim,bvr_get_join lanes L m]
private theorem bvr_prim_out (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    runPrim (busConvertRunDrawing lanes L m) (bvrOut lanes m) = .outport 1 := by
  simp [runPrim,bvr_get_out lanes L m]
private theorem bvr_prim_misco (lanes : List BusConvertLane) (L : ℕ) :
    runPrim (busConvertRunDrawing lanes L true) (bvrMisco lanes true) = .outport 2 := by
  simp [runPrim,bvr_get_misco lanes L]

private theorem bvr_drivers_din (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busConvertRunDrawing lanes L m))[0]!) = #[] := by
  cases m <;> simp [runDrivers,busConvertRunDrawing,Prim.arity]
private theorem bvr_drivers_misci (lanes : List BusConvertLane) (L : ℕ) :
    ((runDrivers (busConvertRunDrawing lanes L true))[1]!) = #[] := by
  simp [runDrivers,busConvertRunDrawing,Prim.arity]
private theorem bvr_drivers_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busConvertRunDrawing lanes L m))[bvrDebus m]!) = #[some (0,1)] := by
  have hf : (busConvertRunDrawing lanes L m).blocks.findIdx? (fun b => b.1 = .din) = some 0 := by
    simpa using bvr_find_din lanes L m
  simp [runDrivers,bvr_get_debus lanes L m,bvrsDriver_debus lanes L m,hf,
    bvrsExpand,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bvr_drivers_neg (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    ((runDrivers (busConvertRunDrawing lanes L m))[bvrConv m i]!) = #[some (bvrDebus m,i+1)] := by
  have hf : (busConvertRunDrawing lanes L m).blocks.findIdx? (fun b => b.1 = .debus) = some (bvrDebus m) := by
    simpa using bvr_find_debus lanes L m
  simp [runDrivers,bvr_get_neg lanes L m i hi,bvrsDriver_conv lanes L m i hi,hf,
    bvrsConvert,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bvr_drivers_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    ((runDrivers (busConvertRunDrawing lanes L true))[bvrDmisc lanes true]!) = #[some (1,1)] := by
  have hf : (busConvertRunDrawing lanes L true).blocks.findIdx? (fun b => b.1 = .misci) = some 1 := by
    simpa using bvr_find_misci lanes L
  simp [runDrivers,bvr_get_dmisc lanes L,bvrsDriver_dmisc lanes L,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bvr_drivers_join (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    (((runDrivers (busConvertRunDrawing lanes L m))[bvrJoin lanes m]!)[i]?).getD none =
      some (bvrConv m i,1) := by
  have hf : (busConvertRunDrawing lanes L m).blocks.findIdx? (fun b => b.1 = .conv (i+1)) = some (bvrConv m i) := by
    simpa using bvr_find_neg lanes L m i hi
  simp [runDrivers,bvr_get_join lanes L m,bvrsDriver_bussify lanes L m i hi,hf,
    bvrsCreate,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
private theorem bvr_drivers_out (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busConvertRunDrawing lanes L m))[bvrOut lanes m]!) = #[some (bvrJoin lanes m,1)] := by
  have hf : (busConvertRunDrawing lanes L m).blocks.findIdx? (fun b => b.1 = .bussify) = some (bvrJoin lanes m) := by
    simpa using bvr_find_join lanes L m
  simp [runDrivers,bvr_get_out lanes L m,bvrsDriver_dout lanes L m,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bvr_drivers_misco (lanes : List BusConvertLane) (L : ℕ) :
    ((runDrivers (busConvertRunDrawing lanes L true))[bvrMisco lanes true]!) = #[some (bvrDmisc lanes true,1)] := by
  have hf : (busConvertRunDrawing lanes L true).blocks.findIdx? (fun b => b.1 = .dmisc) = some (bvrDmisc lanes true) := by
    simpa using bvr_find_dmisc lanes L
  simp [runDrivers,bvr_get_misco lanes L,bvrsDriver_misco lanes L,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]

private theorem bvr_cases (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (i : ℕ)
    (hi : i < (busConvertRunDrawing lanes L m).blocks.length) :
    i = 0 ∨ (m = true ∧ i = 1) ∨ i = bvrDebus m ∨
      (∃ q, q < lanes.length ∧ i = bvrConv m q) ∨
      (m = true ∧ i = bvrDmisc lanes m) ∨ i = bvrJoin lanes m ∨
      i = bvrOut lanes m ∨ (m = true ∧ i = bvrMisco lanes m) := by
  rw [bvr_length] at hi
  cases m with
  | false =>
    simp only [bvrExtra,Bool.false_eq_true,ite_false,Nat.mul_zero,add_zero] at hi
    simp only [Bool.false_eq_true,false_and,false_or,bvrDebus,bvrConv,bvrJoin,bvrOut,
      bvrExtra,ite_false,Nat.mul_zero,add_zero,or_false]
    by_cases h0 : i = 0
    · exact Or.inl h0
    · by_cases h1 : i = 1
      · exact Or.inr (Or.inl h1)
      · by_cases hq : i < 2+lanes.length
        · exact Or.inr (Or.inr (Or.inl ⟨i-2,by omega,by omega⟩))
        · have hf : i = 2+lanes.length ∨ i = 3+lanes.length := by omega
          exact Or.inr (Or.inr (Or.inr hf))
  | true =>
    simp only [bvrExtra,ite_true,Nat.mul_one] at hi
    simp only [true_and,bvrDebus,bvrConv,bvrDmisc,bvrJoin,bvrOut,bvrMisco,bvrExtra,
      ite_true,Nat.mul_one]
    by_cases h0 : i = 0
    · exact Or.inl h0
    · by_cases h1 : i = 1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : i = 1+1
        · exact Or.inr (Or.inr (Or.inl h2))
        · by_cases hq : i < 2+1+lanes.length
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i-3,by omega,by omega⟩)))
          · have hf : i = 2+1+lanes.length ∨ i = 2+2+lanes.length ∨
                i = 3+2+lanes.length ∨ i = 4+2+lanes.length := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr hf)))

abbrev BusConvertRunStream := Array (Option TV)
abbrev BusConvertRunOutputs := Array BusConvertRunStream
def busConvertRunNone (T : ℕ) : BusConvertRunStream := Array.replicate (T+1) none
def busConvertRunInput (ins : Array BusConvertRunStream) (T k : ℕ) : BusConvertRunStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none
def busConvertRunSplit (lanes : List BusConvertLane) (ins : Array BusConvertRunStream) (T : ℕ) : BusConvertRunOutputs :=
  runBlockStreams ins T (bvrsExpand lanes) [busConvertRunInput ins T 0]
def busConvertRunPart (lanes : List BusConvertLane) (ins : Array BusConvertRunStream) (T i : ℕ) : BusConvertRunStream :=
  (busConvertRunSplit lanes ins T)[i]?.getD (busConvertRunNone T)
def busConvertRunConvert (lanes : List BusConvertLane) (L : ℕ) (ins : Array BusConvertRunStream) (T i : ℕ) : BusConvertRunOutputs :=
  let l := bvrsAt lanes i
  runBlockStreams ins T (bvrsConvert l L) [busConvertRunPart lanes ins T i]
def busConvertRunLane (lanes : List BusConvertLane) (L : ℕ) (ins : Array BusConvertRunStream) (T i : ℕ) : BusConvertRunStream :=
  (busConvertRunConvert lanes L ins T i)[0]?.getD (busConvertRunNone T)
def busConvertRunJoin (lanes : List BusConvertLane) (L : ℕ) (ins : Array BusConvertRunStream) (T : ℕ) : BusConvertRunOutputs :=
  runBlockStreams ins T (bvrsCreate lanes)
    ((List.range lanes.length).map (busConvertRunLane lanes L ins T))
def busConvertRunPacked (lanes : List BusConvertLane) (L : ℕ) (ins : Array BusConvertRunStream) (T : ℕ) : BusConvertRunStream :=
  (busConvertRunJoin lanes L ins T)[0]?.getD (busConvertRunNone T)
def busConvertRunMisc (L : ℕ) (ins : Array BusConvertRunStream) (T : ℕ) : BusConvertRunOutputs :=
  runBlockStreams ins T (.delay L true) [busConvertRunInput ins T 1]
def busConvertRunMiscStream (L : ℕ) (ins : Array BusConvertRunStream) (T : ℕ) : BusConvertRunStream :=
  (busConvertRunMisc L ins T)[0]?.getD (busConvertRunNone T)

private def bvrNode (lanes : List BusConvertLane) (L : ℕ) (ins : Array BusConvertRunStream) (T : ℕ) : BV → BusConvertRunOutputs
  | .din => #[busConvertRunInput ins T 0]
  | .misci => #[busConvertRunInput ins T 1]
  | .debus => busConvertRunSplit lanes ins T
  | .conv k => busConvertRunConvert lanes L ins T (k-1)
  | .dmisc => busConvertRunMisc L ins T
  | .bussify => busConvertRunJoin lanes L ins T
  | .dout => #[busConvertRunPacked lanes L ins T]
  | .misco => #[busConvertRunMiscStream L ins T]
  | .ofBussify | .overflow => #[]
private def bvrTable (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (ins : Array BusConvertRunStream) (T : ℕ) : Array BusConvertRunOutputs :=
  (busConvertRunDrawing lanes L m).blocks.toArray.map fun b => bvrNode lanes L ins T b.1
@[simp] private theorem bvrTable_size (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (ins : Array BusConvertRunStream) (T : ℕ) :
    (bvrTable lanes L m ins T).size = (busConvertRunDrawing lanes L m).blocks.length := by
  simp [bvrTable]

private theorem bvrTable_din (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (ins : Array BusConvertRunStream) (T : ℕ) :
    (bvrTable lanes L m ins T)[0]? = some #[busConvertRunInput ins T 0] := by
  cases m <;> simp [bvrTable,bvrNode,busConvertRunDrawing]
private theorem bvrTable_misci (lanes : List BusConvertLane) (L : ℕ) (ins : Array BusConvertRunStream) (T : ℕ) :
    (bvrTable lanes L true ins T)[1]? = some #[busConvertRunInput ins T 1] := by
  simp [bvrTable,bvrNode,busConvertRunDrawing]
private theorem bvrTable_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (ins : Array BusConvertRunStream) (T : ℕ) :
    (bvrTable lanes L m ins T)[bvrDebus m]? = some (busConvertRunSplit lanes ins T) := by
  cases m <;> simp [bvrTable,bvrNode,busConvertRunDrawing,bvrDebus,bvrExtra]
private theorem bvrTable_neg (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (ins : Array BusConvertRunStream) (T i : ℕ)
    (hi : i < lanes.length) : (bvrTable lanes L m ins T)[bvrConv m i]? = some (busConvertRunConvert lanes L ins T i) := by
  simp [bvrTable,bvrNode,bvr_get_neg lanes L m i hi]
private theorem bvrTable_dmisc (lanes : List BusConvertLane) (L : ℕ) (ins : Array BusConvertRunStream) (T : ℕ) :
    (bvrTable lanes L true ins T)[bvrDmisc lanes true]? = some (busConvertRunMisc L ins T) := by
  simp [bvrTable,bvrNode,bvr_get_dmisc lanes L]
private theorem bvrTable_join (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (ins : Array BusConvertRunStream) (T : ℕ) :
    (bvrTable lanes L m ins T)[bvrJoin lanes m]? = some (busConvertRunJoin lanes L ins T) := by
  simp [bvrTable,bvrNode,bvr_get_join lanes L m]
private theorem bvrTable_out (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (ins : Array BusConvertRunStream) (T : ℕ) :
    (bvrTable lanes L m ins T)[bvrOut lanes m]? = some #[busConvertRunPacked lanes L ins T] := by
  simp [bvrTable,bvrNode,bvr_get_out lanes L m]
private theorem bvrTable_misco (lanes : List BusConvertLane) (L : ℕ) (ins : Array BusConvertRunStream) (T : ℕ) :
    (bvrTable lanes L true ins T)[bvrMisco lanes true]? = some #[busConvertRunMiscStream L ins T] := by
  simp [bvrTable,bvrNode,bvr_get_misco lanes L]

private theorem busConvertRunInputs_din (lanes : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertRunDrawing lanes L m) T st 0 = some [] := by
  simp [runInputs,bvr_prim_din,Prim.arity]
private theorem busConvertRunInputs_misci (lanes : List BusConvertLane) (L T : ℕ) (st : RunState) :
    runInputs (busConvertRunDrawing lanes L true) T st 1 = some [] := by
  simp [runInputs,bvr_prim_misci,Prim.arity]
private theorem busConvertRunInputs_debus (lanes : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertRunDrawing lanes L m) T st (bvrDebus m) = (do
      let x ← st[0]!
      pure [x[0]?.getD (busConvertRunNone T)]) := by
  simp [runInputs,bvr_prim_debus,bvrsExpand,Prim.arity,bvr_drivers_debus,
    busConvertRunNone]
  cases st[0]! <;> rfl
private theorem busConvertRunInputs_neg (lanes : List BusConvertLane) (L T : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) (st : RunState) :
    runInputs (busConvertRunDrawing lanes L m) T st (bvrConv m i) = (do
      let x ← st[bvrDebus m]!
      pure [x[i]?.getD (busConvertRunNone T)]) := by
  simp [runInputs,bvr_prim_neg lanes L m i hi,bvrsConvert,Prim.arity,bvr_drivers_neg lanes L m i hi,
    busConvertRunNone]
  cases st[bvrDebus m]! <;> rfl
private theorem busConvertRunInputs_dmisc (lanes : List BusConvertLane) (L T : ℕ) (st : RunState) :
    runInputs (busConvertRunDrawing lanes L true) T st (bvrDmisc lanes true) = (do
      let x ← st[1]!
      pure [x[0]?.getD (busConvertRunNone T)]) := by
  simp [runInputs,bvr_prim_dmisc,Prim.arity,bvr_drivers_dmisc,busConvertRunNone]
  cases st[1]! <;> rfl
private theorem bvrMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem busConvertRunInputs_join (lanes : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertRunDrawing lanes L m) T st (bvrJoin lanes m) =
      (List.range lanes.length).mapM fun i =>
        st[bvrConv m i]!.map fun x => x[0]?.getD (busConvertRunNone T) := by
  unfold runInputs
  rw [bvr_prim_join]
  simp only [bvrsCreate,Prim.arity]
  apply bvrMapM_congr
  intro i hi
  rw [bvr_drivers_join lanes L m i (List.mem_range.mp hi)]
  simp [busConvertRunNone]
private theorem busConvertRunInputs_out (lanes : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busConvertRunDrawing lanes L m) T st (bvrOut lanes m) = (do
      let x ← st[bvrJoin lanes m]!
      pure [x[0]?.getD (busConvertRunNone T)]) := by
  simp [runInputs,bvr_prim_out,Prim.arity,bvr_drivers_out,busConvertRunNone]
  cases st[bvrJoin lanes m]! <;> rfl
private theorem busConvertRunInputs_misco (lanes : List BusConvertLane) (L T : ℕ) (st : RunState) :
    runInputs (busConvertRunDrawing lanes L true) T st (bvrMisco lanes true) = (do
      let x ← st[bvrDmisc lanes true]!
      pure [x[0]?.getD (busConvertRunNone T)]) := by
  simp [runInputs,bvr_prim_misco,Prim.arity,bvr_drivers_misco,busConvertRunNone]
  cases st[bvrDmisc lanes true]! <;> rfl

private theorem bvr_topological (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    RunTopological (busConvertRunDrawing lanes L m) := by
  intro i hi j hj src port hd
  rcases bvr_cases lanes L m i hi with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i; simp [bvr_prim_din,Prim.arity] at hj
  · subst m; subst i; simp [bvr_prim_misci,Prim.arity] at hj
  · subst i
    rw [bvr_drivers_debus lanes L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bvrDebus,bvrExtra]
    | succ j => simp at hd
  · subst i
    rw [bvr_drivers_neg lanes L m q hq] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bvrDebus,bvrConv,bvrExtra] <;> omega
    | succ j => simp at hd
  · subst m; subst i
    rw [bvr_drivers_dmisc lanes L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bvrDmisc,bvrExtra]; omega
    | succ j => simp at hd
  · subst i
    have hj' : j < lanes.length := by simpa [bvr_prim_join,bvrsCreate,Prim.arity] using hj
    rw [bvr_drivers_join lanes L m j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [bvrConv,bvrJoin,bvrExtra] <;> omega
  · subst i
    rw [bvr_drivers_out lanes L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bvrJoin,bvrOut,bvrExtra]
    | succ j => simp at hd
  · subst m; subst i
    rw [bvr_drivers_misco lanes L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bvrDmisc,bvrMisco,bvrExtra]
    | succ j => simp at hd

private def bvrState (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertRunStream) (T : ℕ) : RunState := (bvrTable lanes L m ins T).map some

private theorem bvrEquations (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertRunStream) (T : ℕ) :
    RunEquations (busConvertRunDrawing lanes L m) ins T (bvrTable lanes L m ins T) := by
  intro i hi
  have hi' : i < (busConvertRunDrawing lanes L m).blocks.length := by simpa using hi
  rcases bvr_cases lanes L m i hi' with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i
    refine ⟨[],busConvertRunInputs_din lanes L T m _,?_⟩
    rw [bvr_prim_din]
    have hv := (Array.getElem?_eq_some_iff.mp (bvrTable_din lanes L m ins T)).choose_spec
    simpa [runBlockStreams,busConvertRunInput] using hv
  · subst m; subst i
    refine ⟨[],busConvertRunInputs_misci lanes L T _,?_⟩
    rw [bvr_prim_misci]
    have hv := (Array.getElem?_eq_some_iff.mp (bvrTable_misci lanes L ins T)).choose_spec
    simpa [runBlockStreams,busConvertRunInput] using hv
  · subst i
    refine ⟨[busConvertRunInput ins T 0],?_,?_⟩
    · rw [busConvertRunInputs_debus]
      have hv := (Array.getElem?_eq_some_iff.mp (bvrTable_din lanes L m ins T)).choose_spec
      simp [hv]
    · rw [bvr_prim_debus]
      exact (Array.getElem?_eq_some_iff.mp (bvrTable_debus lanes L m ins T)).choose_spec
  · subst i
    refine ⟨[busConvertRunPart lanes ins T q],?_,?_⟩
    · rw [busConvertRunInputs_neg lanes L T m q hq]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bvrTable_debus,busConvertRunPart]
    · rw [bvr_prim_neg lanes L m q hq]
      have hv := (Array.getElem?_eq_some_iff.mp (bvrTable_neg lanes L m ins T q hq)).choose_spec
      simpa [busConvertRunConvert,bvrsAt,List.getElem?_eq_getElem hq] using hv
  · subst m; subst i
    refine ⟨[busConvertRunInput ins T 1],?_,?_⟩
    · rw [busConvertRunInputs_dmisc]
      have hv := (Array.getElem?_eq_some_iff.mp (bvrTable_misci lanes L ins T)).choose_spec
      rw [getElem!_pos _ 1 (by simp [bvrExtra]; omega)]
      simp [hv]
    · rw [bvr_prim_dmisc]
      exact (Array.getElem?_eq_some_iff.mp (bvrTable_dmisc lanes L ins T)).choose_spec
  · subst i
    refine ⟨(List.range lanes.length).map (busConvertRunLane lanes L ins T),?_,?_⟩
    · rw [busConvertRunInputs_join]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bvrTable_neg lanes L m ins T q (List.mem_range.mp hq),busConvertRunLane]
    · rw [bvr_prim_join]
      exact (Array.getElem?_eq_some_iff.mp (bvrTable_join lanes L m ins T)).choose_spec
  · subst i
    refine ⟨[busConvertRunPacked lanes L ins T],?_,?_⟩
    · rw [busConvertRunInputs_out]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bvrTable_join,busConvertRunPacked]
    · rw [bvr_prim_out]
      exact (Array.getElem?_eq_some_iff.mp (bvrTable_out lanes L m ins T)).choose_spec
  · subst m; subst i
    refine ⟨[busConvertRunMiscStream L ins T],?_,?_⟩
    · rw [busConvertRunInputs_misco]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bvrTable_dmisc,busConvertRunMiscStream]
    · rw [bvr_prim_misco]
      exact (Array.getElem?_eq_some_iff.mp (bvrTable_misco lanes L ins T)).choose_spec

private theorem bvrSchedule (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertRunStream) (T : ℕ) :
    runSchedule (busConvertRunDrawing lanes L m) ins T = (bvrTable lanes L m ins T).map some := by
  let table := bvrTable lanes L m ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busConvertRunDrawing lanes L m).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busConvertRunDrawing lanes L m) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busConvertRunDrawing lanes L m) ins T table
        (by simp [table]) (bvr_topological lanes L m) (bvrEquations lanes L m ins T)
        (by rw [bvr_length]; cases m <;> simp [bvrExtra]))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table] using hi)]
      simp)
  simpa [states,table] using hs

private theorem bvrFoldZeros (n z : ℕ) : (List.replicate n (0:ℕ)).foldl max z = z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem bvrCollect (lanes : List BusConvertLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runCollect (busConvertRunDrawing lanes L m) T st =
      (if m then #[((st[bvrOut lanes m]!).bind (·[0]?)).getD (busConvertRunNone T),
        ((st[bvrMisco lanes m]!).bind (·[0]?)).getD (busConvertRunNone T)]
       else #[((st[bvrOut lanes m]!).bind (·[0]?)).getD (busConvertRunNone T)]) := by
  have hn : (List.range lanes.length).findIdx? (fun _ => false) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    simp
  cases m <;> simp [runCollect,busConvertRunDrawing,bvrOut,bvrMisco,bvrExtra,busConvertRunNone,
    bvrsExpand,bvrsCreate,bvrsConvert,List.map_map,Function.comp_def,List.findIdx?_cons,
    bvrFoldZeros,hn,Nat.add_comm,List.range_succ]
  all_goals
    have h1 : 1+(1+(lanes.length+1)) = lanes.length+3 := by omega
    have h2 : 1+(1+(1+(lanes.length+2))) = lanes.length+5 := by omega
    have h3 : 1+(1+(1+(lanes.length+3))) = lanes.length+6 := by omega
    simp [h1,h2,h3]

/-- Exact output streams expressed by the actual nested child runners and
conversion primitives. The representation preserves missing inputs and type changes. -/
def busConvertRunStreams (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if m then #[busConvertRunPacked lanes L ins T,busConvertRunMiscStream L ins T]
  else #[busConvertRunPacked lanes L ins T]

/-- The optimized runner of the drawn graph equals the stream construction;
this holds even when child streams contain absent values or changing types. -/
theorem busConvertRunDrawing_run (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busConvertRunDrawing lanes L m).run ins T = busConvertRunStreams lanes L m ins T := by
  rw [run_eq_schedule,bvrSchedule lanes L m ins T,bvrCollect]
  cases m <;> simp [busConvertRunStreams,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bvrTable_out,bvrTable_misco]


/-- The existing generated drawing itself uses the certified actual scheduler. -/
theorem busConvertDrawing_run (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (ins : Array BusConvertRunStream) (T : ℕ) :
    (busConvertDrawing lanes L m).run ins T = busConvertRunStreams lanes L m ins T := by
  rw [busConvertDrawing_eq_runDrawing]
  exact busConvertRunDrawing_run lanes L m ins T

/-- Exact generated no-overflow-port semantics, for arbitrary optional streams. -/
theorem busConvert_sem (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (fuel : ℕ) (ins : Array BusConvertRunStream) (T : ℕ) :
    Netlist.sem fuel (busConvert (busConvertParams lanes L m)) ins T =
      busConvertRunStreams lanes L m ins T := by
  rw [busConvert_generate lanes L m hn]
  exact busConvertDrawing_run lanes L m ins T

end Casper.Blocks
