/- Structure of the generated synchronous, non-complex bus_mult drawing. -/
import CasperLean.Blocks.BusMult
import CasperLean.Blocks.BusReplicateRunProofs
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Core.StructureLemmas
import CasperLean.Core.AddSubProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Quantization codes directly recognized by bus_mult. -/
inductive BusMultQuant | truncate | roundInf deriving DecidableEq, Repr

def BusMultQuant.code : BusMultQuant → ℤ
  | .truncate => 0 | .roundInf => 1

def BusMultQuant.mode : BusMultQuant → Quant
  | .truncate => .truncate | .roundInf => .roundInf

/-- One pair of arithmetic input formats and its output/operation settings. -/
structure BusMultLane where
  a : BusExpandLane
  b : BusExpandLane
  outputWidth : ℕ
  outputBp : ℤ
  outputSigned : Bool
  quant : BusMultQuant
  overflow : Ovf
  deriving Repr

/-- Positive widths and binary points accepted by the generated splitters. -/
def BusMultLane.Valid (l : BusMultLane) : Prop :=
  l.a.Valid ∧ l.b.Valid ∧ 0 < l.outputWidth ∧ l.outputBp ≤ l.outputWidth

def BusMultLane.arith (l : BusMultLane) : Arith :=
  if l.outputSigned then .signed else .unsigned

def BusMultLane.typeCode (l : BusMultLane) : ℤ := if l.outputSigned then 1 else 0

def BusMultLane.overflowCode (l : BusMultLane) : ℤ :=
  match l.overflow with | .wrap => 0 | .saturate => 1

/-- The three fixed-point multiplier implementations accepted by the generator. -/
inductive BusMultImpl | behavioral | embedded | standard deriving DecidableEq, Repr

def BusMultImpl.code : BusMultImpl → String
  | .behavioral => "behavioral HDL" | .embedded => "embedded multiplier core" | .standard => "standard core"

def BusMultImpl.usesBehavioral : BusMultImpl → Bool
  | .behavioral => true | _ => false

def BusMultImpl.usesEmbedded : BusMultImpl → Bool
  | .embedded => true | _ => false

/-- Full-length explicit real vectors, one zero-latency replication per input. -/
def busMultParams (lanes : List BusMultLane) (L : ℕ) (misc : Bool) (I : BusMultImpl) : BusMultP :=
  { nBitsA := lanes.map (fun l => (l.a.width : ℤ)), binPtA := lanes.map (·.a.bp),
    typeA := lanes.map (fun l => if l.a.signed then 1 else 0), cmplxA := false,
    nBitsB := lanes.map (fun l => (l.b.width : ℤ)), binPtB := lanes.map (·.b.bp),
    typeB := lanes.map (fun l => if l.b.signed then 1 else 0), cmplxB := false,
    nBitsOut := lanes.map (fun l => (l.outputWidth : ℤ)), binPtOut := lanes.map (·.outputBp),
    typeOut := lanes.map (·.typeCode), overflow := lanes.map (·.overflowCode),
    quantization := lanes.map (fun l => l.quant.code), misc := misc, multLatency := L,
    maxFanout := 2, fanLatency := 0, multiplierImplementation := I.code }

def busMultInputsA (lanes : List BusMultLane) : List BusExpandLane := lanes.map (·.a)
def busMultInputsB (lanes : List BusMultLane) : List BusExpandLane := lanes.map (·.b)
def busMultWidthsA (lanes : List BusMultLane) : List ℕ := busExpandWidths (busMultInputsA lanes)
def busMultWidthsB (lanes : List BusMultLane) : List ℕ := busExpandWidths (busMultInputsB lanes)
def busMultOutputWidths (lanes : List BusMultLane) : List ℕ := lanes.map (·.outputWidth)

def busMultDefault : BusMultLane := ⟨⟨0,0,false⟩,⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
def busMultAt (lanes : List BusMultLane) (i : ℕ) : BusMultLane := lanes.getD i busMultDefault

def BusMultLane.primitive (l : BusMultLane) (L : ℕ) (I : BusMultImpl) : Prim :=
  .multUser l.arith l.outputWidth l.outputBp l.quant.mode l.overflow L I.usesBehavioral I.usesEmbedded

def busMultSplit (ls : List BusExpandLane) : Prim :=
  debusPrim (ls.map (fun a => (a.width : ℤ))) (ls.map (·.bp))
    (ls.map (fun a => if a.signed then 1 else 0)) mat2str

def busMultRep : Prim :=
  .lib "casper_library_bus/bus_replicate"
    [("replication", "1"), ("csp_latency", "0"), ("misc", "off")] 1 1
    (Netlist.sem 64 (busReplicate ⟨1,0,false,false⟩))

def busMultName : BMu → String
  | .a => "a" | .b => "b" | .misci => "misci" | .repa => "repa" | .repb => "repb" | .aDebus => "a_debus"
  | .bDebus => "b_debus" | .mult i => s!"mult{i}" | .dmisc => "dmisc"
  | .bussify => "a*b_bussify" | .out => "a*b" | .misco => "misco"

/-- The explicit drawing, before the generator's cleanup pass. -/
def busMultDrawing (lanes : List BusMultLane) (L : ℕ) (misc : Bool) (I : BusMultImpl) : Netlist BMu where
  blocks := [(.a,.inport 1),(.b,.inport 2)] ++ (if misc then [(.misci,.inport 3)] else []) ++
    [(.repa,busMultRep),(.repb,busMultRep)] ++
    [(.aDebus,busMultSplit (busMultInputsA lanes)),
     (.bDebus,busMultSplit (busMultInputsB lanes))] ++
    (List.range lanes.length).map (fun i => (.mult (i+1),(busMultAt lanes i).primitive L I)) ++
    (if misc then [(.dmisc,.delay L true)] else []) ++
    [(.bussify,bussifyPrim lanes.length),(.out,.outport 1)] ++
    (if misc then [(.misco,.outport 2)] else [])
  wires := [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] ++
    (List.range lanes.length).flatMap (fun i =>
      [⟨.aDebus,i+1,.mult (i+1),1⟩,⟨.bDebus,i+1,.mult (i+1),2⟩]) ++
    (if misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range lanes.length).map (fun i => ⟨.mult (i+1),1,.bussify,i+1⟩) ++
    [⟨.bussify,1,.out,1⟩] ++ (if misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name := busMultName

private theorem bm_mem_blocks (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) (v : BMu × Prim) :
    v ∈ (busMultDrawing lanes L m I).blocks ↔
      v = (.a,.inport 1) ∨ v = (.b,.inport 2) ∨ (m = true ∧ v = (.misci,.inport 3)) ∨
      v = (.repa,busMultRep) ∨ v = (.repb,busMultRep) ∨
      v = (.aDebus,busMultSplit (busMultInputsA lanes)) ∨
      v = (.bDebus,busMultSplit (busMultInputsB lanes)) ∨
      (∃ i < lanes.length, v = (.mult (i+1),(busMultAt lanes i).primitive L I)) ∨
      (m = true ∧ v = (.dmisc,.delay L true)) ∨ v = (.bussify,bussifyPrim lanes.length) ∨
      v = (.out,.outport 1) ∨ (m = true ∧ v = (.misco,.outport 2)) := by
  cases m <;> simp [busMultDrawing, List.mem_map, List.mem_range] <;> aesop

private theorem bm_mem_wires (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) (w : Wire BMu) :
    w ∈ (busMultDrawing lanes L m I).wires ↔
      w = ⟨.a,1,.repa,1⟩ ∨ w = ⟨.b,1,.repb,1⟩ ∨
      w = ⟨.repa,1,.aDebus,1⟩ ∨ w = ⟨.repb,1,.bDebus,1⟩ ∨
      (∃ i < lanes.length, w = ⟨.aDebus,i+1,.mult (i+1),1⟩ ∨
        w = ⟨.bDebus,i+1,.mult (i+1),2⟩) ∨
      (m = true ∧ w = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < lanes.length, w = ⟨.mult (i+1),1,.bussify,i+1⟩) ∨
      w = ⟨.bussify,1,.out,1⟩ ∨ (m = true ∧ w = ⟨.dmisc,1,.misco,1⟩) := by
  cases m <;> simp [busMultDrawing, List.mem_map, List.mem_flatMap, List.mem_range] <;> aesop

private def bmPrimSpec (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) : BMu → Prim
  | .a => .inport 1 | .b => .inport 2 | .misci => .inport 3
  | .repa => busMultRep | .repb => busMultRep
  | .aDebus => busMultSplit (busMultInputsA lanes)
  | .bDebus => busMultSplit (busMultInputsB lanes)
  | .mult i => (busMultAt lanes (i-1)).primitive L I
  | .dmisc => .delay L true | .bussify => bussifyPrim lanes.length
  | .out => .outport 1 | .misco => .outport 2

private theorem bm_mem_spec (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) (v : BMu × Prim)
    (hv : v ∈ (busMultDrawing lanes L m I).blocks) : v.2 = bmPrimSpec lanes L I v.1 := by
  rcases (bm_mem_blocks lanes L m I v).mp hv with rfl | rfl | ⟨_,rfl⟩ | rfl | rfl | rfl | rfl | ⟨i,_,rfl⟩ |
    ⟨_,rfl⟩ | rfl | rfl | ⟨_,rfl⟩ <;> simp [bmPrimSpec]

private theorem bm_prim_of_mem (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) (vtx : BMu)
    (hb : (vtx,bmPrimSpec lanes L I vtx) ∈ (busMultDrawing lanes L m I).blocks) :
    (busMultDrawing lanes L m I).prim vtx = some (bmPrimSpec lanes L I vtx) := by
  apply Netlist.prim_of_unique _ _ _ hb
  intro v hv he
  rw [bm_mem_spec lanes L m I v hv, he]

theorem busMult_prim_a (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).prim .a = some (.inport 1) := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_b (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).prim .b = some (.inport 2) := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_repa (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).prim .repa = some busMultRep := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_repb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).prim .repb = some busMultRep := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_aDebus (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).prim .aDebus = some (busMultSplit (busMultInputsA lanes)) := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_bDebus (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).prim .bDebus = some (busMultSplit (busMultInputsB lanes)) := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_lane (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) (i : ℕ)
    (hi : i < lanes.length) :
    (busMultDrawing lanes L m I).prim (.mult (i+1)) = some ((lanes[i]'hi).primitive L I) := by
  have h := bm_prim_of_mem lanes L m I (.mult (i+1))
  have hm : (.mult (i+1),bmPrimSpec lanes L I (.mult (i+1))) ∈
      (busMultDrawing lanes L m I).blocks := by
    apply (bm_mem_blocks lanes L m I _).mpr
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i,hi,by simp [bmPrimSpec]⟩)))))))
  simpa [bmPrimSpec,busMultAt,List.getElem?_eq_getElem hi] using h hm

theorem busMult_prim_bussify (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).prim .bussify = some (bussifyPrim lanes.length) := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_dout (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).prim .out = some (.outport 1) := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_misci (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).prim .misci = some (.inport 3) := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_dmisc (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).prim .dmisc = some (.delay L true) := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]
theorem busMult_prim_misco (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).prim .misco = some (.outport 2) := by
  apply bm_prim_of_mem; simp [busMultDrawing,bmPrimSpec]

private def bmDriverSpec : BMu → ℕ → Option (BMu × ℕ)
  | .repa, _ => some (.a,1) | .repb, _ => some (.b,1)
  | .aDebus, _ => some (.repa,1) | .bDebus, _ => some (.repb,1)
  | .mult k, j => if j = 1 then some (.aDebus,k) else some (.bDebus,k)
  | .dmisc, _ => some (.misci,1) | .bussify, p => some (.mult p,1)
  | .out, _ => some (.bussify,1) | .misco, _ => some (.dmisc,1) | _, _ => none

private theorem bm_wire_spec (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) (w : Wire BMu)
    (hw : w ∈ (busMultDrawing lanes L m I).wires) :
    bmDriverSpec w.dst w.dp = some (w.src,w.sp) := by
  rcases (bm_mem_wires lanes L m I w).mp hw with rfl | rfl | rfl | rfl | ⟨i,_,rfl|rfl⟩ | ⟨_,rfl⟩ |
    ⟨i,_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> rfl

private theorem bm_driver_of_mem (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) (w : Wire BMu)
    (hw : w ∈ (busMultDrawing lanes L m I).wires) :
    (busMultDrawing lanes L m I).driver w.dst w.dp = some (w.src,w.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro v hv hd hp
  have h := bm_wire_spec lanes L m I v hv
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bm_wire_spec lanes L m I w hw))

theorem busMult_driver_repa (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).driver .repa 1 = some (.a,1) := by
  apply bm_driver_of_mem lanes L m I ⟨.a,1,.repa,1⟩; simp [busMultDrawing]
theorem busMult_driver_repb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).driver .repb 1 = some (.b,1) := by
  apply bm_driver_of_mem lanes L m I ⟨.b,1,.repb,1⟩; simp [busMultDrawing]

theorem busMult_driver_aDebus (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).driver .aDebus 1 = some (.repa,1) := by
  apply bm_driver_of_mem lanes L m I ⟨.repa,1,.aDebus,1⟩; simp [busMultDrawing]
theorem busMult_driver_bDebus (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).driver .bDebus 1 = some (.repb,1) := by
  apply bm_driver_of_mem lanes L m I ⟨.repb,1,.bDebus,1⟩; simp [busMultDrawing]
theorem busMult_driver_lane_a (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (i : ℕ) (hi : i < lanes.length) :
    (busMultDrawing lanes L m I).driver (.mult (i+1)) 1 = some (.aDebus,i+1) := by
  apply bm_driver_of_mem lanes L m I ⟨.aDebus,i+1,.mult (i+1),1⟩
  simp [busMultDrawing,List.mem_flatMap,List.mem_map,hi]
theorem busMult_driver_lane_b (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (i : ℕ) (hi : i < lanes.length) :
    (busMultDrawing lanes L m I).driver (.mult (i+1)) 2 = some (.bDebus,i+1) := by
  apply bm_driver_of_mem lanes L m I ⟨.bDebus,i+1,.mult (i+1),2⟩
  simp [busMultDrawing,List.mem_flatMap,List.mem_map,hi]
theorem busMult_driver_bussify (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (i : ℕ) (hi : i < lanes.length) :
    (busMultDrawing lanes L m I).driver .bussify (i+1) = some (.mult (i+1),1) := by
  apply bm_driver_of_mem lanes L m I ⟨.mult (i+1),1,.bussify,i+1⟩
  simp [busMultDrawing,List.mem_flatMap,List.mem_map,hi]
theorem busMult_driver_dout (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).driver .out 1 = some (.bussify,1) := by
  apply bm_driver_of_mem lanes L m I ⟨.bussify,1,.out,1⟩; simp [busMultDrawing]
theorem busMult_driver_dmisc (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).driver .dmisc 1 = some (.misci,1) := by
  apply bm_driver_of_mem lanes L true I ⟨.misci,1,.dmisc,1⟩; simp [busMultDrawing]
theorem busMult_driver_misco (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).driver .misco 1 = some (.dmisc,1) := by
  apply bm_driver_of_mem lanes L true I ⟨.dmisc,1,.misco,1⟩; simp [busMultDrawing]

/-- All drawn blocks survive the actual cleanup pass. -/
theorem busMultDrawing_clean (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).clean = busMultDrawing lanes L m I := by
  apply Netlist.clean_eq_self
  · intro vtx p hb j hj
    rcases (bm_mem_blocks lanes L m I (vtx,p)).mp hb with h | h | ⟨hm,h⟩ | h | h | h | h |
      ⟨i,hi,h⟩ | ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [busMultRep,Prim.arity] using hj
      subst j; simp [busMult_driver_repa]
    · have : j = 0 := by simpa [busMultRep,Prim.arity] using hj
      subst j; simp [busMult_driver_repb]
    · have : j = 0 := by simpa [busMultSplit,debusPrim,Prim.arity] using hj
      subst j; simp [busMult_driver_aDebus]
    · have : j = 0 := by simpa [busMultSplit,debusPrim,Prim.arity] using hj
      subst j; simp [busMult_driver_bDebus]
    · have : j = 0 ∨ j = 1 := by simp [BusMultLane.primitive,Prim.arity] at hj; omega
      rcases this with rfl | rfl <;> simp [busMult_driver_lane_a,busMult_driver_lane_b,hi]
    · subst m
      have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busMult_driver_dmisc]
    · have hj' : j < lanes.length := by simpa [bussifyPrim,Prim.arity] using hj
      simp [busMult_driver_bussify,hj']
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busMult_driver_dout]
    · subst m
      have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busMult_driver_misco]
  · intro vtx p hb
    rcases (bm_mem_blocks lanes L m I (vtx,p)).mp hb with h | h | ⟨hm,h⟩ | h | h | h | h |
      ⟨i,hi,h⟩ | ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · exact ⟨⟨.a,1,.repa,1⟩,by simp [busMultDrawing],by simp⟩
    · exact ⟨⟨.b,1,.repb,1⟩,by simp [busMultDrawing],by simp⟩
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMultDrawing,hm],by simp⟩
    · exact ⟨⟨.a,1,.repa,1⟩,by simp [busMultDrawing],by simp⟩
    · exact ⟨⟨.b,1,.repb,1⟩,by simp [busMultDrawing],by simp⟩
    · exact ⟨⟨.repa,1,.aDebus,1⟩,by simp [busMultDrawing],by simp⟩
    · exact ⟨⟨.repb,1,.bDebus,1⟩,by simp [busMultDrawing],by simp⟩
    · refine ⟨⟨.aDebus,i+1,.mult (i+1),1⟩,?_,by simp⟩
      simp [busMultDrawing,List.mem_flatMap,hi]
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMultDrawing,hm],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMultDrawing],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMultDrawing],by simp⟩
    · exact ⟨⟨.dmisc,1,.misco,1⟩,by simp [busMultDrawing,hm],by simp⟩

end Casper.Blocks
