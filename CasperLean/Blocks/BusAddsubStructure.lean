/- Structure of the generated synchronous, non-complex bus_addsub drawing. -/
import CasperLean.Blocks.BusArith
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Core.StructureLemmas
import CasperLean.Core.AddSubProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Quantization codes directly recognized by bus_addsub. -/
inductive BusAddsubQuant | truncate | roundInf deriving DecidableEq, Repr

def BusAddsubQuant.code : BusAddsubQuant → ℤ
  | .truncate => 0 | .roundInf => 1

def BusAddsubQuant.mode : BusAddsubQuant → Quant
  | .truncate => .truncate | .roundInf => .roundInf

/-- One pair of arithmetic input formats and its output/operation settings. -/
structure BusAddsubLane where
  a : BusExpandLane
  b : BusExpandLane
  outputWidth : ℕ
  outputBp : ℤ
  outputSigned : Bool
  subtract : Bool
  quant : BusAddsubQuant
  overflow : Ovf
  deriving Repr

/-- Positive widths and binary points accepted by the generated splitters. -/
def BusAddsubLane.Valid (l : BusAddsubLane) : Prop :=
  l.a.Valid ∧ l.b.Valid ∧ 0 < l.outputWidth ∧ l.outputBp ≤ l.outputWidth

def BusAddsubLane.arith (l : BusAddsubLane) : Arith :=
  if l.outputSigned then .signed else .unsigned

def BusAddsubLane.typeCode (l : BusAddsubLane) : ℤ := if l.outputSigned then 1 else 0

def BusAddsubLane.overflowCode (l : BusAddsubLane) : ℤ :=
  match l.overflow with | .wrap => 0 | .saturate => 1

def BusAddsubLane.opCode (l : BusAddsubLane) : ℤ := if l.subtract then 1 else 0

/-- Full-length explicit vectors, with non-complex, synchronous fixed-point mode. -/
def busAddsubParams (lanes : List BusAddsubLane) (L : ℕ) (misc : Bool) : BusAddsubP :=
  { opmode := lanes.map (·.opCode),
    nBitsA := lanes.map (fun l => (l.a.width : ℤ)), binPtA := lanes.map (·.a.bp),
    typeA := lanes.map (fun l => if l.a.signed then 1 else 0),
    nBitsB := lanes.map (fun l => (l.b.width : ℤ)), binPtB := lanes.map (·.b.bp),
    typeB := lanes.map (fun l => if l.b.signed then 1 else 0),
    nBitsOut := lanes.map (fun l => (l.outputWidth : ℤ)), binPtOut := lanes.map (·.outputBp),
    typeOut := lanes.map (·.typeCode), overflow := lanes.map (·.overflowCode),
    quantization := lanes.map (fun l => l.quant.code), latency := L, misc := misc,
    cmplx := false }

def busAddsubInputsA (lanes : List BusAddsubLane) : List BusExpandLane := lanes.map (·.a)
def busAddsubInputsB (lanes : List BusAddsubLane) : List BusExpandLane := lanes.map (·.b)
def busAddsubWidthsA (lanes : List BusAddsubLane) : List ℕ := busExpandWidths (busAddsubInputsA lanes)
def busAddsubWidthsB (lanes : List BusAddsubLane) : List ℕ := busExpandWidths (busAddsubInputsB lanes)
def busAddsubOutputWidths (lanes : List BusAddsubLane) : List ℕ := lanes.map (·.outputWidth)

def busAddsubDefault : BusAddsubLane := ⟨⟨0,0,false⟩,⟨0,0,false⟩,0,0,false,false,.truncate,.wrap⟩
def busAddsubAt (lanes : List BusAddsubLane) (i : ℕ) : BusAddsubLane := lanes.getD i busAddsubDefault

def BusAddsubLane.primitive (l : BusAddsubLane) (L : ℕ) : Prim :=
  .addSub l.subtract l.arith l.outputWidth l.outputBp l.quant.mode l.overflow L

def busAddsubSplit (ls : List BusExpandLane) : Prim :=
  debusPrim (ls.map (fun a => (a.width : ℤ))) (ls.map (·.bp))
    (ls.map (fun a => if a.signed then 1 else 0)) bracketNum

def busAddsubName : BA → String
  | .a => "a" | .b => "b" | .misci => "misci" | .aDebus => "a_debus"
  | .bDebus => "b_debus" | .addsub i => s!"addsub{i}" | .dmisc => "dmisc"
  | .bussify => "op_bussify" | .dout => "dout" | .misco => "misco"

/-- The explicit drawing, before the generator's cleanup pass. -/
def busAddsubDrawing (lanes : List BusAddsubLane) (L : ℕ) (misc : Bool) : Netlist BA where
  blocks := [(.a,.inport 1),(.b,.inport 2)] ++ (if misc then [(.misci,.inport 3)] else []) ++
    [(.aDebus,busAddsubSplit (busAddsubInputsA lanes)),
     (.bDebus,busAddsubSplit (busAddsubInputsB lanes))] ++
    (List.range lanes.length).map (fun i => (.addsub (i+1),(busAddsubAt lanes i).primitive L)) ++
    (if misc then [(.dmisc,.delay L false)] else []) ++
    [(.bussify,bussifyPrim lanes.length),(.dout,.outport 1)] ++
    (if misc then [(.misco,.outport 2)] else [])
  wires := [⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩] ++
    (List.range lanes.length).flatMap (fun i =>
      [⟨.aDebus,i+1,.addsub (i+1),1⟩,⟨.bDebus,i+1,.addsub (i+1),2⟩]) ++
    (if misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range lanes.length).map (fun i => ⟨.addsub (i+1),1,.bussify,i+1⟩) ++
    [⟨.bussify,1,.dout,1⟩] ++ (if misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name := busAddsubName

private theorem ba_mem_blocks (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) (v : BA × Prim) :
    v ∈ (busAddsubDrawing lanes L m).blocks ↔
      v = (.a,.inport 1) ∨ v = (.b,.inport 2) ∨ (m = true ∧ v = (.misci,.inport 3)) ∨
      v = (.aDebus,busAddsubSplit (busAddsubInputsA lanes)) ∨
      v = (.bDebus,busAddsubSplit (busAddsubInputsB lanes)) ∨
      (∃ i < lanes.length, v = (.addsub (i+1),(busAddsubAt lanes i).primitive L)) ∨
      (m = true ∧ v = (.dmisc,.delay L false)) ∨ v = (.bussify,bussifyPrim lanes.length) ∨
      v = (.dout,.outport 1) ∨ (m = true ∧ v = (.misco,.outport 2)) := by
  cases m <;> simp [busAddsubDrawing, List.mem_map, List.mem_range] <;> aesop

private theorem ba_mem_wires (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) (w : Wire BA) :
    w ∈ (busAddsubDrawing lanes L m).wires ↔
      w = ⟨.a,1,.aDebus,1⟩ ∨ w = ⟨.b,1,.bDebus,1⟩ ∨
      (∃ i < lanes.length, w = ⟨.aDebus,i+1,.addsub (i+1),1⟩ ∨
        w = ⟨.bDebus,i+1,.addsub (i+1),2⟩) ∨
      (m = true ∧ w = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < lanes.length, w = ⟨.addsub (i+1),1,.bussify,i+1⟩) ∨
      w = ⟨.bussify,1,.dout,1⟩ ∨ (m = true ∧ w = ⟨.dmisc,1,.misco,1⟩) := by
  cases m <;> simp [busAddsubDrawing, List.mem_map, List.mem_flatMap, List.mem_range] <;> aesop

private def baPrimSpec (lanes : List BusAddsubLane) (L : ℕ) : BA → Prim
  | .a => .inport 1 | .b => .inport 2 | .misci => .inport 3
  | .aDebus => busAddsubSplit (busAddsubInputsA lanes)
  | .bDebus => busAddsubSplit (busAddsubInputsB lanes)
  | .addsub i => (busAddsubAt lanes (i-1)).primitive L
  | .dmisc => .delay L false | .bussify => bussifyPrim lanes.length
  | .dout => .outport 1 | .misco => .outport 2

private theorem ba_mem_spec (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) (v : BA × Prim)
    (hv : v ∈ (busAddsubDrawing lanes L m).blocks) : v.2 = baPrimSpec lanes L v.1 := by
  rcases (ba_mem_blocks lanes L m v).mp hv with rfl | rfl | ⟨_,rfl⟩ | rfl | rfl | ⟨i,_,rfl⟩ |
    ⟨_,rfl⟩ | rfl | rfl | ⟨_,rfl⟩ <;> simp [baPrimSpec]

private theorem ba_prim_of_mem (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) (vtx : BA)
    (hb : (vtx,baPrimSpec lanes L vtx) ∈ (busAddsubDrawing lanes L m).blocks) :
    (busAddsubDrawing lanes L m).prim vtx = some (baPrimSpec lanes L vtx) := by
  apply Netlist.prim_of_unique _ _ _ hb
  intro v hv he
  rw [ba_mem_spec lanes L m v hv, he]

theorem busAddsub_prim_a (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).prim .a = some (.inport 1) := by
  apply ba_prim_of_mem; simp [busAddsubDrawing,baPrimSpec]
theorem busAddsub_prim_b (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).prim .b = some (.inport 2) := by
  apply ba_prim_of_mem; simp [busAddsubDrawing,baPrimSpec]
theorem busAddsub_prim_aDebus (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).prim .aDebus = some (busAddsubSplit (busAddsubInputsA lanes)) := by
  apply ba_prim_of_mem; simp [busAddsubDrawing,baPrimSpec]
theorem busAddsub_prim_bDebus (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).prim .bDebus = some (busAddsubSplit (busAddsubInputsB lanes)) := by
  apply ba_prim_of_mem; simp [busAddsubDrawing,baPrimSpec]
theorem busAddsub_prim_lane (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) (i : ℕ)
    (hi : i < lanes.length) :
    (busAddsubDrawing lanes L m).prim (.addsub (i+1)) = some ((lanes[i]'hi).primitive L) := by
  have h := ba_prim_of_mem lanes L m (.addsub (i+1))
  have hm : (.addsub (i+1),baPrimSpec lanes L (.addsub (i+1))) ∈
      (busAddsubDrawing lanes L m).blocks := by
    apply (ba_mem_blocks lanes L m _).mpr
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,by simp [baPrimSpec]⟩)))))
  simpa [baPrimSpec,busAddsubAt,List.getElem?_eq_getElem hi] using h hm

theorem busAddsub_prim_bussify (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).prim .bussify = some (bussifyPrim lanes.length) := by
  apply ba_prim_of_mem; simp [busAddsubDrawing,baPrimSpec]
theorem busAddsub_prim_dout (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).prim .dout = some (.outport 1) := by
  apply ba_prim_of_mem; simp [busAddsubDrawing,baPrimSpec]
theorem busAddsub_prim_misci (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).prim .misci = some (.inport 3) := by
  apply ba_prim_of_mem; simp [busAddsubDrawing,baPrimSpec]
theorem busAddsub_prim_dmisc (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).prim .dmisc = some (.delay L false) := by
  apply ba_prim_of_mem; simp [busAddsubDrawing,baPrimSpec]
theorem busAddsub_prim_misco (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).prim .misco = some (.outport 2) := by
  apply ba_prim_of_mem; simp [busAddsubDrawing,baPrimSpec]

private def baDriverSpec : BA → ℕ → Option (BA × ℕ)
  | .aDebus, _ => some (.a,1) | .bDebus, _ => some (.b,1)
  | .addsub k, j => if j = 1 then some (.aDebus,k) else some (.bDebus,k)
  | .dmisc, _ => some (.misci,1) | .bussify, p => some (.addsub p,1)
  | .dout, _ => some (.bussify,1) | .misco, _ => some (.dmisc,1) | _, _ => none

private theorem ba_wire_spec (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) (w : Wire BA)
    (hw : w ∈ (busAddsubDrawing lanes L m).wires) :
    baDriverSpec w.dst w.dp = some (w.src,w.sp) := by
  rcases (ba_mem_wires lanes L m w).mp hw with rfl | rfl | ⟨i,_,rfl|rfl⟩ | ⟨_,rfl⟩ |
    ⟨i,_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> rfl

private theorem ba_driver_of_mem (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) (w : Wire BA)
    (hw : w ∈ (busAddsubDrawing lanes L m).wires) :
    (busAddsubDrawing lanes L m).driver w.dst w.dp = some (w.src,w.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro v hv hd hp
  have h := ba_wire_spec lanes L m v hv
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (ba_wire_spec lanes L m w hw))

theorem busAddsub_driver_aDebus (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).driver .aDebus 1 = some (.a,1) := by
  apply ba_driver_of_mem lanes L m ⟨.a,1,.aDebus,1⟩; simp [busAddsubDrawing]
theorem busAddsub_driver_bDebus (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).driver .bDebus 1 = some (.b,1) := by
  apply ba_driver_of_mem lanes L m ⟨.b,1,.bDebus,1⟩; simp [busAddsubDrawing]
theorem busAddsub_driver_lane_a (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busAddsubDrawing lanes L m).driver (.addsub (i+1)) 1 = some (.aDebus,i+1) := by
  apply ba_driver_of_mem lanes L m ⟨.aDebus,i+1,.addsub (i+1),1⟩
  exact (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,Or.inl rfl⟩)))
theorem busAddsub_driver_lane_b (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busAddsubDrawing lanes L m).driver (.addsub (i+1)) 2 = some (.bDebus,i+1) := by
  apply ba_driver_of_mem lanes L m ⟨.bDebus,i+1,.addsub (i+1),2⟩
  exact (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,Or.inr rfl⟩)))
theorem busAddsub_driver_bussify (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busAddsubDrawing lanes L m).driver .bussify (i+1) = some (.addsub (i+1),1) := by
  apply ba_driver_of_mem lanes L m ⟨.addsub (i+1),1,.bussify,i+1⟩
  exact (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩)))))
theorem busAddsub_driver_dout (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).driver .dout 1 = some (.bussify,1) := by
  apply ba_driver_of_mem lanes L m ⟨.bussify,1,.dout,1⟩; simp [busAddsubDrawing]
theorem busAddsub_driver_dmisc (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).driver .dmisc 1 = some (.misci,1) := by
  apply ba_driver_of_mem lanes L true ⟨.misci,1,.dmisc,1⟩; simp [busAddsubDrawing]
theorem busAddsub_driver_misco (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).driver .misco 1 = some (.dmisc,1) := by
  apply ba_driver_of_mem lanes L true ⟨.dmisc,1,.misco,1⟩; simp [busAddsubDrawing]

/-- All drawn blocks survive the actual cleanup pass. -/
theorem busAddsubDrawing_clean (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).clean = busAddsubDrawing lanes L m := by
  apply Netlist.clean_eq_self
  · intro vtx p hb j hj
    rcases (ba_mem_blocks lanes L m (vtx,p)).mp hb with h | h | ⟨hm,h⟩ | h | h |
      ⟨i,hi,h⟩ | ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [busAddsubSplit,debusPrim,Prim.arity] using hj
      subst j; simp [busAddsub_driver_aDebus]
    · have : j = 0 := by simpa [busAddsubSplit,debusPrim,Prim.arity] using hj
      subst j; simp [busAddsub_driver_bDebus]
    · have : j = 0 ∨ j = 1 := by simp [BusAddsubLane.primitive,Prim.arity] at hj; omega
      rcases this with rfl | rfl <;> simp [busAddsub_driver_lane_a,busAddsub_driver_lane_b,hi]
    · subst m
      have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busAddsub_driver_dmisc]
    · have hj' : j < lanes.length := by simpa [bussifyPrim,Prim.arity] using hj
      simp [busAddsub_driver_bussify, hj']
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busAddsub_driver_dout]
    · subst m
      have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busAddsub_driver_misco]
  · intro vtx p hb
    rcases (ba_mem_blocks lanes L m (vtx,p)).mp hb with h | h | ⟨hm,h⟩ | h | h |
      ⟨i,hi,h⟩ | ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · exact ⟨⟨.a,1,.aDebus,1⟩, (ba_mem_wires lanes L m _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨⟨.b,1,.bDebus,1⟩, (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨⟨.misci,1,.dmisc,1⟩,
        (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm,rfl⟩)))), by simp⟩
    · exact ⟨⟨.a,1,.aDebus,1⟩, (ba_mem_wires lanes L m _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨⟨.b,1,.bDebus,1⟩, (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨⟨.aDebus,i+1,.addsub (i+1),1⟩,
        (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,Or.inl rfl⟩))), by simp⟩
    · exact ⟨⟨.misci,1,.dmisc,1⟩,
        (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm,rfl⟩)))), by simp⟩
    · exact ⟨⟨.bussify,1,.dout,1⟩,
        (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by simp⟩
    · exact ⟨⟨.bussify,1,.dout,1⟩,
        (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by simp⟩
    · exact ⟨⟨.dmisc,1,.misco,1⟩,
        (ba_mem_wires lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm,rfl⟩)))))), by simp⟩

end Casper.Blocks
