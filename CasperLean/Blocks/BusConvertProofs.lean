/- Actual generated, non-complex arithmetic `bus_convert` without overflow flags. -/
import CasperLean.Blocks.BusConvert
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.LibraryLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Core.FixedProofs
import CasperLean.Blocks.BusParamLemmas

namespace Casper.Blocks

open Casper.HW Casper.Fixed

/-- The three quantization codes accepted directly by `bus_convert_init`. -/
inductive BusConvertQuant | truncate | roundInf | roundEven
  deriving DecidableEq, Repr

def BusConvertQuant.code : BusConvertQuant → ℤ
  | .truncate => 0 | .roundInf => 1 | .roundEven => 2

def BusConvertQuant.mode : BusConvertQuant → Quant
  | .truncate => .truncate | .roundInf => .roundInf | .roundEven => .roundEven

/-- One arithmetic lane, including the validated output-type setting. The
actual generated converter always uses signed output regardless of that setting. -/
structure BusConvertLane where
  input : BusExpandLane
  outputWidth : ℕ
  outputBp : ℤ
  outputSigned : Bool
  quant : BusConvertQuant
  overflow : Ovf
  deriving Repr

/-- Legal positive-width arithmetic formats. -/
def BusConvertLane.Valid (l : BusConvertLane) : Prop :=
  l.input.Valid ∧ 0 < l.outputWidth ∧ l.outputBp ≤ l.outputWidth

def BusConvertLane.overflowCode (l : BusConvertLane) : ℤ :=
  match l.overflow with | .wrap => 0 | .saturate => 1

def BusConvertLane.outputTypeCode (l : BusConvertLane) : ℤ := if l.outputSigned then 1 else 0

/-- Full-length parameter vectors: non-complex, no overflow-flag port. -/
def busConvertParams (lanes : List BusConvertLane) (latency : ℕ) (misc : Bool) : BusConvertP :=
  { nBitsIn := lanes.map (fun l => (l.input.width : ℤ)),
    binPtIn := lanes.map (fun l => l.input.bp),
    typeIn := lanes.map (fun l => if l.input.signed then 1 else 0),
    cmplx := false,
    nBitsOut := lanes.map (fun l => (l.outputWidth : ℤ)),
    binPtOut := lanes.map (fun l => l.outputBp),
    typeOut := lanes.map BusConvertLane.outputTypeCode,
    overflow := lanes.map BusConvertLane.overflowCode,
    quantization := lanes.map (fun l => l.quant.code),
    latency := latency, misc := misc, of := false }

/-- Input lanes in MSB-first order. -/
def busConvertInputs (lanes : List BusConvertLane) : List BusExpandLane := lanes.map (·.input)

/-- Aggregate input field widths. -/
def busConvertInputWidths (lanes : List BusConvertLane) : List ℕ :=
  busExpandWidths (busConvertInputs lanes)

/-- Aggregate output field widths. -/
def busConvertOutputWidths (lanes : List BusConvertLane) : List ℕ := lanes.map (·.outputWidth)

/-- Raw output bits for a single lane at a given input word. -/
def busConvertLaneWord (lanes : List BusConvertLane) (i : ℕ) (x : ℕ) : ℕ :=
  let l := lanes.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
  toBits l.outputWidth (fit l.overflow true l.outputWidth
    (requant l.quant.mode (ofBits l.input.signed l.input.width
      (field (busConvertInputWidths lanes) x i)) l.input.bp l.outputBp))

/-- Signed fixed-point type declared by each generated converter. -/
def BusConvertLane.outputTy (l : BusConvertLane) : Ty :=
  {w := l.outputWidth, arith := .signed, bp := l.outputBp}

/-- The actual per-lane output stream, including the converter's zero startup. -/
def busConvertLaneValue (lanes : List BusConvertLane) (latency : ℕ)
    (x : ℕ → ℕ) (t i : ℕ) : TV :=
  let l := lanes.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
  ⟨l.outputTy, delayed latency 0 (fun t => busConvertLaneWord lanes i (x t)) t⟩

/-- The packed output produced by the generated bus-create library. -/
def busConvertOutput (lanes : List BusConvertLane) (latency : ℕ)
    (x : ℕ → ℕ) (t : ℕ) : TV :=
  let vs := (List.range lanes.length).map (fun i => busConvertLaneValue lanes latency x t i)
  ⟨{w := (vs.map (·.ty.w)).sum}, Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩

private theorem bvcLane_get (lanes : List BusConvertLane) (i : ℕ) (hi : i < lanes.length) :
    lanes.getD i ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩ = lanes[i] := by
  simp [List.getElem?_eq_getElem hi]

private theorem bvcInput_get (lanes : List BusConvertLane) (i : ℕ) (hi : i < lanes.length) :
    (busConvertInputs lanes)[i]'(by simpa [busConvertInputs] using hi) = lanes[i].input := by
  simp [busConvertInputs]

/-- Exact primitive semantics of one drawn Xilinx Convert. -/
private theorem bvc_convert_comb (lanes : List BusConvertLane) (i : ℕ) (hi : i < lanes.length)
    (x : ℕ) (latency : ℕ) :
    (Prim.xconvert .signed (lanes[i]'hi).outputWidth (lanes[i]'hi).outputBp
      (lanes[i]'hi).quant.mode (lanes[i]'hi).overflow latency).evalComb
      [⟨(lanes[i]'hi).input.ty, field (busConvertInputWidths lanes) x i⟩] =
    some ⟨(lanes[i]'hi).outputTy, busConvertLaneWord lanes i x⟩ := by
  cases hs : (lanes[i]'hi).input.signed <;>
    simp [Prim.evalComb, BusExpandLane.ty, BusConvertLane.outputTy, busConvertLaneWord,
      List.getElem?_eq_getElem hi, TV.val, hs]

private def bvcDefault : BusConvertLane := ⟨⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
private def bvcAt (lanes : List BusConvertLane) (i : ℕ) : BusConvertLane := lanes.getD i bvcDefault

private def bvcName : BV → String
  | .din => "din" | .misci => "misci" | .debus => "debus" | .conv i => s!"conv{i}"
  | .dmisc => "dmisc" | .bussify => "bussify" | .ofBussify => "of_bussify" | .dout => "dout"
  | .overflow => "overflow" | .misco => "misco"

private def bvcExpand (lanes : List BusConvertLane) : Prim :=
  let nbi := lanes.map (fun l => (l.input.width : ℤ))
  let bpi := lanes.map (fun l => l.input.bp)
  let tyi := lanes.map (fun l => if l.input.signed then (1 : ℤ) else 0)
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"), ("outputWidth", mat2str nbi),
     ("outputBinaryPt", mat2str bpi), ("outputArithmeticType", mat2str tyi)]
    1 lanes.length (Netlist.sem 64 (busExpand ⟨false,0,nbi,bpi,tyi⟩))

private def bvcCreate (lanes : List BusConvertLane) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString lanes.length)]
    lanes.length 1 (Netlist.sem 64 (busCreate lanes.length))

private def bvcConvert (l : BusConvertLane) (latency : ℕ) : Prim :=
  .xconvert .signed l.outputWidth l.outputBp l.quant.mode l.overflow latency

/-- Explicit no-overflow-flag drawing, including optional delayed misc path. -/
def busConvertDrawing (lanes : List BusConvertLane) (latency : ℕ) (misc : Bool) : Netlist BV where
  blocks := [(.din,.inport 1)] ++ (if misc then [(.misci,.inport 2)] else []) ++
    [(.debus,bvcExpand lanes)] ++
    (List.range lanes.length).map (fun i => (.conv (i+1), bvcConvert (bvcAt lanes i) latency)) ++
    (if misc then [(.dmisc,.delay latency true)] else []) ++
    [(.bussify,bvcCreate lanes),(.dout,.outport 1)] ++
    (if misc then [(.misco,.outport 2)] else [])
  wires := [⟨.din,1,.debus,1⟩] ++
    (List.range lanes.length).map (fun i => ⟨.debus,i+1,.conv (i+1),1⟩) ++
    (if misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range lanes.length).map (fun i => ⟨.conv (i+1),1,.bussify,i+1⟩) ++
    [⟨.bussify,1,.dout,1⟩] ++ (if misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name := bvcName

private theorem bvc_blocks_mem (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (v : BV × Prim) :
    v ∈ (busConvertDrawing lanes L m).blocks ↔
      v = (.din,.inport 1) ∨ (m = true ∧ v = (.misci,.inport 2)) ∨
      v = (.debus,bvcExpand lanes) ∨
      (∃ i < lanes.length, v = (.conv (i+1), bvcConvert (bvcAt lanes i) L)) ∨
      (m = true ∧ v = (.dmisc,.delay L true)) ∨ v = (.bussify,bvcCreate lanes) ∨
      v = (.dout,.outport 1) ∨ (m = true ∧ v = (.misco,.outport 2)) := by
  cases m <;> simp [busConvertDrawing, List.mem_map, List.mem_range] <;> aesop

private theorem bvc_wires_mem (lanes : List BusConvertLane) (L : ℕ) (m : Bool) (w : Wire BV) :
    w ∈ (busConvertDrawing lanes L m).wires ↔
      w = ⟨.din,1,.debus,1⟩ ∨
      (∃ i < lanes.length, w = ⟨.debus,i+1,.conv (i+1),1⟩) ∨
      (m = true ∧ w = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < lanes.length, w = ⟨.conv (i+1),1,.bussify,i+1⟩) ∨
      w = ⟨.bussify,1,.dout,1⟩ ∨ (m = true ∧ w = ⟨.dmisc,1,.misco,1⟩) := by
  cases m <;> simp [busConvertDrawing, List.mem_map, List.mem_range] <;> aesop

private theorem bvcPrim_din (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertDrawing lanes L m).prim .din = some (.inport 1) := by
  cases m <;> simp [busConvertDrawing, Netlist.prim]

private theorem bvcPrim_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertDrawing lanes L m).prim .debus = some (bvcExpand lanes) := by
  cases m <;> simp [busConvertDrawing, Netlist.prim]

private theorem bvcPrim_bussify (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertDrawing lanes L m).prim .bussify = some (bvcCreate lanes) := by
  have hf : (List.range lanes.length).find? (fun _ => false) = none := by
    apply List.find?_eq_none.mpr; simp
  cases m <;> simp [busConvertDrawing, Netlist.prim, hf]

private theorem bvcPrim_dout (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertDrawing lanes L m).prim .dout = some (.outport 1) := by
  have hf : (List.range lanes.length).find? (fun _ => false) = none := by
    apply List.find?_eq_none.mpr; simp
  cases m <;> simp [busConvertDrawing, Netlist.prim, hf]

private theorem bvcPrim_conv (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertDrawing lanes L m).prim (.conv (i+1)) = some (bvcConvert (bvcAt lanes i) L) := by
  apply Netlist.prim_of_unique
  · exact (bvc_blocks_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
  · intro v hv heq
    rcases (bvc_blocks_mem lanes L m v).mp hv with h | ⟨hm,h⟩ | h | ⟨j,hj,h⟩ |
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

private theorem bvcDriver_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertDrawing lanes L m).driver .debus 1 = some (.din,1) := by
  simp [busConvertDrawing, Netlist.driver]

private theorem bvcDriver_conv (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertDrawing lanes L m).driver (.conv (i+1)) 1 = some (.debus,i+1) := by
  apply Netlist.driver_of_unique
  · exact (bvc_wires_mem lanes L m _).mpr (Or.inr (Or.inl ⟨i,hi,rfl⟩))
  · intro w hw hdst hdp
    rcases (bvc_wires_mem lanes L m w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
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

private theorem bvcDriver_bussify (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busConvertDrawing lanes L m).driver .bussify (i+1) = some (.conv (i+1),1) := by
  apply Netlist.driver_of_unique
  · exact (bvc_wires_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
  · intro w hw hdst hdp
    rcases (bvc_wires_mem lanes L m w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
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

private theorem bvcDriver_dout (lanes : List BusConvertLane) (L : ℕ) (m : Bool) :
    (busConvertDrawing lanes L m).driver .dout 1 = some (.bussify,1) := by
  apply Netlist.driver_of_unique
  · exact (bvc_wires_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · intro w hw hdst hdp
    rcases (bvc_wires_mem lanes L m w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
      ⟨j,hj,h⟩ | h | ⟨hm,h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; rfl
    · cases h; cases hdst

private theorem bvcPrim_misci (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertDrawing lanes L true).prim .misci = some (.inport 2) := by
  simp [busConvertDrawing, Netlist.prim]
private theorem bvcPrim_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertDrawing lanes L true).prim .dmisc = some (.delay L true) := by
  have hf : (List.range lanes.length).find? (fun _ => false) = none := by
    apply List.find?_eq_none.mpr; simp
  simp [busConvertDrawing, Netlist.prim, hf]
private theorem bvcPrim_misco (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertDrawing lanes L true).prim .misco = some (.outport 2) := by
  have hf : (List.range lanes.length).find? (fun _ => false) = none := by
    apply List.find?_eq_none.mpr; simp
  simp [busConvertDrawing, Netlist.prim, hf]

private theorem bvcDriver_dmisc (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertDrawing lanes L true).driver .dmisc 1 = some (.misci,1) := by
  apply Netlist.driver_of_unique
  · exact (bvc_wires_mem lanes L true _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  · intro w hw hdst hdp
    rcases (bvc_wires_mem lanes L true w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
      ⟨j,hj,h⟩ | h | ⟨hm,h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; rfl
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst

private theorem bvcDriver_misco (lanes : List BusConvertLane) (L : ℕ) :
    (busConvertDrawing lanes L true).driver .misco 1 = some (.dmisc,1) := by
  apply Netlist.driver_of_unique
  · exact (bvc_wires_mem lanes L true _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))
  · intro w hw hdst hdp
    rcases (bvc_wires_mem lanes L true w).mp hw with h | ⟨j,hj,h⟩ | ⟨hm,h⟩ |
      ⟨j,hj,h⟩ | h | ⟨hm,h⟩
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; cases hdst
    · cases h; rfl

/-- Every node of the nonempty generated drawing is driven and connected. -/
theorem busConvertDrawing_clean (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) : (busConvertDrawing lanes L m).clean = busConvertDrawing lanes L m := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    rcases (bvc_blocks_mem lanes L m (b,p)).mp hb with h | ⟨hm,h⟩ | h | ⟨i,hi,h⟩ |
      ⟨hm,h⟩ | h | h | ⟨hm,h⟩
    · cases h; simp [Prim.arity] at hj
    · cases h; simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simp [bvcExpand, Prim.arity] at hj; omega
      subst j
      simp [bvcDriver_debus]
    · cases h
      have hj0 : j = 0 := by simp [bvcConvert, Prim.arity] at hj; omega
      subst j
      simp [bvcDriver_conv lanes L m i hi]
    · cases h; subst m
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [bvcDriver_dmisc]
    · cases h
      have hj' : j < lanes.length := by simpa [bvcCreate, Prim.arity] using hj
      simp [bvcDriver_bussify lanes L m j hj']
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [bvcDriver_dout]
    · cases h; subst m
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [bvcDriver_misco]
  · intro b p hb
    rcases (bvc_blocks_mem lanes L m (b,p)).mp hb with h | ⟨hm,h⟩ | h | ⟨i,hi,h⟩ |
      ⟨hm,h⟩ | h | h | ⟨hm,h⟩
    · cases h
      exact ⟨⟨.din,1,.debus,1⟩, (bvc_wires_mem lanes L m _).mpr (Or.inl rfl), Or.inl rfl⟩
    · cases h
      exact ⟨⟨.misci,1,.dmisc,1⟩,
        (bvc_wires_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inl ⟨hm,rfl⟩))), Or.inl rfl⟩
    · cases h
      exact ⟨⟨.din,1,.debus,1⟩, (bvc_wires_mem lanes L m _).mpr (Or.inl rfl), Or.inr rfl⟩
    · cases h
      exact ⟨⟨.debus,i+1,.conv (i+1),1⟩,
        (bvc_wires_mem lanes L m _).mpr (Or.inr (Or.inl ⟨i,hi,rfl⟩)), Or.inr rfl⟩
    · cases h
      exact ⟨⟨.misci,1,.dmisc,1⟩,
        (bvc_wires_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inl ⟨hm,rfl⟩))), Or.inr rfl⟩
    · cases h
      exact ⟨⟨.conv 1,1,.bussify,1⟩,
        (bvc_wires_mem lanes L m _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,hn,by simp⟩)))), Or.inr rfl⟩
    · cases h
      exact ⟨⟨.bussify,1,.dout,1⟩,
        (bvc_wires_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), Or.inr rfl⟩
    · cases h
      exact ⟨⟨.dmisc,1,.misco,1⟩,
        (bvc_wires_mem lanes L m _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm,rfl⟩))))), Or.inr rfl⟩

private def bvcVectors (lanes : List BusConvertLane) : List (List ℤ) :=
  [lanes.map (fun l => (l.input.width : ℤ)), lanes.map (fun l => l.input.bp),
   lanes.map (fun l => if l.input.signed then 1 else 0),
   lanes.map (fun l => (l.outputWidth : ℤ)), lanes.map (fun l => l.outputBp),
   lanes.map BusConvertLane.outputTypeCode, lanes.map BusConvertLane.overflowCode,
   lanes.map (fun l => l.quant.code)]

/-- Full-length, nonempty arithmetic vectors expand without replication or
complex duplication. -/
theorem busConvertParams_expand (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) : (busConvertParams lanes L m).expand = .ok (bvcVectors lanes) := by
  have he : lanes ≠ [] := by intro h; simp [h] at hn
  have hr (f : BusConvertLane → ℤ) : repTo (lanes.map f) lanes.length = .ok (lanes.map f) :=
    repTo_of_length _ _ hn (by simp)
  simp [BusConvertP.expand, busConvertParams, bvcVectors, he, compCount_three, compCount_five]
  change (do
    let a ← repTo (lanes.map (fun (l : BusConvertLane) => (l.input.width : ℤ))) lanes.length
    let b ← repTo (lanes.map (fun (l : BusConvertLane) => l.input.bp)) lanes.length
    let c ← repTo (lanes.map (fun (l : BusConvertLane) => if l.input.signed then 1 else 0)) lanes.length
    let d ← repTo (lanes.map (fun (l : BusConvertLane) => (l.outputWidth : ℤ))) lanes.length
    let e ← repTo (lanes.map (fun (l : BusConvertLane) => l.outputBp)) lanes.length
    let f ← repTo (lanes.map BusConvertLane.outputTypeCode) lanes.length
    let g ← repTo (lanes.map BusConvertLane.overflowCode) lanes.length
    let h ← repTo (lanes.map (fun (l : BusConvertLane) => l.quant.code)) lanes.length
    pure [a,b,c,d,e,f,g,h]) = _
  simp only [hr]
  rfl

private abbrev BVCState := List (BV × Prim) × List (Wire BV) × Option Quant

/-- The init script's per-lane loop after expanding the explicit vectors. -/
private def bvcStep (lanes : List BusConvertLane) (L : ℕ) (i : ℕ) (s : BVCState) :
    Except String (ForInStep BVCState) := do
  let mut blocks := s.1
  let mut wires := s.2.1
  let mut quant := s.2.2
  let t := (lanes.map BusConvertLane.outputTypeCode).getD i 0
  if t ≠ 0 ∧ t ≠ 1 then throw "bus_convert_init: unknown arithmetic type"
  match (lanes.map (fun l => l.quant.code)).getD i 0 with
  | 0 => quant := some .truncate
  | 1 => quant := some .roundInf
  | 2 => quant := some .roundEven
  | _ => pure ()
  let some q := quant | throw "Unrecognized function or variable 'quant'"
  let o ← match (lanes.map BusConvertLane.overflowCode).getD i 0 with
    | 0 => pure Ovf.wrap | 1 => pure Ovf.saturate
    | 2 => throw "Flag as error: not modelled"
    | _ => throw "Unrecognized function or variable 'oflow'"
  let bo := (lanes.map (fun l => (l.outputWidth : ℤ))).getD i 0
  let po := (lanes.map (fun l => l.outputBp)).getD i 0
  blocks := blocks ++ [(.conv (i+1), .xconvert .signed bo.toNat po q o L)]
  wires := wires ++ [⟨.debus,i+1,.conv (i+1),1⟩]
  return .yield (blocks,wires,quant)

private def bvcDrawStep (lanes : List BusConvertLane) (L : ℕ) (i : ℕ) (s : BVCState) : BVCState :=
  (s.1 ++ [(.conv (i+1), bvcConvert (bvcAt lanes i) L)],
   s.2.1 ++ [⟨.debus,i+1,.conv (i+1),1⟩], some (bvcAt lanes i).quant.mode)

private theorem bvcStep_ok (lanes : List BusConvertLane) (L i : ℕ) (hi : i < lanes.length)
    (s : BVCState) : bvcStep lanes L i s = .ok (.yield (bvcDrawStep lanes L i s)) := by
  cases hq : (lanes[i]'hi).quant <;> cases ho : (lanes[i]'hi).overflow <;>
    cases ht : (lanes[i]'hi).outputSigned <;>
    simp [bvcStep, bvcDrawStep, bvcAt, bvcDefault, bvcConvert, BusConvertLane.outputTypeCode,
      BusConvertLane.overflowCode, BusConvertQuant.code, BusConvertQuant.mode,
      List.getElem?_map, List.getElem?_eq_getElem hi, hq, ho, ht] <;> rfl

private theorem bvcForIn_congr {α β : Type} (l : List α)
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

private theorem bvcFold_components (lanes : List BusConvertLane) (L : ℕ) (is : List ℕ)
    (bs : List (BV × Prim)) (ws : List (Wire BV)) (q : Option Quant) :
    let s := is.foldl (fun s i => bvcDrawStep lanes L i s) (bs,ws,q)
    s.1 = bs ++ is.map (fun i => (.conv (i+1), bvcConvert (bvcAt lanes i) L)) ∧
    s.2.1 = ws ++ is.map (fun i => ⟨.debus,i+1,.conv (i+1),1⟩) := by
  induction is generalizing bs ws q with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons, bvcDrawStep]
    obtain ⟨h1,h2⟩ := ih (bs ++ [(.conv (i+1), bvcConvert (bvcAt lanes i) L)])
      (ws ++ [⟨.debus,i+1,.conv (i+1),1⟩]) (some (bvcAt lanes i).quant.mode)
    constructor
    · calc
        _ = (bs ++ [(.conv (i+1), bvcConvert (bvcAt lanes i) L)]) ++
          is.map (fun i => (.conv (i+1), bvcConvert (bvcAt lanes i) L)) := h1
        _ = _ := by simp [List.append_assoc]
    · calc
        _ = (ws ++ [⟨.debus,i+1,.conv (i+1),1⟩]) ++
          is.map (fun i => ⟨.debus,i+1,.conv (i+1),1⟩) := h2
        _ = _ := by simp [List.append_assoc]

private theorem bvcForIn_components (lanes : List BusConvertLane) (L : ℕ)
    (bs : List (BV × Prim)) (ws : List (Wire BV)) (q : Option Quant) :
    ∃ q', forIn (List.range lanes.length) (bs,ws,q) (bvcStep lanes L) =
      .ok (bs ++ (List.range lanes.length).map (fun i => (.conv (i+1), bvcConvert (bvcAt lanes i) L)),
        ws ++ (List.range lanes.length).map (fun i => ⟨.debus,i+1,.conv (i+1),1⟩), q') := by
  rw [bvcForIn_congr _ _ (fun i s => pure (.yield (bvcDrawStep lanes L i s))) _
    (by intro i hi s; exact bvcStep_ok lanes L i (List.mem_range.mp hi) s)]
  rw [List.forIn_pure_yield_eq_foldl]
  let s := (List.range lanes.length).foldl (fun s i => bvcDrawStep lanes L i s) (bs,ws,q)
  have hs := bvcFold_components lanes L (List.range lanes.length) bs ws q
  change s.1 = _ ∧ s.2.1 = _ at hs
  refine ⟨s.2.2, ?_⟩
  change Except.ok s = .ok (bs ++ _, ws ++ _, s.2.2)
  apply congrArg Except.ok
  exact Prod.ext hs.1 (Prod.ext hs.2 rfl)


theorem busConvert_eq_clean (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) :
    busConvert (busConvertParams lanes L m) = .ok (busConvertDrawing lanes L m).clean := by
  unfold busConvert
  rw [busConvertParams_expand lanes L m hn]
  dsimp [bvcVectors, busConvertParams]
  cases m <;> simp only [Bind.bind, Except.bind, List.length_map, Bool.false_eq_true, ↓reduceIte]
  case false =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.din,.inport 1),(.debus,bvcExpand lanes)], [⟨.din,1,.debus,1⟩], none) : BVCState)
        (bvcStep lanes L)
      _) = _
    obtain ⟨q,hq⟩ := bvcForIn_components lanes L
      [(.din,.inport 1),(.debus,bvcExpand lanes)] [⟨.din,1,.debus,1⟩] none
    rw [hq]
    simp [busConvertDrawing, bvcCreate, List.append_assoc]
    rfl
  case true =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.din,.inport 1),(.misci,.inport 2),(.debus,bvcExpand lanes)], [⟨.din,1,.debus,1⟩], none) : BVCState)
        (bvcStep lanes L)
      _) = _
    obtain ⟨q,hq⟩ := bvcForIn_components lanes L
      [(.din,.inport 1),(.misci,.inport 2),(.debus,bvcExpand lanes)] [⟨.din,1,.debus,1⟩] none
    rw [hq]
    simp [busConvertDrawing, bvcCreate, List.append_assoc]
    rfl


/-- The actual generator returns the explicit drawing for every nonempty list. -/
theorem busConvert_generate (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) :
    busConvert (busConvertParams lanes L m) = .ok (busConvertDrawing lanes L m) := by
  rw [busConvert_eq_clean lanes L m hn, busConvertDrawing_clean lanes L m hn]

private theorem bvcInput_valid (lanes : List BusConvertLane)
    (hv : ∀ l ∈ lanes, l.Valid) : ∀ a ∈ busConvertInputs lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact (hv l hl).1

private theorem bvcExpand_params (lanes : List BusConvertLane) :
    (⟨false,0,lanes.map (fun l => (l.input.width : ℤ)), lanes.map (fun l => l.input.bp),
      lanes.map (fun l => if l.input.signed then (1 : ℤ) else 0)⟩ : BusExpandP) =
      busExpandParams (busConvertInputs lanes) := by
  simp [busExpandParams, busConvertInputs, List.map_map, Function.comp_def]

private theorem bvcEval_debus (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (i : ℕ) (hi : i < lanes.length) (g t : ℕ) :
    (busConvertDrawing lanes L m).eval inp (g+2) t .debus (i+1) =
      some ⟨(lanes[i]'hi).input.ty, field (busConvertInputWidths lanes) (x t) i⟩ := by
  apply (busConvertDrawing lanes L m).eval_lib_unary_value inp
    (bvcPrim_debus lanes L m) (bvcDriver_debus lanes L m) (g+1) t (i+1) ⟨ty,x t⟩ _
  · rw [(busConvertDrawing lanes L m).eval_inport inp (bvcPrim_din lanes L m)]
    exact hx t
  · intro ins hsrc
    have hni : 0 < (busConvertInputs lanes).length := by simpa [busConvertInputs] using hn
    have hii : i < (busConvertInputs lanes).length := by simpa [busConvertInputs] using hi
    have h := busExpand_sem_value (busConvertInputs lanes) hni (bvcInput_valid lanes hv)
      i 64 t t hii (Nat.le_refl t) ins ⟨ty,x t⟩ (by simpa [busConvertInputWidths] using hty) hsrc
    change ((Netlist.sem 64 (busExpand
      ⟨false,0,lanes.map (fun l => (l.input.width : ℤ)), lanes.map (fun l => l.input.bp),
       lanes.map (fun l => if l.input.signed then (1 : ℤ) else 0)⟩) ins t)[i]?.bind
       (·[t]?)).getD none = _
    rw [bvcExpand_params]
    simpa [busConvertInputWidths, bvcInput_get lanes i hi] using h

private theorem bvcInputs_conv (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (i : ℕ) (hi : i < lanes.length) (g t : ℕ) :
    (busConvertDrawing lanes L m).inputsAll inp (g+2) (.conv (i+1)) 1 t =
      some [⟨(lanes[i]'hi).input.ty, field (busConvertInputWidths lanes) (x t) i⟩] := by
  simp [Netlist.inputsAll, bvcDriver_conv lanes L m i hi,
    bvcEval_debus lanes L m hn hv inp ty x hty hx i hi g t]

private theorem bvcEval_conv (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (i : ℕ) (hi : i < lanes.length) (g t : ℕ) :
    (busConvertDrawing lanes L m).eval inp (g+3) t (.conv (i+1)) 1 =
      some (busConvertLaneValue lanes L x t i) := by
  have hp : (busConvertDrawing lanes L m).prim (.conv (i+1)) = some
      (.xconvert .signed (lanes[i]'hi).outputWidth (lanes[i]'hi).outputBp
        (lanes[i]'hi).quant.mode (lanes[i]'hi).overflow L) := by
    simpa [bvcAt, bvcDefault, bvcConvert, List.getElem?_eq_getElem hi] using bvcPrim_conv lanes L m i hi
  rw [(busConvertDrawing lanes L m).eval_comb inp hp rfl rfl (by intro n h; cases h)]
  simp only [Prim.arity, Prim.latency, bvcInputs_conv lanes L m hn hv inp ty x hty hx i hi g,
    Option.bind_some, bvc_convert_comb lanes i hi]
  by_cases hL : L = 0
  · simp [busConvertLaneValue, List.getElem?_eq_getElem hi, delayed, hL]
  · by_cases ht : L ≤ t
    · simp [busConvertLaneValue, List.getElem?_eq_getElem hi, delayed, hL, ht]
    · simp [busConvertLaneValue, List.getElem?_eq_getElem hi, delayed, hL, ht]

private theorem bvcEval_out (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (g t : ℕ) :
    (busConvertDrawing lanes L m).eval inp (g+5) t .dout 1 =
      some (busConvertOutput lanes L x t) := by
  rw [(busConvertDrawing lanes L m).eval_outport inp (bvcPrim_dout lanes L m) (bvcDriver_dout lanes L m)]
  apply (busConvertDrawing lanes L m).eval_lib_values inp (bvcPrim_bussify lanes L m)
    (g+3) t 1 (busConvertLaneValue lanes L x t) (some (busConvertOutput lanes L x t))
  · intro i hi
    simp [bvcDriver_bussify lanes L m i hi, bvcEval_conv lanes L m hn hv inp ty x hty hx i hi g t]
  · intro ins hsrc
    have h := busCreate_sem_value lanes.length (by omega) 64 t t ins
      (busConvertLaneValue lanes L x t) (Nat.le_refl t) hsrc
    change ((Netlist.sem 64 (busCreate lanes.length) ins t)[0]?.bind (·[t]?)).getD none = _
    simpa [busConvertOutput, List.map_map, Function.comp_def] using h

/-- All declared fields are converted by the actual generated drawing and
packed MSB first. The input stream has one stable declared aggregate width;
its raw bits are unrestricted. Quantization, overflow, latency, and the misc
setting may vary freely within the lane/configuration types. -/
theorem busConvert_correct (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busConvert (busConvertParams lanes L m) = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 = some (busConvertOutput lanes L x t) := by
  refine ⟨busConvertDrawing lanes L m, busConvert_generate lanes L m hn, ?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5, by omega⟩
  intro t
  exact bvcEval_out lanes L m hn hv inp ty x hty hx g t

/-- Data output contract for any netlist returned by the actual generator. -/
theorem busConvert_eval (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertParams lanes L m) = .ok nl) : ∀ t,
    nl.eval inp f t .dout 1 = some (busConvertOutput lanes L x t) := by
  obtain ⟨nl',hg',he⟩ := busConvert_correct lanes L m hn hv inp ty x hty hx f hf
  have h : nl' = nl := Except.ok.inj (hg'.symm.trans hg)
  simpa [h] using he

private theorem bvcEval_misc (lanes : List BusConvertLane) (L : ℕ)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 2 t = some ⟨ty,x t⟩) (g t : ℕ) :
    (busConvertDrawing lanes L true).eval inp (g+3) t .misco 1 =
      some ⟨ty, delayed L 0 x t⟩ := by
  rw [(busConvertDrawing lanes L true).eval_outport inp (bvcPrim_misco lanes L)
    (bvcDriver_misco lanes L)]
  apply (busConvertDrawing lanes L true).eval_delay_delayed inp (bvcPrim_dmisc lanes L)
    (bvcDriver_dmisc lanes L) (g+1) ?_ t 1
  intro s
  rw [(busConvertDrawing lanes L true).eval_inport inp (bvcPrim_misci lanes L)]
  exact hx s

/-- When enabled, the generated misc path delays its typed input by the same
configured latency and outputs zero bits at startup. -/
theorem busConvert_eval_misc (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 2 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertParams lanes L true) = .ok nl) : ∀ t,
    nl.eval inp f t .misco 1 = some ⟨ty, delayed L 0 x t⟩ := by
  have he : nl = busConvertDrawing lanes L true :=
    Except.ok.inj (hg.symm.trans (busConvert_generate lanes L true hn))
  subst nl
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3, by omega⟩
  exact bvcEval_misc lanes L inp ty x hx g

private theorem bvcWidths (lanes : List BusConvertLane) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    ((List.range lanes.length).map (fun i => (busConvertLaneValue lanes L x t i).ty.w)) =
      busConvertOutputWidths lanes := by
  apply List.ext_getElem
  · simp [busConvertOutputWidths]
  · intro i hi1 hi2
    have hi : i < lanes.length := by simpa [busConvertOutputWidths] using hi2
    simp [busConvertLaneValue, BusConvertLane.outputTy, busConvertOutputWidths,
      List.getElem?_eq_getElem hi]

private theorem bvcLane_fits (lanes : List BusConvertLane) (L : ℕ) (x : ℕ → ℕ) (t i : ℕ) :
    (busConvertLaneValue lanes L x t i).bits < 2^(busConvertLaneValue lanes L x t i).ty.w := by
  simp only [busConvertLaneValue, BusConvertLane.outputTy]
  unfold delayed
  split_ifs
  · exact toBits_lt _ _
  · positivity

/-- The packed bus has the sum of the converter output widths. -/
theorem busConvertOutput_width (lanes : List BusConvertLane) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    (busConvertOutput lanes L x t).ty.w = (busConvertOutputWidths lanes).sum := by
  simp [busConvertOutput, List.map_map, Function.comp_def, bvcWidths]

/-- Selecting output field `i` recovers the actual signed converter's encoded
bits, with the configured startup and latency. -/
theorem busConvertOutput_field (lanes : List BusConvertLane) (L : ℕ) (x : ℕ → ℕ)
    (t i : ℕ) (hi : i < lanes.length) :
    field (busConvertOutputWidths lanes) (busConvertOutput lanes L x t).bits i =
      delayed L 0 (fun t => busConvertLaneWord lanes i (x t)) t := by
  let vs := (List.range lanes.length).map (fun j => busConvertLaneValue lanes L x t j)
  have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact bvcLane_fits lanes L x t j
  have hw : busConvertOutputWidths lanes = (vs.map (fun v => (v.bits,v.ty.w))).map Prod.snd := by
    simpa [vs, List.map_map, Function.comp_def] using (bvcWidths lanes L x t).symm
  change field (busConvertOutputWidths lanes) (Casper.concat (vs.map fun v => (v.bits,v.ty.w))) i = _
  rw [hw, Casper.field_concat _ hf i (by simp [vs, hi])]
  simp [vs, busConvertLaneValue, List.getElem?_eq_getElem hi]

private theorem bvcConcat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits = 0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits = 0 := h v (by simp)
    have ht : ∀ x ∈ vs, x.bits = 0 := by intro x hx; exact h x (by simp [hx])
    simp [Casper.concat, hv, ih ht]

/-- During the configured startup interval every packed output bit is zero. -/
theorem busConvertOutput_startup (lanes : List BusConvertLane) (L : ℕ) (x : ℕ → ℕ)
    (t : ℕ) (ht : t < L) :
    busConvertOutput lanes L x t = ⟨{w := (busConvertOutputWidths lanes).sum}, 0⟩ := by
  have hz : (busConvertOutput lanes L x t).bits = 0 := by
    change Casper.concat (((List.range lanes.length).map (fun i => busConvertLaneValue lanes L x t i)).map
      fun v => (v.bits,v.ty.w)) = 0
    apply bvcConcat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busConvertLaneValue, delayed_of_lt 0 _ ht]
  have hw := busConvertOutput_width lanes L x t
  cases h : busConvertOutput lanes L x t with
  | mk ty bits =>
    cases ht' : ty with
    | mk w a bp b =>
      simp [h, ht'] at hw hz
      simp [busConvertOutput] at h
      simp_all

/-- Each field of the actual packed output is the encoded converter result,
including the configured zero-startup delay. -/
theorem busConvert_eval_field (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < lanes.length) :
    (nl.eval inp f t .dout 1).map (fun v => field (busConvertOutputWidths lanes) v.bits i) =
      some (delayed L 0 (fun t => busConvertLaneWord lanes i (x t)) t) := by
  rw [busConvert_eval lanes L m hn hv inp ty x hty hx f hf nl hg t]
  simp only [Option.map_some]
  rw [busConvertOutput_field lanes L x t i hi]

/-- At and after latency, decoding the actual signed output field gives the
specified requantized integer after the lane's overflow policy. -/
theorem busConvert_eval_field_decoded_after (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < lanes.length) (ht : L ≤ t) :
    (nl.eval inp f t .dout 1).map (fun v => ofBits true (lanes[i]'hi).outputWidth
      (field (busConvertOutputWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow true (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          (ofBits (lanes[i]'hi).input.signed (lanes[i]'hi).input.width
            (field (busConvertInputWidths lanes) (x (t-L)) i))
          (lanes[i]'hi).input.bp (lanes[i]'hi).outputBp)) := by
  have hw : 0 < (lanes[i]'hi).outputWidth := (hv lanes[i] (List.getElem_mem hi)).2.1
  rw [busConvert_eval lanes L m hn hv inp ty x hty hx f hf nl hg t]
  simp only [Option.map_some]
  rw [busConvertOutput_field lanes L x t i hi, delayed_of_le 0 _ ht]
  simp only [busConvertLaneWord, List.getD_eq_getElem _ _ hi]
  rw [ofBits_toBits_fit_signed _ _ _ hw]

/-- Before latency elapses, the actual packed output has its declared width and
zero bits. -/
theorem busConvert_eval_startup (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertParams lanes L m) = .ok nl)
    (t : ℕ) (ht : t < L) :
    nl.eval inp f t .dout 1 = some ⟨{w := (busConvertOutputWidths lanes).sum}, 0⟩ := by
  rw [busConvert_eval lanes L m hn hv inp ty x hty hx f hf nl hg t,
    busConvertOutput_startup lanes L x t ht]

end Casper.Blocks
