/- Structure of the actual both-complex fixed-point bus_mult branch. -/
import CasperLean.Blocks.BusMultStructure
import CasperLean.Blocks.CmultTimedProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- All three quantization codes recognized by the complex child branch. -/
inductive BusMultComplexQuant | truncate | roundInf | roundEven deriving DecidableEq, Repr

def BusMultComplexQuant.code : BusMultComplexQuant → ℤ
  | .truncate => 0 | .roundInf => 1 | .roundEven => 2

def BusMultComplexQuant.mode : BusMultComplexQuant → Quant
  | .truncate => .truncate | .roundInf => .roundInf | .roundEven => .roundEven

/-- One complex lane. Input/output signed flags are source-mask metadata: the
nested cmult interprets both component inputs as signed and emits signed components. -/
structure BusMultComplexLane where
  a : BusExpandLane
  b : BusExpandLane
  outputWidth : ℕ
  outputBp : ℤ
  outputSigned : Bool
  quant : BusMultComplexQuant
  overflow : Ovf
  deriving Repr

def BusMultComplexLane.Valid (l : BusMultComplexLane) : Prop :=
  l.a.Valid ∧ l.b.Valid ∧ 0 < l.outputWidth ∧ l.outputBp ≤ l.outputWidth

def BusMultComplexLane.typeCode (l : BusMultComplexLane) : ℤ := if l.outputSigned then 1 else 0

def BusMultComplexLane.arith (l : BusMultComplexLane) : Arith :=
  if l.outputSigned then .signed else .unsigned

def BusMultComplexLane.overflowCode (l : BusMultComplexLane) : ℤ :=
  match l.overflow with | .wrap => 0 | .saturate => 1

/-- Independent source multiplier, adder and converter latencies. -/
structure BusMultComplexLatency where
  mult : ℕ
  add : ℕ
  conv : ℕ
  deriving Repr

def BusMultComplexLatency.total (L : BusMultComplexLatency) : ℕ := L.mult+L.add+L.conv

/-- Full-length matched complex lane vectors, zero outer fan latency, maxFanout=2. -/
def busMultComplexParams (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (misc : Bool) (I : BusMultImpl) : BusMultP :=
  { nBitsA := lanes.map (fun l => (l.a.width : ℤ)), binPtA := lanes.map (·.a.bp),
    typeA := lanes.map (fun l => if l.a.signed then 1 else 0), cmplxA := true,
    nBitsB := lanes.map (fun l => (l.b.width : ℤ)), binPtB := lanes.map (·.b.bp),
    typeB := lanes.map (fun l => if l.b.signed then 1 else 0), cmplxB := true,
    nBitsOut := lanes.map (fun l => (l.outputWidth : ℤ)), binPtOut := lanes.map (·.outputBp),
    typeOut := lanes.map (·.typeCode), overflow := lanes.map (·.overflowCode),
    quantization := lanes.map (fun l => l.quant.code), misc := misc,
    multLatency := L.mult, addLatency := L.add, convLatency := L.conv,
    maxFanout := 2, fanLatency := 0, multiplierImplementation := I.code }

/-- The debus treats each complex real/imaginary pair as one unsigned integer field. -/
def busMultComplexInputsA (lanes : List BusMultComplexLane) : List BusExpandLane :=
  lanes.map fun l => ⟨2*l.a.width,0,false⟩
def busMultComplexInputsB (lanes : List BusMultComplexLane) : List BusExpandLane :=
  lanes.map fun l => ⟨2*l.b.width,0,false⟩

def busMultComplexDefault : BusMultComplexLane :=
  ⟨⟨0,0,false⟩,⟨0,0,false⟩,0,0,false,.truncate,.wrap⟩
def busMultComplexAt (lanes : List BusMultComplexLane) (i : ℕ) : BusMultComplexLane :=
  lanes.getD i busMultComplexDefault

/-- Exact nested child parameters emitted by the source, including unused mask defaults. -/
def BusMultComplexLane.cmultParams (l : BusMultComplexLane)
    (L : BusMultComplexLatency) (I : BusMultImpl) : CmultP :=
  { nBitsA := l.a.width, binPtA := l.a.bp, nBitsB := l.b.width, binPtB := l.b.bp,
    nBitsAb := l.outputWidth, binPtAb := l.outputBp, quantization := l.quant.mode,
    overflow := l.overflow, multLatency := L.mult, addLatency := L.add,
    convLatency := L.conv, inLatency := 0, conjugated := false,
    multiplierImplementation := I.code }

def BusMultComplexLane.primitive (l : BusMultComplexLane)
    (L : BusMultComplexLatency) (I : BusMultImpl) : Prim :=
  let p := l.cmultParams L I
  .lib "casper_library_multipliers/cmult"
    [("n_bits_a",toString p.nBitsA), ("bin_pt_a",toString p.binPtA),
     ("n_bits_b",toString p.nBitsB), ("bin_pt_b",toString p.binPtB),
     ("n_bits_ab",toString (l.outputWidth : ℤ)), ("bin_pt_ab",toString l.outputBp),
     ("quantization",quantStr l.quant.mode), ("overflow",ovfStr l.overflow),
     ("conjugated","off"), ("multiplier_implementation",I.code),
     ("in_latency","0"), ("mult_latency",toString L.mult),
     ("add_latency",toString L.add), ("conv_latency",toString L.conv)]
    2 1 (Netlist.sem 64 (cmult p))

/-- Explicit uncleaned drawing for the matched complex branch. -/
def busMultComplexDrawing (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (misc : Bool) (I : BusMultImpl) : Netlist BMu where
  blocks := [(.a,.inport 1),(.b,.inport 2)] ++ (if misc then [(.misci,.inport 3)] else []) ++
    [(.repa,busMultRep),(.repb,busMultRep)] ++
    [(.aDebus,busMultSplit (busMultComplexInputsA lanes)),
     (.bDebus,busMultSplit (busMultComplexInputsB lanes))] ++
    (List.range lanes.length).map (fun i => (.mult (i+1),(busMultComplexAt lanes i).primitive L I)) ++
    (if misc then [(.dmisc,.delay L.total true)] else []) ++
    [(.bussify,bussifyPrim lanes.length),(.out,.outport 1)] ++
    (if misc then [(.misco,.outport 2)] else [])
  wires := [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] ++
    (List.range lanes.length).flatMap (fun i =>
      [⟨.aDebus,i+1,.mult (i+1),1⟩,⟨.bDebus,i+1,.mult (i+1),2⟩]) ++
    (if misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range lanes.length).map (fun i => ⟨.mult (i+1),1,.bussify,i+1⟩) ++
    [⟨.bussify,1,.out,1⟩] ++ (if misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name := busMultName

private theorem bmc_mem_blocks (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (v : BMu × Prim) :
    v ∈ (busMultComplexDrawing lanes L m I).blocks ↔
      v = (.a,.inport 1) ∨ v = (.b,.inport 2) ∨ (m = true ∧ v = (.misci,.inport 3)) ∨
      v = (.repa,busMultRep) ∨ v = (.repb,busMultRep) ∨
      v = (.aDebus,busMultSplit (busMultComplexInputsA lanes)) ∨
      v = (.bDebus,busMultSplit (busMultComplexInputsB lanes)) ∨
      (∃ i < lanes.length, v = (.mult (i+1),(busMultComplexAt lanes i).primitive L I)) ∨
      (m = true ∧ v = (.dmisc,.delay L.total true)) ∨ v = (.bussify,bussifyPrim lanes.length) ∨
      v = (.out,.outport 1) ∨ (m = true ∧ v = (.misco,.outport 2)) := by
  cases m <;> simp [busMultComplexDrawing, List.mem_map, List.mem_range] <;> aesop

private theorem bmc_mem_wires (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (w : Wire BMu) :
    w ∈ (busMultComplexDrawing lanes L m I).wires ↔
      w = ⟨.a,1,.repa,1⟩ ∨ w = ⟨.b,1,.repb,1⟩ ∨
      w = ⟨.repa,1,.aDebus,1⟩ ∨ w = ⟨.repb,1,.bDebus,1⟩ ∨
      (∃ i < lanes.length, w = ⟨.aDebus,i+1,.mult (i+1),1⟩ ∨
        w = ⟨.bDebus,i+1,.mult (i+1),2⟩) ∨
      (m = true ∧ w = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < lanes.length, w = ⟨.mult (i+1),1,.bussify,i+1⟩) ∨
      w = ⟨.bussify,1,.out,1⟩ ∨ (m = true ∧ w = ⟨.dmisc,1,.misco,1⟩) := by
  cases m <;> simp [busMultComplexDrawing, List.mem_map, List.mem_flatMap, List.mem_range] <;> aesop

private def bmcPrimSpec (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) : BMu → Prim
  | .a => .inport 1 | .b => .inport 2 | .misci => .inport 3
  | .repa => busMultRep | .repb => busMultRep
  | .aDebus => busMultSplit (busMultComplexInputsA lanes)
  | .bDebus => busMultSplit (busMultComplexInputsB lanes)
  | .mult i => (busMultComplexAt lanes (i-1)).primitive L I
  | .dmisc => .delay L.total true | .bussify => bussifyPrim lanes.length
  | .out => .outport 1 | .misco => .outport 2

private theorem bmc_mem_spec (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (v : BMu × Prim)
    (hv : v ∈ (busMultComplexDrawing lanes L m I).blocks) : v.2 = bmcPrimSpec lanes L I v.1 := by
  rcases (bmc_mem_blocks lanes L m I v).mp hv with rfl | rfl | ⟨_,rfl⟩ | rfl | rfl | rfl | rfl | ⟨i,_,rfl⟩ |
    ⟨_,rfl⟩ | rfl | rfl | ⟨_,rfl⟩ <;> simp [bmcPrimSpec]

private theorem bmc_prim_of_mem (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (vtx : BMu)
    (hb : (vtx,bmcPrimSpec lanes L I vtx) ∈ (busMultComplexDrawing lanes L m I).blocks) :
    (busMultComplexDrawing lanes L m I).prim vtx = some (bmcPrimSpec lanes L I vtx) := by
  apply Netlist.prim_of_unique _ _ _ hb
  intro v hv he
  rw [bmc_mem_spec lanes L m I v hv, he]

theorem busMultComplex_prim_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).prim .a = some (.inport 1) := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).prim .b = some (.inport 2) := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_repa (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).prim .repa = some busMultRep := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_repb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).prim .repb = some busMultRep := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_aDebus (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).prim .aDebus = some (busMultSplit (busMultComplexInputsA lanes)) := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_bDebus (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).prim .bDebus = some (busMultSplit (busMultComplexInputsB lanes)) := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_lane (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (i : ℕ)
    (hi : i < lanes.length) :
    (busMultComplexDrawing lanes L m I).prim (.mult (i+1)) = some ((lanes[i]'hi).primitive L I) := by
  have h := bmc_prim_of_mem lanes L m I (.mult (i+1))
  have hm : (.mult (i+1),bmcPrimSpec lanes L I (.mult (i+1))) ∈
      (busMultComplexDrawing lanes L m I).blocks := by
    apply (bmc_mem_blocks lanes L m I _).mpr
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i,hi,by simp [bmcPrimSpec]⟩)))))))
  simpa [bmcPrimSpec,busMultComplexAt,List.getElem?_eq_getElem hi] using h hm

theorem busMultComplex_prim_bussify (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).prim .bussify = some (bussifyPrim lanes.length) := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_dout (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).prim .out = some (.outport 1) := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_misci (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).prim .misci = some (.inport 3) := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_dmisc (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).prim .dmisc = some (.delay L.total true) := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]
theorem busMultComplex_prim_misco (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).prim .misco = some (.outport 2) := by
  apply bmc_prim_of_mem; simp [busMultComplexDrawing,bmcPrimSpec]

private def bmcDriverSpec : BMu → ℕ → Option (BMu × ℕ)
  | .repa, _ => some (.a,1) | .repb, _ => some (.b,1)
  | .aDebus, _ => some (.repa,1) | .bDebus, _ => some (.repb,1)
  | .mult k, j => if j = 1 then some (.aDebus,k) else some (.bDebus,k)
  | .dmisc, _ => some (.misci,1) | .bussify, p => some (.mult p,1)
  | .out, _ => some (.bussify,1) | .misco, _ => some (.dmisc,1) | _, _ => none

private theorem bmc_wire_spec (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (w : Wire BMu)
    (hw : w ∈ (busMultComplexDrawing lanes L m I).wires) :
    bmcDriverSpec w.dst w.dp = some (w.src,w.sp) := by
  rcases (bmc_mem_wires lanes L m I w).mp hw with rfl | rfl | rfl | rfl | ⟨i,_,rfl|rfl⟩ | ⟨_,rfl⟩ |
    ⟨i,_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> rfl

private theorem bmc_driver_of_mem (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (w : Wire BMu)
    (hw : w ∈ (busMultComplexDrawing lanes L m I).wires) :
    (busMultComplexDrawing lanes L m I).driver w.dst w.dp = some (w.src,w.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro v hv hd hp
  have h := bmc_wire_spec lanes L m I v hv
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bmc_wire_spec lanes L m I w hw))

theorem busMultComplex_driver_repa (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).driver .repa 1 = some (.a,1) := by
  apply bmc_driver_of_mem lanes L m I ⟨.a,1,.repa,1⟩; simp [busMultComplexDrawing]
theorem busMultComplex_driver_repb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).driver .repb 1 = some (.b,1) := by
  apply bmc_driver_of_mem lanes L m I ⟨.b,1,.repb,1⟩; simp [busMultComplexDrawing]

theorem busMultComplex_driver_aDebus (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).driver .aDebus 1 = some (.repa,1) := by
  apply bmc_driver_of_mem lanes L m I ⟨.repa,1,.aDebus,1⟩; simp [busMultComplexDrawing]
theorem busMultComplex_driver_bDebus (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).driver .bDebus 1 = some (.repb,1) := by
  apply bmc_driver_of_mem lanes L m I ⟨.repb,1,.bDebus,1⟩; simp [busMultComplexDrawing]
theorem busMultComplex_driver_lane_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (i : ℕ) (hi : i < lanes.length) :
    (busMultComplexDrawing lanes L m I).driver (.mult (i+1)) 1 = some (.aDebus,i+1) := by
  apply bmc_driver_of_mem lanes L m I ⟨.aDebus,i+1,.mult (i+1),1⟩
  simp [busMultComplexDrawing,List.mem_flatMap,List.mem_map,hi]
theorem busMultComplex_driver_lane_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (i : ℕ) (hi : i < lanes.length) :
    (busMultComplexDrawing lanes L m I).driver (.mult (i+1)) 2 = some (.bDebus,i+1) := by
  apply bmc_driver_of_mem lanes L m I ⟨.bDebus,i+1,.mult (i+1),2⟩
  simp [busMultComplexDrawing,List.mem_flatMap,List.mem_map,hi]
theorem busMultComplex_driver_bussify (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (i : ℕ) (hi : i < lanes.length) :
    (busMultComplexDrawing lanes L m I).driver .bussify (i+1) = some (.mult (i+1),1) := by
  apply bmc_driver_of_mem lanes L m I ⟨.mult (i+1),1,.bussify,i+1⟩
  simp [busMultComplexDrawing,List.mem_flatMap,List.mem_map,hi]
theorem busMultComplex_driver_dout (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).driver .out 1 = some (.bussify,1) := by
  apply bmc_driver_of_mem lanes L m I ⟨.bussify,1,.out,1⟩; simp [busMultComplexDrawing]
theorem busMultComplex_driver_dmisc (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).driver .dmisc 1 = some (.misci,1) := by
  apply bmc_driver_of_mem lanes L true I ⟨.misci,1,.dmisc,1⟩; simp [busMultComplexDrawing]
theorem busMultComplex_driver_misco (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).driver .misco 1 = some (.dmisc,1) := by
  apply bmc_driver_of_mem lanes L true I ⟨.dmisc,1,.misco,1⟩; simp [busMultComplexDrawing]

/-- All drawn blocks survive the actual cleanup pass. -/
theorem busMultComplexDrawing_clean (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).clean = busMultComplexDrawing lanes L m I := by
  apply Netlist.clean_eq_self
  · intro vtx p hb j hj
    rcases (bmc_mem_blocks lanes L m I (vtx,p)).mp hb with h | h | ⟨hm,h⟩ | h | h | h | h |
      ⟨i,hi,h⟩ | ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [busMultRep,Prim.arity] using hj
      subst j; simp [busMultComplex_driver_repa]
    · have : j = 0 := by simpa [busMultRep,Prim.arity] using hj
      subst j; simp [busMultComplex_driver_repb]
    · have : j = 0 := by simpa [busMultSplit,debusPrim,Prim.arity] using hj
      subst j; simp [busMultComplex_driver_aDebus]
    · have : j = 0 := by simpa [busMultSplit,debusPrim,Prim.arity] using hj
      subst j; simp [busMultComplex_driver_bDebus]
    · have : j = 0 ∨ j = 1 := by simp [BusMultComplexLane.primitive,Prim.arity] at hj; omega
      rcases this with rfl | rfl <;> simp [busMultComplex_driver_lane_a,busMultComplex_driver_lane_b,hi]
    · subst m
      have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busMultComplex_driver_dmisc]
    · have hj' : j < lanes.length := by simpa [bussifyPrim,Prim.arity] using hj
      simp [busMultComplex_driver_bussify,hj']
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busMultComplex_driver_dout]
    · subst m
      have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busMultComplex_driver_misco]
  · intro vtx p hb
    rcases (bmc_mem_blocks lanes L m I (vtx,p)).mp hb with h | h | ⟨hm,h⟩ | h | h | h | h |
      ⟨i,hi,h⟩ | ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · exact ⟨⟨.a,1,.repa,1⟩,by simp [busMultComplexDrawing],by simp⟩
    · exact ⟨⟨.b,1,.repb,1⟩,by simp [busMultComplexDrawing],by simp⟩
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMultComplexDrawing,hm],by simp⟩
    · exact ⟨⟨.a,1,.repa,1⟩,by simp [busMultComplexDrawing],by simp⟩
    · exact ⟨⟨.b,1,.repb,1⟩,by simp [busMultComplexDrawing],by simp⟩
    · exact ⟨⟨.repa,1,.aDebus,1⟩,by simp [busMultComplexDrawing],by simp⟩
    · exact ⟨⟨.repb,1,.bDebus,1⟩,by simp [busMultComplexDrawing],by simp⟩
    · refine ⟨⟨.aDebus,i+1,.mult (i+1),1⟩,?_,by simp⟩
      simp [busMultComplexDrawing,List.mem_flatMap,hi]
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMultComplexDrawing,hm],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMultComplexDrawing],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMultComplexDrawing],by simp⟩
    · exact ⟨⟨.dmisc,1,.misco,1⟩,by simp [busMultComplexDrawing,hm],by simp⟩

end Casper.Blocks
