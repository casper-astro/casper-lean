/- Exact scalar-coefficient, both-complex bus_mult graph used by general twiddle. -/
import CasperLean.Blocks.BusMultComplexRunValue

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Source parameters needed to describe the scalar-coefficient twiddle multiplier. -/
structure BusMultTwiddleCfg where
  n : ℕ
  iw : ℕ
  cw : ℕ
  bp : ℤ
  fanout : ℕ
  deriving Repr

/-- Positive, legal fixed-point input formats and fanout. -/
def BusMultTwiddleCfg.Valid (c : BusMultTwiddleCfg) : Prop :=
  0 < c.n ∧ 0 < c.iw ∧ 0 < c.cw ∧ c.bp ≤ c.iw ∧ 0 < c.fanout

/-- The actual source mask: one scalar coefficient and n complex data lanes. -/
def BusMultTwiddleCfg.params (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (misc : Bool) (I : BusMultImpl) : BusMultP :=
  { nBitsA := [c.cw], binPtA := [(c.cw : ℤ)-1], typeA := [1], cmplxA := true,
    nBitsB := List.replicate c.n (c.iw : ℤ), binPtB := [c.bp], typeB := [1], cmplxB := true,
    nBitsOut := [(c.iw : ℤ)+(c.cw : ℤ)+1], binPtOut := [c.bp+(c.cw : ℤ)-1],
    typeOut := [1], overflow := [0], quantization := [0], misc := misc,
    multLatency := L.mult, addLatency := L.add, convLatency := L.conv,
    maxFanout := c.fanout, fanLatency := 0, multiplierImplementation := I.code }

/-- Number of actual zero-latency replicated coefficient copies. -/
def BusMultTwiddleCfg.copies (c : BusMultTwiddleCfg) : ℕ := cdiv c.n (2*c.fanout)

/-- Source-generated one-based A splitter ports. This retains fanout routing. -/
def BusMultTwiddleCfg.aPorts (c : BusMultTwiddleCfg) : List ℕ :=
  (List.replicate (cdiv c.n c.copies) ((List.range c.copies).map (·+1))).flatten

def BusMultTwiddleCfg.aPort (c : BusMultTwiddleCfg) (i : ℕ) : ℕ := c.aPorts.getD i 1

def BusMultTwiddleCfg.lane (c : BusMultTwiddleCfg) : BusMultComplexLane :=
  ⟨⟨c.cw,(c.cw : ℤ)-1,true⟩,⟨c.iw,c.bp,true⟩,c.iw+c.cw+1,
    c.bp+(c.cw : ℤ)-1,true,.truncate,.wrap⟩

def BusMultTwiddleCfg.aInputs (c : BusMultTwiddleCfg) : List BusExpandLane :=
  List.replicate c.copies ⟨2*c.cw,0,false⟩
def BusMultTwiddleCfg.bInputs (c : BusMultTwiddleCfg) : List BusExpandLane :=
  List.replicate c.n ⟨2*c.iw,0,false⟩

def BusMultTwiddleCfg.repA (c : BusMultTwiddleCfg) : Prim :=
  .lib "casper_library_bus/bus_replicate"
    [("replication",toString c.copies),("csp_latency","0"),("misc","off")] 1 1
    (Netlist.sem 64 (busReplicate ⟨c.copies,0,false,false⟩))

/-- Uncleaned drawing with the actual A copy count and repeated A port vector. -/
def busMultTwiddleDrawing (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (misc : Bool) (I : BusMultImpl) : Netlist BMu where
  blocks := [(.a,.inport 1),(.b,.inport 2)] ++ (if misc then [(.misci,.inport 3)] else []) ++
    [(.repa,c.repA),(.repb,busMultRep)] ++
    [(.aDebus,busMultSplit c.aInputs),(.bDebus,busMultSplit c.bInputs)] ++
    (List.range c.n).map (fun i => (.mult (i+1),c.lane.primitive L I)) ++
    (if misc then [(.dmisc,.delay L.total true)] else []) ++
    [(.bussify,bussifyPrim c.n),(.out,.outport 1)] ++
    (if misc then [(.misco,.outport 2)] else [])
  wires := [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] ++
    (List.range c.n).flatMap (fun i =>
      [⟨.aDebus,c.aPort i,.mult (i+1),1⟩,⟨.bDebus,i+1,.mult (i+1),2⟩]) ++
    (if misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    (List.range c.n).map (fun i => ⟨.mult (i+1),1,.bussify,i+1⟩) ++
    [⟨.bussify,1,.out,1⟩] ++ (if misc then [⟨.dmisc,1,.misco,1⟩] else [])
  name := busMultName
private theorem bmt_mem_blocks (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (v : BMu × Prim) :
    v ∈ (busMultTwiddleDrawing c L m I).blocks ↔
      v = (.a,.inport 1) ∨ v = (.b,.inport 2) ∨ (m = true ∧ v = (.misci,.inport 3)) ∨
      v = (.repa,c.repA) ∨ v = (.repb,busMultRep) ∨
      v = (.aDebus,busMultSplit (c.aInputs)) ∨
      v = (.bDebus,busMultSplit (c.bInputs)) ∨
      (∃ i < c.n, v = (.mult (i+1),(c.lane).primitive L I)) ∨
      (m = true ∧ v = (.dmisc,.delay L.total true)) ∨ v = (.bussify,bussifyPrim c.n) ∨
      v = (.out,.outport 1) ∨ (m = true ∧ v = (.misco,.outport 2)) := by
  cases m <;> simp [busMultTwiddleDrawing, List.mem_map, List.mem_range] <;> aesop

private theorem bmt_mem_wires (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (w : Wire BMu) :
    w ∈ (busMultTwiddleDrawing c L m I).wires ↔
      w = ⟨.a,1,.repa,1⟩ ∨ w = ⟨.b,1,.repb,1⟩ ∨
      w = ⟨.repa,1,.aDebus,1⟩ ∨ w = ⟨.repb,1,.bDebus,1⟩ ∨
      (∃ i < c.n, w = ⟨.aDebus,c.aPort i,.mult (i+1),1⟩ ∨
        w = ⟨.bDebus,i+1,.mult (i+1),2⟩) ∨
      (m = true ∧ w = ⟨.misci,1,.dmisc,1⟩) ∨
      (∃ i < c.n, w = ⟨.mult (i+1),1,.bussify,i+1⟩) ∨
      w = ⟨.bussify,1,.out,1⟩ ∨ (m = true ∧ w = ⟨.dmisc,1,.misco,1⟩) := by
  cases m <;> simp [busMultTwiddleDrawing, List.mem_map, List.mem_flatMap, List.mem_range] <;> aesop

private def bmtPrimSpec (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) : BMu → Prim
  | .a => .inport 1 | .b => .inport 2 | .misci => .inport 3
  | .repa => c.repA | .repb => busMultRep
  | .aDebus => busMultSplit (c.aInputs)
  | .bDebus => busMultSplit (c.bInputs)
  | .mult _ => (c.lane).primitive L I
  | .dmisc => .delay L.total true | .bussify => bussifyPrim c.n
  | .out => .outport 1 | .misco => .outport 2

private theorem bmt_mem_spec (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (v : BMu × Prim)
    (hv : v ∈ (busMultTwiddleDrawing c L m I).blocks) : v.2 = bmtPrimSpec c L I v.1 := by
  rcases (bmt_mem_blocks c L m I v).mp hv with rfl | rfl | ⟨_,rfl⟩ | rfl | rfl | rfl | rfl | ⟨i,_,rfl⟩ |
    ⟨_,rfl⟩ | rfl | rfl | ⟨_,rfl⟩ <;> simp [bmtPrimSpec]

private theorem bmt_prim_of_mem (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (vtx : BMu)
    (hb : (vtx,bmtPrimSpec c L I vtx) ∈ (busMultTwiddleDrawing c L m I).blocks) :
    (busMultTwiddleDrawing c L m I).prim vtx = some (bmtPrimSpec c L I vtx) := by
  apply Netlist.prim_of_unique _ _ _ hb
  intro v hv he
  rw [bmt_mem_spec c L m I v hv, he]

theorem busMultTwiddle_prim_a (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).prim .a = some (.inport 1) := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_b (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).prim .b = some (.inport 2) := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_repa (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).prim .repa = some c.repA := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_repb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).prim .repb = some busMultRep := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_aDebus (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).prim .aDebus = some (busMultSplit (c.aInputs)) := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_bDebus (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).prim .bDebus = some (busMultSplit (c.bInputs)) := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_lane (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (i : ℕ)
    (hi : i < c.n) :
    (busMultTwiddleDrawing c L m I).prim (.mult (i+1)) = some (c.lane.primitive L I) := by
  have h := bmt_prim_of_mem c L m I (.mult (i+1))
  have hm : (.mult (i+1),bmtPrimSpec c L I (.mult (i+1))) ∈
      (busMultTwiddleDrawing c L m I).blocks := by
    apply (bmt_mem_blocks c L m I _).mpr
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i,hi,by simp [bmtPrimSpec]⟩)))))))
  simpa [bmtPrimSpec] using h hm

theorem busMultTwiddle_prim_bussify (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).prim .bussify = some (bussifyPrim c.n) := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_dout (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).prim .out = some (.outport 1) := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_misci (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).prim .misci = some (.inport 3) := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_dmisc (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).prim .dmisc = some (.delay L.total true) := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]
theorem busMultTwiddle_prim_misco (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).prim .misco = some (.outport 2) := by
  apply bmt_prim_of_mem; simp [busMultTwiddleDrawing,bmtPrimSpec]

private def bmtDriverSpec (c : BusMultTwiddleCfg) : BMu → ℕ → Option (BMu × ℕ)
  | .repa, _ => some (.a,1) | .repb, _ => some (.b,1)
  | .aDebus, _ => some (.repa,1) | .bDebus, _ => some (.repb,1)
  | .mult k, j => if j = 1 then some (.aDebus,c.aPort (k-1)) else some (.bDebus,k)
  | .dmisc, _ => some (.misci,1) | .bussify, p => some (.mult p,1)
  | .out, _ => some (.bussify,1) | .misco, _ => some (.dmisc,1) | _, _ => none

private theorem bmt_wire_spec (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (w : Wire BMu)
    (hw : w ∈ (busMultTwiddleDrawing c L m I).wires) :
    bmtDriverSpec c w.dst w.dp = some (w.src,w.sp) := by
  rcases (bmt_mem_wires c L m I w).mp hw with rfl | rfl | rfl | rfl | ⟨i,_,rfl|rfl⟩ | ⟨_,rfl⟩ |
    ⟨i,_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> simp [bmtDriverSpec]

private theorem bmt_driver_of_mem (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) (w : Wire BMu)
    (hw : w ∈ (busMultTwiddleDrawing c L m I).wires) :
    (busMultTwiddleDrawing c L m I).driver w.dst w.dp = some (w.src,w.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro v hv hd hp
  have h := bmt_wire_spec c L m I v hv
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bmt_wire_spec c L m I w hw))

theorem busMultTwiddle_driver_repa (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).driver .repa 1 = some (.a,1) := by
  apply bmt_driver_of_mem c L m I ⟨.a,1,.repa,1⟩; simp [busMultTwiddleDrawing]
theorem busMultTwiddle_driver_repb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).driver .repb 1 = some (.b,1) := by
  apply bmt_driver_of_mem c L m I ⟨.b,1,.repb,1⟩; simp [busMultTwiddleDrawing]

theorem busMultTwiddle_driver_aDebus (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).driver .aDebus 1 = some (.repa,1) := by
  apply bmt_driver_of_mem c L m I ⟨.repa,1,.aDebus,1⟩; simp [busMultTwiddleDrawing]
theorem busMultTwiddle_driver_bDebus (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).driver .bDebus 1 = some (.repb,1) := by
  apply bmt_driver_of_mem c L m I ⟨.repb,1,.bDebus,1⟩; simp [busMultTwiddleDrawing]
theorem busMultTwiddle_driver_lane_a (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (i : ℕ) (hi : i < c.n) :
    (busMultTwiddleDrawing c L m I).driver (.mult (i+1)) 1 = some (.aDebus,c.aPort i) := by
  apply bmt_driver_of_mem c L m I ⟨.aDebus,c.aPort i,.mult (i+1),1⟩
  simp [busMultTwiddleDrawing,List.mem_flatMap,List.mem_map,hi]
theorem busMultTwiddle_driver_lane_b (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (i : ℕ) (hi : i < c.n) :
    (busMultTwiddleDrawing c L m I).driver (.mult (i+1)) 2 = some (.bDebus,i+1) := by
  apply bmt_driver_of_mem c L m I ⟨.bDebus,i+1,.mult (i+1),2⟩
  simp [busMultTwiddleDrawing,List.mem_flatMap,List.mem_map,hi]
theorem busMultTwiddle_driver_bussify (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (i : ℕ) (hi : i < c.n) :
    (busMultTwiddleDrawing c L m I).driver .bussify (i+1) = some (.mult (i+1),1) := by
  apply bmt_driver_of_mem c L m I ⟨.mult (i+1),1,.bussify,i+1⟩
  simp [busMultTwiddleDrawing,List.mem_flatMap,List.mem_map,hi]
theorem busMultTwiddle_driver_dout (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).driver .out 1 = some (.bussify,1) := by
  apply bmt_driver_of_mem c L m I ⟨.bussify,1,.out,1⟩; simp [busMultTwiddleDrawing]
theorem busMultTwiddle_driver_dmisc (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).driver .dmisc 1 = some (.misci,1) := by
  apply bmt_driver_of_mem c L true I ⟨.misci,1,.dmisc,1⟩; simp [busMultTwiddleDrawing]
theorem busMultTwiddle_driver_misco (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).driver .misco 1 = some (.dmisc,1) := by
  apply bmt_driver_of_mem c L true I ⟨.dmisc,1,.misco,1⟩; simp [busMultTwiddleDrawing]

/-- All drawn blocks survive the actual cleanup pass. -/
theorem busMultTwiddleDrawing_clean (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).clean = busMultTwiddleDrawing c L m I := by
  apply Netlist.clean_eq_self
  · intro vtx p hb j hj
    rcases (bmt_mem_blocks c L m I (vtx,p)).mp hb with h | h | ⟨hm,h⟩ | h | h | h | h |
      ⟨i,hi,h⟩ | ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [BusMultTwiddleCfg.repA,Prim.arity] using hj
      subst j; simp [busMultTwiddle_driver_repa]
    · have : j = 0 := by simpa [busMultRep,Prim.arity] using hj
      subst j; simp [busMultTwiddle_driver_repb]
    · have : j = 0 := by simpa [busMultSplit,debusPrim,Prim.arity] using hj
      subst j; simp [busMultTwiddle_driver_aDebus]
    · have : j = 0 := by simpa [busMultSplit,debusPrim,Prim.arity] using hj
      subst j; simp [busMultTwiddle_driver_bDebus]
    · have : j = 0 ∨ j = 1 := by simp [BusMultComplexLane.primitive,Prim.arity] at hj; omega
      rcases this with rfl | rfl <;> simp [busMultTwiddle_driver_lane_a,busMultTwiddle_driver_lane_b,hi]
    · subst m
      have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busMultTwiddle_driver_dmisc]
    · have hj' : j < c.n := by simpa [bussifyPrim,Prim.arity] using hj
      simp [busMultTwiddle_driver_bussify,hj']
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busMultTwiddle_driver_dout]
    · subst m
      have : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [busMultTwiddle_driver_misco]
  · intro vtx p hb
    rcases (bmt_mem_blocks c L m I (vtx,p)).mp hb with h | h | ⟨hm,h⟩ | h | h | h | h |
      ⟨i,hi,h⟩ | ⟨hm,h⟩ | h | h | ⟨hm,h⟩ <;> cases h
    · exact ⟨⟨.a,1,.repa,1⟩,by simp [busMultTwiddleDrawing],by simp⟩
    · exact ⟨⟨.b,1,.repb,1⟩,by simp [busMultTwiddleDrawing],by simp⟩
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMultTwiddleDrawing,hm],by simp⟩
    · exact ⟨⟨.a,1,.repa,1⟩,by simp [busMultTwiddleDrawing],by simp⟩
    · exact ⟨⟨.b,1,.repb,1⟩,by simp [busMultTwiddleDrawing],by simp⟩
    · exact ⟨⟨.repa,1,.aDebus,1⟩,by simp [busMultTwiddleDrawing],by simp⟩
    · exact ⟨⟨.repb,1,.bDebus,1⟩,by simp [busMultTwiddleDrawing],by simp⟩
    · refine ⟨⟨.aDebus,c.aPort i,.mult (i+1),1⟩,?_,by simp⟩
      simp [busMultTwiddleDrawing,List.mem_flatMap,hi]
    · exact ⟨⟨.misci,1,.dmisc,1⟩,by simp [busMultTwiddleDrawing,hm],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMultTwiddleDrawing],by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩,by simp [busMultTwiddleDrawing],by simp⟩
    · exact ⟨⟨.dmisc,1,.misco,1⟩,by simp [busMultTwiddleDrawing,hm],by simp⟩

end Casper.Blocks
