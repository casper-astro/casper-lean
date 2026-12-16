/- Exact indexed relational drawing, with explicit splitter port routing. -/
import CasperLean.Blocks.BusRelationalProofs
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busRelationalRunSplit (ls : List BusExpandLane) : Prim :=
  debusPrim (ls.map (fun a => (a.width : ℤ))) (ls.map (·.bp))
    (ls.map (fun a => if a.signed then 1 else 0)) bracketNum

/-- Exact comparator topology with source-selected splitter port maps. The maps
are zero-based; the generator's scalar broadcasting is expressed by a constant map. -/
def busRelationalRunDrawing (as bs : List BusExpandLane) (r : BusRelation) (L N : ℕ)
    (aPort bPort : ℕ → ℕ) : Netlist BRl where
  blocks := [(.a,.inport 1),(.b,.inport 2),(.aDebus,busRelationalRunSplit as),(.bDebus,busRelationalRunSplit bs)] ++
    (List.range N).map (fun i => (.rel (i+1),.relational r.mode L)) ++
    [(.bussify,bussifyPrim N),(.out,.outport 1)]
  wires := [⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩] ++
    (List.range N).flatMap (fun i =>
      [⟨.aDebus,aPort i+1,.rel (i+1),1⟩,⟨.bDebus,bPort i+1,.rel (i+1),2⟩]) ++
    (List.range N).map (fun i => ⟨.rel (i+1),1,.bussify,i+1⟩) ++ [⟨.bussify,1,.out,1⟩]
  name := fun vertex => match vertex with
    | .a => "a" | .b => "b" | .misci => "misci" | .aDebus => "a_debus" | .bDebus => "b_debus"
    | .rel i => s!"relational{i}" | .dmisc => "dmisc" | .bussify => "bussify" | .out => r.mode | .misco => "misco"

theorem busRelationalDrawing_runDrawing (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ) :
    busRelationalDrawing as bs r L = busRelationalRunDrawing as bs r L as.length id id := rfl

variable (as bs : List BusExpandLane) (r : BusRelation) (L N : ℕ) (aPort bPort : ℕ → ℕ)

@[simp] theorem brr_length : (busRelationalRunDrawing as bs r L N aPort bPort).blocks.length = 6+N := by
  simp [busRelationalRunDrawing]
  omega

def brrHead : Array (BRl × Prim) :=
  #[(.a,.inport 1),(.b,.inport 2),(.aDebus,busRelationalRunSplit as),(.bDebus,busRelationalRunSplit bs)]

theorem brr_get_head (i : ℕ) (hi : i < 4) :
    (busRelationalRunDrawing as bs r L N aPort bPort).blocks[i]? = (brrHead as bs)[i]? := by
  interval_cases i <;> rfl

theorem brr_get_rel (i : ℕ) (hi : i < N) :
    (busRelationalRunDrawing as bs r L N aPort bPort).blocks[4+i]? =
      some (.rel (i+1),.relational r.mode L) := by
  simp only [busRelationalRunDrawing,List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons,List.length_nil]
  rw [show 4+i-4=i by omega,List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem brr_get_pack :
    (busRelationalRunDrawing as bs r L N aPort bPort).blocks[4+N]? = some (.bussify,bussifyPrim N) := by
  simp only [busRelationalRunDrawing]
  rw [List.getElem?_append_right (by simp;omega)]
  simp only [List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil]
  rw [show 4+N-(0+1+1+1+1+N)=0 by omega]
  rfl

theorem brr_get_out :
    (busRelationalRunDrawing as bs r L N aPort bPort).blocks[5+N]? = some (.out,.outport 1) := by
  simp only [busRelationalRunDrawing]
  rw [List.getElem?_append_right (by simp;omega)]
  simp only [List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil]
  rw [show 5+N-(0+1+1+1+1+N)=1 by omega]
  rfl

theorem brr_index_cases (i : ℕ) (hi : i < 6+N) :
    i < 4 ∨ (∃ q < N, i = 4+q) ∨ i = 4+N ∨ i = 5+N := by
  by_cases hh : i < 4
  · exact Or.inl hh
  by_cases hm : i < 4+N
  · exact Or.inr (Or.inl ⟨i-4,by omega,by omega⟩)
  omega

def brrIndex : BRl → ℕ
  | .a => 0 | .b => 1 | .aDebus => 2 | .bDebus => 3 | .rel i => 4+(i-1)
  | .bussify => 4+N | .out => 5+N | _ => 0

theorem brr_index_get (i : ℕ) (hi : i < 6+N) :
    ((busRelationalRunDrawing as bs r L N aPort bPort).blocks[i]?).map (fun v => brrIndex N v.1) = some i := by
  rcases brr_index_cases N i hi with hh | ⟨q,hq,rfl⟩ | rfl | rfl
  · rw [brr_get_head as bs r L N aPort bPort i hh]
    interval_cases i <;> rfl
  · simp [brr_get_rel as bs r L N aPort bPort q hq,brrIndex]
  · rw [brr_get_pack as bs r L N aPort bPort]
    rfl
  · rw [brr_get_out as bs r L N aPort bPort]
    rfl

theorem brr_find (i : ℕ) (key : BRl) (p : Prim)
    (hb : (busRelationalRunDrawing as bs r L N aPort bPort).blocks[i]? = some (key,p)) :
    (busRelationalRunDrawing as bs r L N aPort bPort).blocks.toArray.findIdx? (·.1 = key) = some i := by
  obtain ⟨hi,hbi⟩ := List.getElem?_eq_some_iff.mp hb
  have hi' : i < 6+N := by simpa using hi
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi,by simpa using congrArg Prod.fst hbi,?_⟩
  intro j hj he
  have hjl : j < (busRelationalRunDrawing as bs r L N aPort bPort).blocks.length := by omega
  have hidx := brr_index_get as bs r L N aPort bPort i hi'
  rw [hb] at hidx
  simp only [Option.map_some,Option.some.injEq] at hidx
  have hidxj := brr_index_get as bs r L N aPort bPort j (by omega)
  simp only [List.getElem?_eq_getElem hjl,Option.map_some,Option.some.injEq] at hidxj
  have he' : ((busRelationalRunDrawing as bs r L N aPort bPort).blocks[j]'hjl).1 = key := by simpa using he
  rw [he',hidx] at hidxj
  omega

private theorem brr_mem_wires (w : Wire BRl) :
    w ∈ (busRelationalRunDrawing as bs r L N aPort bPort).wires ↔
      w = ⟨.a,1,.aDebus,1⟩ ∨ w = ⟨.b,1,.bDebus,1⟩ ∨
      (∃ i < N, w = ⟨.aDebus,aPort i+1,.rel (i+1),1⟩ ∨ w = ⟨.bDebus,bPort i+1,.rel (i+1),2⟩) ∨
      (∃ i < N, w = ⟨.rel (i+1),1,.bussify,i+1⟩) ∨ w = ⟨.bussify,1,.out,1⟩ := by
  simp [busRelationalRunDrawing,List.mem_flatMap,List.mem_map,List.mem_range]
  aesop

private def brrDriver : BRl → ℕ → Option (BRl × ℕ)
  | .aDebus,_ => some (.a,1) | .bDebus,_ => some (.b,1)
  | .rel i,j => if j=1 then some (.aDebus,aPort (i-1)+1) else some (.bDebus,bPort (i-1)+1)
  | .bussify,j => some (.rel j,1) | .out,_ => some (.bussify,1) | _,_ => none

private theorem brr_wire_spec (w : Wire BRl)
    (hw : w ∈ (busRelationalRunDrawing as bs r L N aPort bPort).wires) :
    brrDriver aPort bPort w.dst w.dp = some (w.src,w.sp) := by
  rcases (brr_mem_wires as bs r L N aPort bPort w).mp hw with rfl|rfl|⟨i,hi,rfl|rfl⟩|⟨i,hi,rfl⟩|rfl <;>
    simp [brrDriver]

private theorem brr_driver (w : Wire BRl)
    (hw : w ∈ (busRelationalRunDrawing as bs r L N aPort bPort).wires) :
    (busRelationalRunDrawing as bs r L N aPort bPort).driver w.dst w.dp = some (w.src,w.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro v hv hd hp
  have h := brr_wire_spec as bs r L N aPort bPort v hv
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (brr_wire_spec as bs r L N aPort bPort w hw))

theorem brr_driver_a : (busRelationalRunDrawing as bs r L N aPort bPort).driver .aDebus 1 = some (.a,1) := by
  apply brr_driver as bs r L N aPort bPort ⟨.a,1,.aDebus,1⟩
  simp [brr_mem_wires]

theorem brr_driver_b : (busRelationalRunDrawing as bs r L N aPort bPort).driver .bDebus 1 = some (.b,1) := by
  apply brr_driver as bs r L N aPort bPort ⟨.b,1,.bDebus,1⟩
  simp [brr_mem_wires]

theorem brr_driver_rel_a (i : ℕ) (hi : i < N) :
    (busRelationalRunDrawing as bs r L N aPort bPort).driver (.rel (i+1)) 1 = some (.aDebus,aPort i+1) := by
  apply brr_driver as bs r L N aPort bPort ⟨.aDebus,aPort i+1,.rel (i+1),1⟩
  exact (brr_mem_wires as bs r L N aPort bPort _).mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,Or.inl rfl⟩)))

theorem brr_driver_rel_b (i : ℕ) (hi : i < N) :
    (busRelationalRunDrawing as bs r L N aPort bPort).driver (.rel (i+1)) 2 = some (.bDebus,bPort i+1) := by
  apply brr_driver as bs r L N aPort bPort ⟨.bDebus,bPort i+1,.rel (i+1),2⟩
  exact (brr_mem_wires as bs r L N aPort bPort _).mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,Or.inr rfl⟩)))

theorem brr_driver_pack (i : ℕ) (hi : i < N) :
    (busRelationalRunDrawing as bs r L N aPort bPort).driver .bussify (i+1) = some (.rel (i+1),1) := by
  apply brr_driver as bs r L N aPort bPort ⟨.rel (i+1),1,.bussify,i+1⟩
  exact (brr_mem_wires as bs r L N aPort bPort _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))

theorem brr_driver_out : (busRelationalRunDrawing as bs r L N aPort bPort).driver .out 1 = some (.bussify,1) := by
  apply brr_driver as bs r L N aPort bPort ⟨.bussify,1,.out,1⟩
  simp [brr_mem_wires]

theorem brr_runPrim (i : ℕ) (key : BRl) (prim : Prim)
    (hb : (busRelationalRunDrawing as bs r L N aPort bPort).blocks[i]? = some (key,prim)) :
    runPrim (busRelationalRunDrawing as bs r L N aPort bPort) i = prim := by
  simp [runPrim,hb]

theorem brr_find_list (i : ℕ) (key : BRl) (prim : Prim)
    (hb : (busRelationalRunDrawing as bs r L N aPort bPort).blocks[i]? = some (key,prim)) :
    (busRelationalRunDrawing as bs r L N aPort bPort).blocks.findIdx? (·.1 = key) = some i := by
  simpa using brr_find as bs r L N aPort bPort i key prim hb

theorem brr_row (i : ℕ) (key : BRl) (prim : Prim)
    (hb : (busRelationalRunDrawing as bs r L N aPort bPort).blocks[i]? = some (key,prim)) :
    (runDrivers (busRelationalRunDrawing as bs r L N aPort bPort))[i]? = some
      (((List.range prim.arity).map fun j => do
        let (src,q) ← (busRelationalRunDrawing as bs r L N aPort bPort).driver key (j+1)
        let k ← (busRelationalRunDrawing as bs r L N aPort bPort).blocks.toArray.findIdx? (·.1 = src)
        pure (k,q)).toArray) := by
  unfold runDrivers
  rw [Array.getElem?_map]
  simp only [List.getElem?_toArray,hb,Option.map_some]

theorem brr_drivers_head (i : ℕ) (hi : i < 4) :
    (runDrivers (busRelationalRunDrawing as bs r L N aPort bPort))[i]? =
      #[#[],#[],#[some (0,1)],#[some (1,1)]][i]? := by
  have ha := brr_find_list as bs r L N aPort bPort 0 _ _ (brr_get_head as bs r L N aPort bPort 0 (by omega))
  have hb := brr_find_list as bs r L N aPort bPort 1 _ _ (brr_get_head as bs r L N aPort bPort 1 (by omega))
  interval_cases i
  all_goals rw [brr_row as bs r L N aPort bPort _ _ _ (brr_get_head as bs r L N aPort bPort _ (by omega))]
  all_goals simp [Prim.arity,busRelationalRunSplit,debusPrim,brr_driver_a,brr_driver_b,ha,hb]

theorem brr_drivers_rel (i : ℕ) (hi : i < N) :
    (runDrivers (busRelationalRunDrawing as bs r L N aPort bPort))[4+i]? =
      some #[some (2,aPort i+1),some (3,bPort i+1)] := by
  have ha := brr_find_list as bs r L N aPort bPort 2 _ _ (brr_get_head as bs r L N aPort bPort 2 (by omega))
  have hb := brr_find_list as bs r L N aPort bPort 3 _ _ (brr_get_head as bs r L N aPort bPort 3 (by omega))
  rw [brr_row as bs r L N aPort bPort _ _ _ (brr_get_rel as bs r L N aPort bPort i hi)]
  simp [Prim.arity,
    show List.range 2 = [0,1] from rfl,brr_driver_rel_a,brr_driver_rel_b,hi,ha,hb]

theorem brr_drivers_pack :
    (runDrivers (busRelationalRunDrawing as bs r L N aPort bPort))[4+N]? =
      some ((List.range N).toArray.map fun i => some (4+i,1)) := by
  rw [brr_row as bs r L N aPort bPort _ _ _ (brr_get_pack as bs r L N aPort bPort)]
  simp only [bussifyPrim,Prim.arity,List.map_toArray]
  congr 1
  apply Array.ext
  · simp
  · intro i hi hj
    have hi' : i < N := by simpa using hi
    have hf := brr_find_list as bs r L N aPort bPort (4+i) _ _
      (brr_get_rel as bs r L N aPort bPort i hi')
    simp [brr_driver_pack as bs r L N aPort bPort i hi',hf]

theorem brr_drivers_out :
    (runDrivers (busRelationalRunDrawing as bs r L N aPort bPort))[5+N]? = some #[some (4+N,1)] := by
  have hf := brr_find_list as bs r L N aPort bPort (4+N) _ _ (brr_get_pack as bs r L N aPort bPort)
  rw [brr_row as bs r L N aPort bPort _ _ _ (brr_get_out as bs r L N aPort bPort)]
  simp [Prim.arity,List.range_succ,brr_driver_out,hf]

private theorem brr_mem_blocks (as bs : List BusExpandLane) (r : BusRelation) (L N : ℕ) (aPort bPort : ℕ → ℕ)
    (v : BRl × Prim) : v ∈ (busRelationalRunDrawing as bs r L N aPort bPort).blocks ↔
      v = (.a,.inport 1) ∨ v = (.b,.inport 2) ∨ v = (.aDebus,busRelationalRunSplit as) ∨
      v = (.bDebus,busRelationalRunSplit bs) ∨
      (∃ i < N, v = (.rel (i+1),.relational r.mode L)) ∨
      v = (.bussify,bussifyPrim N) ∨ v = (.out,.outport 1) := by
  simp [busRelationalRunDrawing, List.mem_map, List.mem_range]
  aesop

theorem busRelationalRunDrawing_clean (as bs : List BusExpandLane) (r : BusRelation) (L N : ℕ) (aPort bPort : ℕ → ℕ) :
    (busRelationalRunDrawing as bs r L N aPort bPort).clean = busRelationalRunDrawing as bs r L N aPort bPort := by
  apply Netlist.clean_eq_self
  · intro vtx p hb j hj
    rcases (brr_mem_blocks as bs r L N aPort bPort _).mp hb with h|h|h|h|⟨i,hi,h⟩|h|h <;> cases h
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [busRelationalRunSplit, debusPrim, Prim.arity] using hj
      subst j
      simp [brr_driver_a]
    · have : j = 0 := by simpa [busRelationalRunSplit, debusPrim, Prim.arity] using hj
      subst j
      simp [brr_driver_b]
    · have : j = 0 ∨ j = 1 := by simp [Prim.arity] at hj; omega
      rcases this with rfl | rfl <;> simp [brr_driver_rel_a, brr_driver_rel_b, hi]
    · have hj' : j < N := by simpa [bussifyPrim, Prim.arity] using hj
      simp [brr_driver_pack, hj']
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [brr_driver_out]
  · intro vtx p hb
    rcases (brr_mem_blocks as bs r L N aPort bPort _).mp hb with h|h|h|h|⟨i,hi,h⟩|h|h <;> cases h
    · exact ⟨⟨.a,1,.aDebus,1⟩, by simp [busRelationalRunDrawing], by simp⟩
    · exact ⟨⟨.b,1,.bDebus,1⟩, by simp [busRelationalRunDrawing], by simp⟩
    · exact ⟨⟨.a,1,.aDebus,1⟩, by simp [busRelationalRunDrawing], by simp⟩
    · exact ⟨⟨.b,1,.bDebus,1⟩, by simp [busRelationalRunDrawing], by simp⟩
    · refine ⟨⟨.rel (i+1),1,.bussify,i+1⟩, ?_, by simp⟩
      exact (brr_mem_wires as bs r L N aPort bPort _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
    · exact ⟨⟨.bussify,1,.out,1⟩, by simp [busRelationalRunDrawing], by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩, by simp [busRelationalRunDrawing], by simp⟩

theorem brr_collect (T : ℕ) (st : RunState) :
    runCollect (busRelationalRunDrawing as bs r L N aPort bPort) T st =
      #[((st[5+N]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  have hz (n : ℕ) : (List.replicate n (0 : ℕ)).foldl max 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  have he : 1+N+1+1+1+1 = 5+N := by omega
  simp [runCollect,busRelationalRunDrawing,busRelationalRunSplit,debusPrim,bussifyPrim,
    List.map_map,Function.comp_def,List.foldl_append,hz,List.findIdx?_cons,he]

end Casper.Blocks
