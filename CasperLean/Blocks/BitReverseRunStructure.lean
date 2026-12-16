/- Indexed graph of the original generated bit_reverse drawing. -/
import CasperLean.Blocks.BitReverseProofs
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def bitReverseRunIndex : BRev → ℕ
  | .inp => 0 | .out => 1 | .concat => 2 | .bit i => 3+i

@[simp] theorem bitReverseRun_length (n : ℕ) : (bitReverseDrawing n).blocks.length = 3+n := by
  simp [bitReverseDrawing]
  omega

theorem bitReverseRun_get_in (n : ℕ) : (bitReverseDrawing n).blocks[0]? = some (.inp,.inport 1) := rfl
theorem bitReverseRun_get_out (n : ℕ) : (bitReverseDrawing n).blocks[1]? = some (.out,.outport 1) := rfl
theorem bitReverseRun_get_concat (n : ℕ) : (bitReverseDrawing n).blocks[2]? = some (.concat,.concat n) := rfl

theorem bitReverseRun_get_bit (n i : ℕ) (hi : i<n) :
    (bitReverseDrawing n).blocks[3+i]? = some (.bit i,.sliceL 1 i false) := by
  rw [show 3+i=i+3 by omega]
  simp [bitReverseDrawing,hi]

theorem bitReverseRun_index_cases (n i : ℕ) (hi : i<3+n) :
    i=0 ∨ i=1 ∨ i=2 ∨ ∃ q<n, i=3+q := by
  by_cases h : i<3
  · omega
  · exact Or.inr (Or.inr (Or.inr ⟨i-3,by omega,by omega⟩))

theorem bitReverseRun_index_get (n i : ℕ) (hi : i<3+n) :
    ((bitReverseDrawing n).blocks[i]?).map (fun v => bitReverseRunIndex v.1) = some i := by
  rcases bitReverseRun_index_cases n i hi with rfl|rfl|rfl|⟨q,hq,rfl⟩
  · rw [bitReverseRun_get_in]; rfl
  · rw [bitReverseRun_get_out]; rfl
  · rw [bitReverseRun_get_concat]; rfl
  · rw [bitReverseRun_get_bit n q hq]; rfl

theorem bitReverseRun_find (n i : ℕ) (key : BRev) (prim : Prim)
    (hb : (bitReverseDrawing n).blocks[i]? = some (key,prim)) :
    (bitReverseDrawing n).blocks.toArray.findIdx? (·.1 = key) = some i := by
  obtain ⟨hi,hbi⟩ := List.getElem?_eq_some_iff.mp hb
  have hi' : i < 3+n := by simpa using hi
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi,by simpa using congrArg Prod.fst hbi,?_⟩
  intro j hj he
  have hjl : j < (bitReverseDrawing n).blocks.length := by omega
  have hidx := bitReverseRun_index_get n i hi'
  rw [hb] at hidx
  simp only [Option.map_some,Option.some.injEq] at hidx
  have hidxj := bitReverseRun_index_get n j (by omega)
  simp only [List.getElem?_eq_getElem hjl,Option.map_some,Option.some.injEq] at hidxj
  have he' : ((bitReverseDrawing n).blocks[j]'hjl).1 = key := by simpa using he
  rw [he',hidx] at hidxj
  omega

theorem bitReverseRun_prim (n i : ℕ) (key : BRev) (prim : Prim)
    (hb : (bitReverseDrawing n).blocks[i]? = some (key,prim)) :
    runPrim (bitReverseDrawing n) i = prim := by simp [runPrim,hb]

private theorem br_mem_wires (n : ℕ) (v : Wire BRev) : v ∈ (bitReverseDrawing n).wires ↔
    (∃ i<n, v = ⟨.inp,1,.bit i,1⟩ ∨ v = ⟨.bit i,1,.concat,i+1⟩) ∨
      v = ⟨.concat,1,.out,1⟩ := by
  simp [bitReverseDrawing,List.mem_flatMap,List.mem_range]

private def brDriver : BRev → ℕ → Option (BRev × ℕ)
  | .bit _, _ => some (.inp,1)
  | .concat, j => some (.bit (j-1),1)
  | .out, _ => some (.concat,1)
  | _, _ => none

private theorem br_wire_spec (n : ℕ) (v : Wire BRev) (hv : v ∈ (bitReverseDrawing n).wires) :
    brDriver v.dst v.dp = some (v.src,v.sp) := by
  rcases (br_mem_wires n v).mp hv with ⟨i,_,rfl|rfl⟩|rfl <;> simp [brDriver]

private theorem br_driver (n : ℕ) (v : Wire BRev) (hv : v ∈ (bitReverseDrawing n).wires) :
    (bitReverseDrawing n).driver v.dst v.dp = some (v.src,v.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hv
  intro v' hv' hd hp
  have h := br_wire_spec n v' hv'
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (br_wire_spec n v hv))

theorem bitReverseRun_driver_out (n : ℕ) :
    (bitReverseDrawing n).driver .out 1 = some (.concat,1) := by
  apply br_driver n ⟨.concat,1,.out,1⟩
  simp [bitReverseDrawing]

theorem bitReverseRun_driver_concat (n i : ℕ) (hi : i<n) :
    (bitReverseDrawing n).driver .concat (i+1) = some (.bit i,1) := by
  apply br_driver n ⟨.bit i,1,.concat,i+1⟩
  exact (br_mem_wires n _).mpr (Or.inl ⟨i,hi,Or.inr rfl⟩)

theorem bitReverseRun_driver_bit (n i : ℕ) (hi : i<n) :
    (bitReverseDrawing n).driver (.bit i) 1 = some (.inp,1) := by
  apply br_driver n ⟨.inp,1,.bit i,1⟩
  exact (br_mem_wires n _).mpr (Or.inl ⟨i,hi,Or.inl rfl⟩)

theorem bitReverseRun_row (n i : ℕ) (key : BRev) (prim : Prim)
    (hb : (bitReverseDrawing n).blocks[i]? = some (key,prim)) :
    (runDrivers (bitReverseDrawing n))[i]? = some
      (((List.range prim.arity).map fun j => do
        let (src,q) ← (bitReverseDrawing n).driver key (j+1)
        let k ← (bitReverseDrawing n).blocks.toArray.findIdx? (·.1 = src)
        pure (k,q)).toArray) := by
  unfold runDrivers
  rw [Array.getElem?_map]
  simp only [List.getElem?_toArray,hb,Option.map_some]

theorem bitReverseRun_drivers_in (n : ℕ) :
    (runDrivers (bitReverseDrawing n))[0]? = some #[] := by
  rw [bitReverseRun_row n _ _ _ (bitReverseRun_get_in n)]; rfl

theorem bitReverseRun_drivers_out (n : ℕ) :
    (runDrivers (bitReverseDrawing n))[1]? = some #[some (2,1)] := by
  rw [bitReverseRun_row n _ _ _ (bitReverseRun_get_out n)]
  have hf : (bitReverseDrawing n).blocks.findIdx? (·.1 = .concat) = some 2 := by
    simpa using bitReverseRun_find n _ _ _ (bitReverseRun_get_concat n)
  simp [Prim.arity,List.range_succ,bitReverseRun_driver_out,hf]

theorem bitReverseRun_drivers_bit (n i : ℕ) (hi : i<n) :
    (runDrivers (bitReverseDrawing n))[3+i]? = some #[some (0,1)] := by
  rw [bitReverseRun_row n _ _ _ (bitReverseRun_get_bit n i hi)]
  have hf : (bitReverseDrawing n).blocks.findIdx? (·.1 = .inp) = some 0 := by
    simpa using bitReverseRun_find n _ _ _ (bitReverseRun_get_in n)
  simp [Prim.arity,List.range_succ,bitReverseRun_driver_bit n i hi,hf]

theorem bitReverseRun_drivers_concat (n : ℕ) :
    (runDrivers (bitReverseDrawing n))[2]? = some ((List.range n).toArray.map fun i => some (3+i,1)) := by
  rw [bitReverseRun_row n _ _ _ (bitReverseRun_get_concat n)]
  simp only [Prim.arity,List.map_toArray]
  congr 1
  apply Array.ext
  · simp
  · intro i hi hj
    have hi' : i<n := by simpa using hi
    have hf : (bitReverseDrawing n).blocks.findIdx? (·.1 = .bit i) = some (3+i) := by
      simpa using bitReverseRun_find n _ _ _ (bitReverseRun_get_bit n i hi')
    simp [bitReverseRun_driver_concat n i hi',hf]

end Casper.Blocks
