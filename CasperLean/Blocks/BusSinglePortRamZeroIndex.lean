/- Indexed original creation order and forward dependencies of the banked RAM. -/
import CasperLean.Blocks.BusSinglePortRamZeroStructure
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busSpramZeroIndex (p : BusSinglePortRamZeroP) (word : ℕ) : BSR → ℕ :=
  let a := if p.async then 1 else 0
  let m := if p.misc then 1 else 0
  let n := busSpramZeroCount p word
  fun key => match key with
  | .addr => 0 | .din => 1 | .we => 2 | .en => 3 | .misci => 3+a
  | .repAddr => 3+a+m | .ddin => 4+a+m | .repWe => 5+a+m | .repEn => 6+a+m
  | .debusAddr => 6+2*a+m | .debusDin => 7+2*a+m | .debusWe => 8+2*a+m
  | .debusEn => 9+2*a+m | .dmisc0 => 9+3*a+m
  | .bram i => 9+3*a+2*m+i
  | .den => 9+3*a+2*m+n | .dmisc1 => 9+4*a+2*m+n
  | .bussify => 9+4*a+3*m+n | .dout => 10+4*a+3*m+n
  | .dvalid => 11+4*a+3*m+n | .misco => 11+5*a+3*m+n

theorem busSpramZeroNodes_length (p : BusSinglePortRamZeroP) (word : ℕ) :
    (busSpramZeroNodes p word).length=
      11+5*(if p.async then 1 else 0)+4*(if p.misc then 1 else 0)+busSpramZeroCount p word := by
  cases ha : p.async <;> cases hm : p.misc <;> simp [busSpramZeroNodes,ha,hm] <;> omega

theorem busSpramZeroNodes_nodup (p : BusSinglePortRamZeroP) (word : ℕ) :
    (busSpramZeroNodes p word).Nodup := by
  have hi : Function.Injective BSR.bram := fun _ _ h => BSR.bram.inj h
  have hn := List.Nodup.map hi (List.nodup_range (n:=busSpramZeroCount p word))
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [busSpramZeroNodes,ha,hm,List.nodup_append,hn]

set_option maxHeartbeats 800000 in
theorem busSpramZeroIndex_get (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR)
    (hk : key∈busSpramZeroNodes p word) :
    (busSpramZeroNodes p word)[busSpramZeroIndex p word key]?=some key := by
  cases ha : p.async <;> cases hm : p.misc <;> cases key <;>
    simp_all [busSpramZeroNodes,busSpramZeroIndex]
  all_goals rw [Nat.add_comm]
  all_goals simp_all [List.getElem?_append]

theorem busSpramZeroIndex_bound (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR)
    (hk : key∈busSpramZeroNodes p word) :
    busSpramZeroIndex p word key<(busSpramZeroNodes p word).length :=
  (List.getElem?_eq_some_iff.mp (busSpramZeroIndex_get p word key hk)).1

theorem busSpramZeroNode_index (p : BusSinglePortRamZeroP) (word i : ℕ)
    (hi : i<(busSpramZeroNodes p word).length) :
    busSpramZeroIndex p word (busSpramZeroNodes p word)[i]=i := by
  have hk := List.getElem_mem hi
  obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp
    (busSpramZeroIndex_get p word (busSpramZeroNodes p word)[i] hk)
  exact (busSpramZeroNodes_nodup p word).getElem_inj_iff.mp he

/-- Every source of a drawn node is itself drawn strictly earlier. -/
theorem busSpramZeroDeps_before (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR)
    (hk : key∈busSpramZeroNodes p word) (d : BSR × ℕ)
    (hd : d∈busSpramZeroDeps p word key) :
    d.1∈busSpramZeroNodes p word ∧ busSpramZeroIndex p word d.1<busSpramZeroIndex p word key := by
  cases ha : p.async <;> cases hm : p.misc <;> cases key <;>
    simp [busSpramZeroNodes,busSpramZeroDeps,ha,hm] at hk hd
  all_goals first
    | (obtain ⟨i,hi,rfl⟩ := hd; constructor
       · simp [busSpramZeroNodes,ha,hm,hi]
       · simp [busSpramZeroIndex,ha,hm]; omega)
    | (rcases hd with rfl | rfl | rfl | rfl <;>
        simp [busSpramZeroNodes,busSpramZeroIndex,ha,hm] <;> omega)

theorem busSpramZeroRaw_get (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR)
    (hk : key∈busSpramZeroNodes p word) :
    (busSpramZeroRaw p word).blocks[busSpramZeroIndex p word key]?=
      some (key,busSpramZeroPrim p word key) := by
  simp [busSpramZeroRaw,busSpramZeroIndex_get p word key hk]

theorem busSpramZeroRaw_find (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR)
    (hk : key∈busSpramZeroNodes p word) :
    (busSpramZeroRaw p word).blocks.toArray.findIdx? (fun b => b.1=key)=
      some (busSpramZeroIndex p word key) := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (busSpramZeroRaw_get p word key hk)
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi,?_,?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hb := busSpramZeroIndex_bound p word key hk
    have hjn : j<(busSpramZeroNodes p word).length := by omega
    have hkey : (busSpramZeroNodes p word)[j]=key := by
      simpa [busSpramZeroRaw] using hjmatch
    have hidx := busSpramZeroNode_index p word j hjn
    rw [hkey] at hidx
    omega

theorem busSpramZeroRaw_runPrim (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR)
    (hk : key∈busSpramZeroNodes p word) :
    runPrim (busSpramZeroRaw p word) (busSpramZeroIndex p word key)=busSpramZeroPrim p word key := by
  simp [runPrim,busSpramZeroRaw_get p word key hk]

theorem busSpramZeroRaw_runDrivers (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR)
    (hk : key∈busSpramZeroNodes p word) :
    (runDrivers (busSpramZeroRaw p word))[busSpramZeroIndex p word key]?=
      some ((busSpramZeroDeps p word key).toArray.map fun d => some (busSpramZeroIndex p word d.1,d.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,
    busSpramZeroRaw_get p word key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [busSpramZeroDeps_arity]
  · intro j hj hj'
    have hjd : j<(busSpramZeroDeps p word key).length := by simpa using hj'
    have hmem := (busSpramZeroDeps_before p word key hk
      (busSpramZeroDeps p word key)[j] (List.getElem_mem hjd)).1
    have hf : (busSpramZeroRaw p word).blocks.findIdx?
        (fun b => b.1=(busSpramZeroDeps p word key)[j].1)=
        some (busSpramZeroIndex p word (busSpramZeroDeps p word key)[j].1) := by
      simpa using busSpramZeroRaw_find p word _ hmem
    simp [busSpramZeroRaw_driver p word key hk j hjd,hf]

end Casper.Blocks
