/- Driver and cleanup proofs for the source's zero-initialized banked RAM. -/
import CasperLean.Blocks.BusSinglePortRamZero
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busSpramZeroDeps (p : BusSinglePortRamZeroP) (word : ℕ) : BSR → List (BSR × ℕ)
  | .addr | .din | .we | .en | .misci => []
  | .repAddr => [(.addr,1)] | .ddin => [(.din,1)] | .repWe => [(.we,1)]
  | .repEn => [(.en,1)] | .debusAddr => [(.repAddr,1)]
  | .debusDin => [(.ddin,1)] | .debusWe => [(.repWe,1)] | .debusEn => [(.repEn,1)]
  | .dmisc0 => [(.misci,1)]
  | .bram i => [(.debusAddr,busSpramZeroControlPort p word i),(.debusDin,i+1),
      (.debusWe,busSpramZeroControlPort p word i)] ++
      if p.async then [(.debusEn,busSpramZeroControlPort p word i)] else []
  | .den => [(.debusEn,busSpramZeroReplications p word)]
  | .dmisc1 => [(.dmisc0,1)]
  | .bussify => (List.range (busSpramZeroCount p word)).map fun i => (.bram i,1)
  | .dout => [(.bussify,1)] | .dvalid => [(.den,1)] | .misco => [(.dmisc1,1)]

def busSpramZeroIncoming (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR) : List (Wire BSR) :=
  (busSpramZeroDeps p word key).mapIdx fun j d => ⟨d.1,d.2,key,j+1⟩

private theorem mapIdx_map_range {α β : Type} (f : ℕ → α) (g : ℕ → α → β) (n : ℕ) :
    ((List.range n).map f).mapIdx g=(List.range n).map (fun i => g i (f i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

/-- The source wire order is exactly the ordered input list of each source node. -/
theorem busSpramZeroWires_eq (p : BusSinglePortRamZeroP) (word : ℕ) :
    busSpramZeroWires p word =
      (busSpramZeroNodes p word).flatMap (busSpramZeroIncoming p word) := by
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [busSpramZeroWires,busSpramZeroNodes,busSpramZeroIncoming,busSpramZeroDeps,
      ha,hm,List.flatMap_append,List.flatMap_map,
      List.mapIdx_cons,mapIdx_map_range,List.append_assoc]

theorem busSpramZeroDeps_arity (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR) :
    (busSpramZeroDeps p word key).length=(busSpramZeroPrim p word key).arity := by
  cases key <;> cases ha : p.async <;>
    simp [busSpramZeroDeps,busSpramZeroPrim,busSpramZeroRep,busSpramZeroEqual,
      busSpramZeroDataExpand,busSpramZeroRam,bussifyPrim,Prim.arity,ha]

/-- Every input of every drawn primitive has exactly its source-selected driver. -/
theorem busSpramZeroRaw_driver (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR)
    (hk : key ∈ busSpramZeroNodes p word) (j : ℕ)
    (hj : j<(busSpramZeroDeps p word key).length) :
    (busSpramZeroRaw p word).driver key (j+1)=some (busSpramZeroDeps p word key)[j] := by
  apply driver_of_unique
  · change _ ∈ busSpramZeroWires p word
    rw [busSpramZeroWires_eq]
    apply List.mem_flatMap.mpr
    refine ⟨key,hk,?_⟩
    exact List.mem_mapIdx.mpr ⟨j,hj,rfl⟩
  · intro w hw hd hp
    change w ∈ busSpramZeroWires p word at hw
    rw [busSpramZeroWires_eq] at hw
    obtain ⟨k,hk',hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp hw
    simp only at hd hp ⊢
    subst k
    have hij : i=j := by omega
    subst i
    rfl

theorem busSpramZeroRaw_prim (p : BusSinglePortRamZeroP) (word : ℕ) (key : BSR)
    (hk : key ∈ busSpramZeroNodes p word) :
    (busSpramZeroRaw p word).prim key=some (busSpramZeroPrim p word key) := by
  apply prim_of_unique
  · exact List.mem_map.mpr ⟨key,hk,rfl⟩
  · intro v hv he
    obtain ⟨k,hk',rfl⟩ := List.mem_map.mp hv
    simp only at he
    subst k
    rfl

private def inputNext : BSR → BSR
  | .addr => .repAddr | .din => .ddin | .we => .repWe | .en => .repEn
  | .misci => .dmisc0 | _ => .dout

private theorem inputConnected (p : BusSinglePortRamZeroP) (word : ℕ)
    (_hn : 0<busSpramZeroCount p word) (key : BSR)
    (hk : key∈busSpramZeroNodes p word) (hz : (busSpramZeroPrim p word key).arity=0) :
    (⟨key,1,inputNext key,1⟩ : Wire BSR)∈busSpramZeroWires p word := by
  cases ha : p.async <;> cases hm : p.misc <;> cases key <;>
    simp_all [busSpramZeroNodes,busSpramZeroPrim,busSpramZeroRep,busSpramZeroEqual,
      busSpramZeroDataExpand,busSpramZeroRam,bussifyPrim,Prim.arity,
      busSpramZeroWires,inputNext]

/-- Cleanup keeps every node of the nonempty source drawing, including optional controls. -/
theorem busSpramZeroRaw_clean (p : BusSinglePortRamZeroP) (word : ℕ)
    (hn : 0<busSpramZeroCount p word) :
    (busSpramZeroRaw p word).clean=busSpramZeroRaw p word := by
  apply clean_eq_self
  · intro key prim hp j hj
    obtain ⟨k,hk,hkp⟩ := List.mem_map.mp hp
    cases hkp
    have hj' : j<(busSpramZeroDeps p word key).length := by
      rwa [busSpramZeroDeps_arity]
    rw [busSpramZeroRaw_driver p word key hk j hj']
    rfl
  · intro key prim hp
    obtain ⟨k,hk,hkp⟩ := List.mem_map.mp hp
    cases hkp
    by_cases hz : (busSpramZeroPrim p word key).arity=0
    · exact ⟨⟨key,1,inputNext key,1⟩,inputConnected p word hn key hk hz,Or.inl rfl⟩
    · have hd : 0<(busSpramZeroDeps p word key).length := by
        rw [busSpramZeroDeps_arity]; omega
      let d := (busSpramZeroDeps p word key)[0]'hd
      refine ⟨⟨d.1,d.2,key,1⟩,?_,Or.inr rfl⟩
      change _ ∈ busSpramZeroWires p word
      rw [busSpramZeroWires_eq]
      exact List.mem_flatMap.mpr ⟨key,hk,List.mem_mapIdx.mpr ⟨0,hd,rfl⟩⟩

end Casper.Blocks
