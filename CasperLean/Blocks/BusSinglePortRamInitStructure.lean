/- Cleanup and exported source shape are independent of bank initialization. -/
import CasperLean.Blocks.BusSinglePortRamInitGraph

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def inputNext : BSR → BSR
  | .addr => .repAddr | .din => .ddin | .we => .repWe | .en => .repEn
  | .misci => .dmisc0 | _ => .dout

private theorem inputConnected (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (_hn : 0<busSpramZeroCount p word) (key : BSR)
    (hk : key∈busSpramZeroNodes p word) (hz : (busSpramInitPrim p word init key).arity=0) :
    (⟨key,1,inputNext key,1⟩ : Wire BSR)∈busSpramZeroWires p word := by
  cases ha : p.async <;> cases hm : p.misc <;> cases key <;>
    simp_all [busSpramZeroNodes,busSpramZeroPrim,busSpramZeroRep,busSpramZeroEqual,
      busSpramZeroDataExpand,busSpramZeroRam,bussifyPrim,Prim.arity,
      busSpramZeroWires,inputNext,busSpramInitPrim,busSpramInitRam]

/-- Cleanup keeps every node of the nonempty source drawing, including optional controls. -/
theorem busSpramInitRaw_clean (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (hn : 0<busSpramZeroCount p word) :
    (busSpramInitRaw p word init).clean=busSpramInitRaw p word init := by
  apply clean_eq_self
  · intro key prim hp j hj
    obtain ⟨k,hk,hkp⟩ := List.mem_map.mp hp
    cases hkp
    have hj' : j<(busSpramZeroDeps p word key).length := by
      rwa [busSpramInitPrim_arity,← busSpramZeroDeps_arity] at hj
    change ((busSpramZeroRaw p word).driver key (j+1)).isSome=true
    rw [busSpramZeroRaw_driver p word key hk j hj']
    rfl
  · intro key prim hp
    obtain ⟨k,hk,hkp⟩ := List.mem_map.mp hp
    cases hkp
    by_cases hz : (busSpramInitPrim p word init key).arity=0
    · exact ⟨⟨key,1,inputNext key,1⟩,inputConnected p word init hn key hk hz,Or.inl rfl⟩
    · have hd : 0<(busSpramZeroDeps p word key).length := by
        rw [busSpramZeroDeps_arity]; rw [busSpramInitPrim_arity] at hz; omega
      let d := (busSpramZeroDeps p word key)[0]'hd
      refine ⟨⟨d.1,d.2,key,1⟩,?_,Or.inr rfl⟩
      change _ ∈ busSpramZeroWires p word
      rw [busSpramZeroWires_eq]
      exact List.mem_flatMap.mpr ⟨key,hk,List.mem_mapIdx.mpr ⟨0,hd,rfl⟩⟩

/-- The exported source block metadata is unchanged; only the semantic RAM
initial words differ. This excludes structured UserData, absent from Prim. -/
theorem busSpramInitPrim_metadata (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (key : BSR) :
    (busSpramInitPrim p word init key).kind=(busSpramZeroPrim p word key).kind ∧
    (busSpramInitPrim p word init key).params=(busSpramZeroPrim p word key).params := by
  cases key <;> cases ha : p.async <;>
    simp [busSpramInitPrim,busSpramInitRam,busSpramZeroPrim,busSpramZeroRam,
      Prim.kind,Prim.params,ha]

end Casper.Blocks
