import CasperLean.Blocks.BusScaleCompleteShapes

namespace Casper.Blocks
open Casper.HW

/-- Every positive valid effective configuration has a legal bounded input word
and produces a present public result at every chosen clock. -/
theorem busScale_effective_productive (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ l∈ls,l.Valid) (misc : Bool) (T t : ℕ) (ht : t≤T) :
    ∃ v y : TV, 0<v.ty.w ∧ v.bits<2^v.ty.w ∧
      (((busScaleEffective ls misc).run
        #[(List.range (T+1)).toArray.map (fun _=>some v)] T)[0]?.bind (·[t]?)).getD none=some y ∧
      BusScaleWord (busScaleWidths ls).sum v y := by
  have hw : 0<(busScaleWidths ls).sum := by
    cases ls with
    | nil => simp at hn
    | cons a as =>
      have ha := (hv a (by simp)).1
      simp only [busScaleWidths,List.map_cons,List.sum_cons]
      omega
  let v : TV := ⟨{w:=(busScaleWidths ls).sum},0⟩
  have hx : ((#[(List.range (T+1)).toArray.map (fun _=>some v)])[0]?.bind (·[t]?)).getD none=some v := by
    simp [show t<T+1 by omega]
  have he := busScale_sem_value ls false misc hn hv 0 T t
    #[(List.range (T+1)).toArray.map (fun _=>some v)] v ht (by simp [v,busScaleExpanded]) hx
  rw [busScale_generate ls false misc hn] at he
  refine ⟨v,⟨{w:=(busScaleWidths ls).sum},0⟩,hw,by simp [v],?_,?_⟩
  · simpa [Netlist.sem,busScaleEffective,busScaleExpanded,busScaleOutput,v] using he
  · simpa [v] using busScale_word (busScaleWidths ls).sum v

/-- A useful nonidentity witness for EVERY scale factor: packing changes signed
numeric -1 into unsigned3. The raw payload stays3 exactly as source requires. -/
theorem busScale_effective_nonidentity (factor : ℤ) :
    let ls : List BusScaleLane := [⟨⟨2,0,true⟩,factor⟩]
    let v : TV := ⟨{w:=2,arith:=.signed},3⟩
    (((busScaleEffective ls false).run #[#[some v]] 0)[0]?.bind (·[0]?)).getD none=
      some ⟨{w:=2},3⟩ ∧ v.val≠(⟨{w:=2},3⟩:TV).val := by
  dsimp only
  have he := busScale_sem_value [⟨⟨2,0,true⟩,factor⟩] false false (by simp)
    (by intro l hl; simp only [List.mem_singleton] at hl; subst l; norm_num [BusScaleLane.Valid,BusExpandLane.Valid]) 0 0 0
    #[#[some (⟨{w:=2,arith:=.signed},3⟩:TV)]] ⟨{w:=2,arith:=.signed},3⟩
    (by omega) (by rfl) (by rfl)
  rw [busScale_generate _ false false (by simp)] at he
  constructor
  · simpa [Netlist.sem,busScaleEffective,busScaleExpanded,busScaleOutput,busScaleWidths] using he
  · decide

end Casper.Blocks
