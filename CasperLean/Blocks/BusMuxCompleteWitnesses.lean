import CasperLean.Blocks.BusMuxComplete
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busMuxSingleWitnessInputs (T : ℕ) : Array BdeStream :=
  #[Array.replicate (T+1) (some ⟨{w:=2},2⟩),
    Array.replicate (T+1) (some ⟨{w:=4},12⟩)]

theorem busMux_single_witness_comb (T t : ℕ) (ht : t ≤ T) :
    busMuxSingleCombSpec [1,2] (busMuxSingleWitnessInputs T) t=some ⟨{w:=2},2⟩ := by
  have hs : busMuxRaw (busMuxSingleWitnessInputs T) 0 t=some ⟨{w:=2},2⟩ := by
    simp [busMuxRaw,busMuxSingleWitnessInputs,show t<T+1 by omega]
  have hd : busMuxRaw (busMuxSingleWitnessInputs T) 1 t=some ⟨{w:=4},12⟩ := by
    simp [busMuxRaw,busMuxSingleWitnessInputs,show t<T+1 by omega]
  unfold busMuxSingleCombSpec
  rw [hs,hd]
  decide

/-- Legal fan-in2 with unequal positive field widths, surplus raw selector/data
width, nonzero promoted payload, all latencies and actual public delivery. -/
theorem busMux_single_productive_witness (L fuel : ℕ) :
    ((Netlist.sem fuel (busMux (busMuxParams 1 [1,2] L false))
      (busMuxSingleWitnessInputs L) L)[0]?.bind (·[L]?)).getD none=some ⟨{w:=2},2⟩ := by
  have hd := busMux_single_delivery [1,2] L 0 false (by decide)
    (by intro w hw; simp at hw; omega) fuel L (busMuxSingleWitnessInputs L) (by omega)
    ⟨{w:=2},2⟩ ⟨{w:=2},2⟩
    (busMux_single_witness_comb L 0 (by omega)) (by simpa using busMux_single_witness_comb L L (by omega))
  simpa [busPackOptional,Casper.concat] using hd

/-- This family is neither a wire nor a zero-output function. -/
theorem busMux_single_nonidentity :
    (some (⟨{w:=2},2⟩ : TV)) ≠ (some ⟨{w:=4},12⟩) ∧
      (some (⟨{w:=2},2⟩ : TV)) ≠ (some ⟨{w:=2},0⟩) := by decide

def busMuxMultiWitnessInputs (T : ℕ) : Array BdeStream :=
  #[Array.replicate (T+1) (some ⟨{w:=3},0⟩),
    Array.replicate (T+1) (some ⟨{w:=2},2⟩),
    Array.replicate (T+1) (some ⟨{w:=2},0⟩),
    Array.replicate (T+1) (some ⟨{w:=2},0⟩)]

theorem busMux_multi_witness_comb (T t : ℕ) (ht : t ≤ T) :
    busMuxMultiCombSpec 3 [1] (busMuxMultiWitnessInputs T) 0 t=some ⟨{w:=1},1⟩ := by
  have hr : ∀k<4,busMuxRaw (busMuxMultiWitnessInputs T) k t=
      ([some ⟨{w:=3},0⟩,some ⟨{w:=2},2⟩,some ⟨{w:=2},0⟩,some ⟨{w:=2},0⟩] : List (Option TV)).getD k none := by
    intro k hk
    interval_cases k <;> simp [busMuxRaw,busMuxMultiWitnessInputs,show t<T+1 by omega]
  unfold busMuxMultiCombSpec
  simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil]
  rw [hr 0 (by decide),hr 1 (by decide),hr 2 (by decide),hr 3 (by decide)]
  decide

/-- Non-power-of-two legal fan-in3 and surplus actual input widths. -/
theorem busMux_multi_productive_witness (L fuel : ℕ) :
    ((Netlist.sem fuel (busMux (busMuxParams 3 [1] L false))
      (busMuxMultiWitnessInputs L) L)[0]?.bind (·[L]?)).getD none=some ⟨{w:=1},1⟩ := by
  have hd := busMux_multi_delivery 3 [1] L 0 false (by decide)
    (by intro w hw; simp at hw; omega) (by decide) fuel L (busMuxMultiWitnessInputs L) (by omega)
    (fun _ => ⟨{w:=1},1⟩) (fun _ => ⟨{w:=1},1⟩)
    (by
      intro q hq
      have hq0 : q=0 := by simpa using hq
      subst q
      exact busMux_multi_witness_comb L 0 (by omega))
    (by
      intro q hq
      have hq0 : q=0 := by simpa using hq
      subst q
      simpa using busMux_multi_witness_comb L L (by omega))
  simpa [busPackOptional,Casper.concat] using hd

/-- The unused code3 of fan-in3 is kept explicit in the total Lean extension.
The installed vendor help does not specify hardware fallback for that code. -/
theorem busMux_unused_code_witness :
    muxSelectUnsigned (some ⟨{w:=2},3⟩)
      [some ⟨{w:=1},1⟩,some ⟨{w:=1},0⟩,some ⟨{w:=1},1⟩]=none := by decide

/-- Static admissibility has nonempty inhabitants in both source drawing modes. -/
theorem busMux_admissible_witness (L : ℕ) :
    (∃r,busMuxFullResolve (busMuxParams 1 [1,2] L false)=.ok (some r) ∧ BusMuxDocumentedFanIn r) ∧
    (∃r,busMuxFullResolve (busMuxParams 3 [1] L false)=.ok (some r) ∧ BusMuxDocumentedFanIn r) := by
  constructor <;> (refine ⟨_,rfl,?_⟩; simp [BusMuxDocumentedFanIn,busMuxParams] <;> decide)
end Casper.Blocks
