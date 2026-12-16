/- Exact stage table counter address and the actual parsed shared cosin child. -/
import CasperLean.Blocks.CoeffGenStageSharedMask
import CasperLean.Blocks.CoeffGenTableAddressLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

structure CoeffGenStageControls (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ) where
  rst : ℕ → Bool
  en : ℕ → Bool
  reset_input : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s))
  enable_input : p.async=true → ∀ s≤T,
    (ins[1]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s))

def coeffGenStageContext (p : CoeffGenP) (stage : ℕ) (plan : CoeffGenTablePlan) : CGTableContext :=
  ⟨coeffGenStageParams p stage,plan,none⟩

def coeffGenStageTheta (p : CoeffGenP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (rst en : ℕ → Bool) : ℕ → ℕ := cgtAddressIndex (coeffGenStageContext p stage plan) rst en

/-- Successful stage plans have the source's in-order traversal and stage-sized address. -/
theorem coeffGenStage_plan_indices (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan) :
    plan.inorder=true ∧ plan.tableBits=stage-1 := by
  obtain ⟨pl,hpl,horder,hbits,_⟩ := coeffGenStage_plan p stage hs hf
  have hsame : pl=plan := Except.ok.inj (hpl.symm.trans hp)
  subst pl
  exact ⟨horder,hbits⟩

/-- The actual stage cosin address, with reset, async enable, and source bit reversal. -/
theorem coeffGenStage_address_value (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (t : ℕ) (ht : t≤T) :
    (cgtAddress (coeffGenStageContext p stage plan) ins T)[t]?.getD none =
      some ⟨{w:=stage-1},coeffGenStageTheta p stage plan controls.rst controls.en t⟩ := by
  have hb := (coeffGenStage_plan_indices p stage hs hf plan hp).2
  have hn : 0<plan.tableBits := by omega
  have h := cgtAddress_value (coeffGenStageContext p stage plan) ins T t ht hn controls.rst controls.en
    (fun s hst => controls.reset_input s (by omega))
    (by
      intro ha s hst
      apply controls.enable_input
      · simpa [coeffGenStageContext,coeffGenStageParams] using ha
      · omega)
  simpa [coeffGenStageTheta,coeffGenStageContext,hb] using h

/-- Every stage address fits the actual table width. -/
theorem coeffGenStage_theta_fits (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (rst en : ℕ → Bool) (t : ℕ) : coeffGenStageTheta p stage plan rst en t < 2^(stage-1) := by
  have hb := (coeffGenStage_plan_indices p stage hs hf plan hp).2
  simpa [coeffGenStageTheta,coeffGenStageContext,hb] using
    cgtAddressIndex_lt (coeffGenStageContext p stage plan) rst en t

def coeffGenStageCosinSources (p : CoeffGenP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (ins : Array CGTableStream) (T : ℕ) : List CGTableStream :=
  [cgtAddress (coeffGenStageContext p stage plan) ins T] ++
    if p.async ∧ p.misc then [cgtAt (cgtConcat (coeffGenStageContext p stage plan) ins T) T 0]
    else if p.async ∨ p.misc then [cgtInput ins T 1] else []

theorem coeffGenStage_cosinsource_address (p : CoeffGenP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (ins : Array CGTableStream) (T t : ℕ) :
    (((coeffGenStageCosinSources p stage plan ins T).toArray)[0]?.bind (·[t]?)).getD none =
      (cgtAddress (coeffGenStageContext p stage plan) ins T)[t]?.getD none := by
  cases ha : p.async <;> cases hm : p.misc <;> simp [coeffGenStageCosinSources,ha,hm]

/-- Actual library-node samples from the source's parsed shared cosin child. -/
theorem coeffGenStage_shared_lookup_sample (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (bram : String) (hbram : plan.cosinParams.lookup "bram"=some bram)
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "1")
    (ins : Array CGTableStream) (T t q : ℕ) (hq : q<2) :
    ((cgtCosin (coeffGenStageContext p stage plan) ins T)[q]?.bind (·[t]?)).getD none =
      ((Netlist.sem 64 (cosin (coeffGenStageSharedCosinP p stage bram))
        (coeffGenStageCosinSources p stage plan ins T).toArray T)[q]?.bind (·[t]?)).getD none := by
  unfold cgtCosin coeffGenTableLookup
  have hn : q < (if (coeffGenStageContext p stage plan).p.misc ∨ (coeffGenStageContext p stage plan).p.async then 3 else 2) := by
    cases ha : p.async <;> cases hm : p.misc <;>
      simp [coeffGenStageContext,coeffGenStageParams,ha,hm] <;> omega
  rw [run_lib_sample _ _ _ _ _ _ _ _ q t hn]
  simp only [coeffGenStageContext,coeffGenStageParams,coeffGenStageCosinSources,
    coeffGenStage_shared_cosin_sem p stage hs hf plan hp bram hbram hpack hstore]
  rfl

end Casper.Blocks
