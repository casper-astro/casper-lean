/- Actual arbitrary-stage coefficient output for the source's shared quarter-cycle RAM branch. -/
import CasperLean.Blocks.CoeffGenStageQuarterInputs
import CasperLean.Blocks.CosinRunQuarterSharedOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def coeffGenStageQuarterValue (p : CoeffGenP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (dist : Bool) (rst en : ℕ → Bool) (t : ℕ) : TV :=
  let child := coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageTheta p stage plan rst en
  ⟨{w:=2*p.coeffBitWidth},cosinRunQuarterSharedData child false theta t * 2^p.coeffBitWidth +
    cosinRunQuarterSharedData child true theta t⟩

/-- Each component comes from the original parsed cosin, RAM and controlled-invert runners. -/
theorem coeffGenStage_quarter_lookup_value (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (hbram : plan.cosinParams.lookup "bram"=some (if dist then "distributed RAM" else "BRAM"))
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "2")
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cgtCosin (coeffGenStageContext p stage plan) ins T)[if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.coeffBitWidth,arith:=.signed,bp:=(p.coeffBitWidth-1 : ℕ)},
        cosinRunQuarterSharedData (coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")) q
          (coeffGenStageTheta p stage plan controls.rst controls.en) t⟩ := by
  let child := coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageTheta p stage plan controls.rst controls.en
  let src := (coeffGenStageCosinSources p stage plan ins T).toArray
  have hi (s : ℕ) (hs' : s≤T) :
      (src[0]?.bind (·[s]?)).getD none=some ⟨{w:=child.tableBits},theta s⟩ := by
    rw [show (src[0]?.bind (·[s]?)).getD none =
      (cgtAddress (coeffGenStageContext p stage plan) ins T)[s]?.getD none from
        coeffGenStage_cosinsource_address p stage plan ins T s]
    simpa [child,theta,coeffGenStageQuarterCosinP] using
      coeffGenStage_address_value p stage (by omega) hf plan hp ins T controls s hs'
  have hq : (if q then 1 else 0)<2 := by cases q <;> simp
  rw [coeffGenStage_quarter_lookup_sample p stage (by omega) hf plan hp
    (if dist then "distributed RAM" else "BRAM") hbram hpack hstore ins T t _ hq]
  have hchild : CosinRunQuarterShared child := by constructor <;> rfl
  have hb : 2≤child.tableBits := by simp [child,coeffGenStageQuarterCosinP]; omega
  have hc := cosinRunQuarterShared_sem_value child dist hb (by rfl) (by rfl) src T theta hi hchild (by rfl) 64 q t ht
  simpa [child,theta,src,coeffGenStageQuarterCosinP] using hc

private theorem cgq_quarter_pack_value (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (hbram : plan.cosinParams.lookup "bram"=some (if dist then "distributed RAM" else "BRAM"))
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "2")
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (t : ℕ) (ht : t≤T) :
    ((cgtPack (coeffGenStageContext p stage plan) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageQuarterValue p stage plan dist controls.rst controls.en t) := by
  let srcs := [cgtAt (cgtCosin (coeffGenStageContext p stage plan) ins T) T 0,
    cgtAt (cgtCosin (coeffGenStageContext p stage plan) ins T) T 1]
  let ty : Ty := {w:=p.coeffBitWidth,arith:=.signed,bp:=(p.coeffBitWidth-1 : ℕ)}
  let child := coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageTheta p stage plan controls.rst controls.en
  let re := cosinRunQuarterSharedData child false theta t
  let im := cosinRunQuarterSharedData child true theta t
  have hr : (srcs.toArray[0]?.bind (·[t]?)).getD none = some ⟨ty,re⟩ := by
    simpa [srcs,ty,re,child,theta,cgtAt,cgtNone,run_sample_default] using
      coeffGenStage_quarter_lookup_value p stage hs hf plan hp dist hbram hpack hstore ins T controls false t ht
  have hi : (srcs.toArray[1]?.bind (·[t]?)).getD none = some ⟨ty,im⟩ := by
    simpa [srcs,ty,im,child,theta,cgtAt,cgtNone,run_sample_default] using
      coeffGenStage_quarter_lookup_value p stage hs hf plan hp dist hbram hpack hstore ins T controls true t ht
  have h := riToC_run_value T t srcs.toArray ⟨ty,re⟩ ⟨ty,im⟩ ht hr hi
  change ((runBlockStreams ins T coeffGenTablePack srcs)[0]?.bind (·[t]?)).getD none = _
  rw [show coeffGenTablePack = .lib "casper_library_misc/ri_to_c" [] 2 1
      (Netlist.sem 64 (pure riToC : Except String _)) from rfl,
    run_lib_sample ins T _ _ _ _ _ _ 0 t (by omega)]
  simpa [Netlist.sem,pure,Except.pure,coeffGenStageQuarterValue,ty,re,im,child,theta,two_mul] using h

/-- Actual stage coeff_gen output for every source plan using quarter-cycle shared RAM.
The mask premises constrain the source-computed storage branch, never its semantics. -/
theorem coeffGenStage_quarter_sem_value (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (hbram : plan.cosinParams.lookup "bram"=some (if dist then "distributed RAM" else "BRAM"))
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "2")
    (ins : Array CGTableStream) (T : ℕ) (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageQuarterValue p stage plan dist controls.rst controls.en t) := by
  rw [coeffGenStage_sem p stage (by omega) hf none plan hp]
  cases ha : p.async <;> cases hm : p.misc <;>
    simpa [coeffGenTableRunStreams,coeffGenStageContext,coeffGenStageParams,ha,hm,cgtAt,cgtNone,run_sample_default] using
      cgq_quarter_pack_value p stage hs hf plan hp dist hbram hpack hstore ins T controls t ht

end Casper.Blocks
