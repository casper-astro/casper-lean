/- Source table graph with an explicitly resolved shared-cosine child. The
   parent counter, reverse, pack, misc and output nodes remain actual. -/
import CasperLean.Blocks.CoeffGenStageSharedOutput
import CasperLean.Blocks.CosinRunSharedResolvedTiming
import CasperLean.Blocks.CosinRunSharedResolvedMisc

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def coeffGenStageResolvedOverride (p : CoeffGenP) (stage : ℕ) (dist : Bool)
    (words : Array ℕ) : Option (Array CGTableStream → ℕ → Array CGTableStream) :=
  some (fun ins T =>
    (cosinRunSharedResolvedRaw
      (coeffGenStageSharedCosinP p stage
        (if dist then "distributed RAM" else "BRAM")) dist words).run ins T)

def coeffGenStageResolvedContext (p : CoeffGenP) (stage : ℕ)
    (plan : CoeffGenTablePlan) (dist : Bool) (words : Array ℕ) : CGTableContext :=
  ⟨coeffGenStageParams p stage,plan,coeffGenStageResolvedOverride p stage dist words⟩

def coeffGenStageResolvedValue (p : CoeffGenP) (stage : ℕ)
    (plan : CoeffGenTablePlan) (dist : Bool) (words : Array ℕ)
    (rst en : ℕ → Bool) (t : ℕ) : TV :=
  let child := coeffGenStageSharedCosinP p stage
    (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageTheta p stage plan rst en
  ⟨{w:=2*p.coeffBitWidth},
    cosinRunSharedResolvedData child words false theta t * 2^p.coeffBitWidth +
    cosinRunSharedResolvedData child words true theta t⟩

theorem coeffGenStageResolved_lookup_sample (p : CoeffGenP) (stage : ℕ)
    (plan : CoeffGenTablePlan) (dist : Bool) (words : Array ℕ)
    (ins : Array CGTableStream) (T t q : ℕ)
    (hq : q < if p.misc ∨ p.async then 3 else 2) :
    ((cgtCosin (coeffGenStageResolvedContext p stage plan dist words) ins T)[q]?.bind
      (·[t]?)).getD none =
    (((cosinRunSharedResolvedRaw
      (coeffGenStageSharedCosinP p stage
        (if dist then "distributed RAM" else "BRAM")) dist words).run
      (coeffGenStageCosinSources p stage plan ins T).toArray T)[q]?.bind
        (·[t]?)).getD none := by
  unfold cgtCosin coeffGenTableLookup
  have hn : q < (if (coeffGenStageResolvedContext p stage plan dist words).p.misc ∨
      (coeffGenStageResolvedContext p stage plan dist words).p.async then 3 else 2) := by
    change q < (if p.misc ∨ p.async then 3 else 2)
    exact hq
  rw [run_lib_sample _ _ _ _ _ _ _ _ q t hn]
  have haddr : cgtAddress (coeffGenStageResolvedContext p stage plan dist words) ins T =
      cgtAddress (coeffGenStageContext p stage plan) ins T := rfl
  have hconcat : cgtConcat (coeffGenStageResolvedContext p stage plan dist words) ins T =
      cgtConcat (coeffGenStageContext p stage plan) ins T := rfl
  rw [haddr,hconcat]
  simp [coeffGenTableCosin,coeffGenStageResolvedContext,
    coeffGenStageResolvedOverride,coeffGenStageCosinSources,
    coeffGenStageContext,coeffGenStageParams]
  rfl

theorem coeffGenStageResolved_lookup_value (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (words : Array ℕ)
    (ins : Array CGTableStream) (T : ℕ)
    (controls : CoeffGenStageControls p ins T)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cgtCosin (coeffGenStageResolvedContext p stage plan dist words) ins T)[
      if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.coeffBitWidth,arith:=.signed,bp:=(p.coeffBitWidth-1 : ℕ)},
        cosinRunSharedResolvedData
          (coeffGenStageSharedCosinP p stage
            (if dist then "distributed RAM" else "BRAM")) words q
          (coeffGenStageTheta p stage plan controls.rst controls.en) t⟩ := by
  let child := coeffGenStageSharedCosinP p stage
    (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageTheta p stage plan controls.rst controls.en
  let src := (coeffGenStageCosinSources p stage plan ins T).toArray
  have hi (s : ℕ) (hs' : s≤T) :
      (src[0]?.bind (·[s]?)).getD none=some ⟨{w:=child.tableBits},theta s⟩ := by
    rw [show (src[0]?.bind (·[s]?)).getD none =
      (cgtAddress (coeffGenStageContext p stage plan) ins T)[s]?.getD none from
        coeffGenStage_cosinsource_address p stage plan ins T s]
    simpa [child,theta,coeffGenStageSharedCosinP] using
      coeffGenStage_address_value p stage (by omega) hf plan hp ins T controls s hs'
  have hq : (if q then 1 else 0)<(if p.misc ∨ p.async then 3 else 2) := by
    cases q <;> cases p.misc <;> cases p.async <;> simp
  rw [coeffGenStageResolved_lookup_sample p stage plan dist words ins T t _ hq]
  have hb : 2≤child.tableBits := by
    simp [child,coeffGenStageSharedCosinP]; omega
  have hc := cosinRunSharedResolved_sem_value child dist words hb (by rfl)
    (by rfl) src T theta hi 64 q t ht
  simpa [Netlist.sem,child,theta,src,coeffGenStageSharedCosinP] using hc

private theorem cgsr_pack_value (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (words : Array ℕ)
    (ins : Array CGTableStream) (T : ℕ)
    (controls : CoeffGenStageControls p ins T) (t : ℕ) (ht : t≤T) :
    ((cgtPack (coeffGenStageResolvedContext p stage plan dist words) ins T)[0]?.bind
      (·[t]?)).getD none =
      some (coeffGenStageResolvedValue p stage plan dist words
        controls.rst controls.en t) := by
  let c := coeffGenStageResolvedContext p stage plan dist words
  let srcs := [cgtAt (cgtCosin c ins T) T 0,cgtAt (cgtCosin c ins T) T 1]
  let ty : Ty := {w:=p.coeffBitWidth,arith:=.signed,bp:=(p.coeffBitWidth-1 : ℕ)}
  let child := coeffGenStageSharedCosinP p stage
    (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageTheta p stage plan controls.rst controls.en
  let re := cosinRunSharedResolvedData child words false theta t
  let im := cosinRunSharedResolvedData child words true theta t
  have hr : (srcs.toArray[0]?.bind (·[t]?)).getD none = some ⟨ty,re⟩ := by
    simpa [srcs,ty,re,child,theta,cgtAt,cgtNone,run_sample_default,c] using
      coeffGenStageResolved_lookup_value p stage hs hf plan hp dist words
        ins T controls false t ht
  have hi : (srcs.toArray[1]?.bind (·[t]?)).getD none = some ⟨ty,im⟩ := by
    simpa [srcs,ty,im,child,theta,cgtAt,cgtNone,run_sample_default,c] using
      coeffGenStageResolved_lookup_value p stage hs hf plan hp dist words
        ins T controls true t ht
  have h := riToC_run_value T t srcs.toArray ⟨ty,re⟩ ⟨ty,im⟩ ht hr hi
  change ((runBlockStreams ins T coeffGenTablePack srcs)[0]?.bind
    (·[t]?)).getD none = _
  rw [show coeffGenTablePack = .lib "casper_library_misc/ri_to_c" [] 2 1
      (Netlist.sem 64 (pure riToC : Except String _)) from rfl,
    run_lib_sample ins T _ _ _ _ _ _ 0 t (by omega)]
  simpa [Netlist.sem,pure,Except.pure,coeffGenStageResolvedValue,
    ty,re,im,child,theta,two_mul] using h

/-- The real table drawing and packer produce a typed, timed coefficient word
    from the declared shared ROM. No ideal coefficient or Float equality is used. -/
theorem coeffGenStageResolved_sem_value (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (words : Array ℕ)
    (ins : Array CGTableStream) (T : ℕ)
    (controls : CoeffGenStageControls p ins T) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage)
      (coeffGenStageResolvedOverride p stage dist words)) ins T)[0]?.bind
        (·[t]?)).getD none =
      some (coeffGenStageResolvedValue p stage plan dist words
        controls.rst controls.en t) := by
  rw [coeffGenStage_sem p stage (by omega) hf
    (coeffGenStageResolvedOverride p stage dist words) plan hp]
  cases ha : p.async <;> cases hm : p.misc <;>
    simpa [coeffGenTableRunStreams,coeffGenStageResolvedContext,
      coeffGenStageParams,ha,hm,cgtAt,cgtNone,run_sample_default] using
        cgsr_pack_value p stage hs hf plan hp dist words ins T controls t ht

/-- The actual source index is independent of the plan witness. -/
def coeffGenStageResolvedCanonicalValue (p : CoeffGenP) (stage : ℕ)
    (dist : Bool) (words : Array ℕ) (rst en : ℕ → Bool) (t : ℕ) : TV :=
  let child := coeffGenStageSharedCosinP p stage
    (if dist then "distributed RAM" else "BRAM")
  let theta := coeffGenStageAddress p stage rst en
  ⟨{w:=2*p.coeffBitWidth},
    cosinRunSharedResolvedData child words false theta t * 2^p.coeffBitWidth +
    cosinRunSharedResolvedData child words true theta t⟩

theorem coeffGenStageResolvedCanonicalValue_startup (p : CoeffGenP) (stage : ℕ)
    (dist : Bool) (words : Array ℕ) (rst en : ℕ → Bool) (t : ℕ)
    (ht : t<p.bramLatency+1) :
    coeffGenStageResolvedCanonicalValue p stage dist words rst en t =
      ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  let child := coeffGenStageSharedCosinP p stage
    (if dist then "distributed RAM" else "BRAM")
  have h0 := cosinRunSharedResolvedData_startup child words false
    (coeffGenStageAddress p stage rst en) t
    (by simpa [child,coeffGenStageSharedCosinP] using ht)
  have h1 := cosinRunSharedResolvedData_startup child words true
    (coeffGenStageAddress p stage rst en) t
    (by simpa [child,coeffGenStageSharedCosinP] using ht)
  simp [coeffGenStageResolvedCanonicalValue,child,h0,h1]

theorem coeffGenStageResolvedValue_eq_canonical (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (words : Array ℕ) (rst en : ℕ → Bool) (t : ℕ) :
    coeffGenStageResolvedValue p stage plan dist words rst en t =
      coeffGenStageResolvedCanonicalValue p stage dist words rst en t := by
  have htheta : coeffGenStageTheta p stage plan rst en =
      coeffGenStageAddress p stage rst en := by
    funext s
    exact coeffGenStage_theta_eq p stage (by omega) hf plan hp rst en s
  simp [coeffGenStageResolvedValue,coeffGenStageResolvedCanonicalValue,htheta]

theorem coeffGenStageResolvedCanonicalValue_after (p : CoeffGenP) (stage : ℕ)
    (dist : Bool) (words : Array ℕ) (rst en : ℕ → Bool) (t : ℕ)
    (ht : coeffGenStageLatency p stage≤t) :
    coeffGenStageResolvedCanonicalValue p stage dist words rst en t =
      ⟨{w:=2*p.coeffBitWidth},
        cosinRunSharedResolvedLookup
          (coeffGenStageSharedCosinP p stage
            (if dist then "distributed RAM" else "BRAM")) words false
          (coeffGenStageAddress p stage rst en
            (t-coeffGenStageLatency p stage)) * 2^p.coeffBitWidth +
        cosinRunSharedResolvedLookup
          (coeffGenStageSharedCosinP p stage
            (if dist then "distributed RAM" else "BRAM")) words true
          (coeffGenStageAddress p stage rst en
            (t-coeffGenStageLatency p stage))⟩ := by
  let child := coeffGenStageSharedCosinP p stage
    (if dist then "distributed RAM" else "BRAM")
  have hc : cosinLatency child = coeffGenStageLatency p stage := by
    simp [child,coeffGenStageLatency,cosinLatency,coeffGenStageSharedCosinP]
  have h0 := cosinRunSharedResolvedData_after child words false
    (coeffGenStageAddress p stage rst en) t (by omega)
  have h1 := cosinRunSharedResolvedData_after child words true
    (coeffGenStageAddress p stage rst en) t (by omega)
  rw [hc] at h0 h1
  simp [coeffGenStageResolvedCanonicalValue,child,h0,h1]

end Casper.Blocks
