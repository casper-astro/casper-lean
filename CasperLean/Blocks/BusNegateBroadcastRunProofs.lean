/- Actual runner contracts for the scalar negate masks used by FFT twiddles. -/
import CasperLean.Blocks.BusNegateBroadcastProofs
import CasperLean.Blocks.BusNegateRunProofs
import CasperLean.Blocks.Twiddle

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Original scalar BP and overflow masks, with one width entry per real lane. -/
def busNegateUniformParams (n w : ℕ) (bp : ℤ) (o : Ovf) (L : ℕ) (m : Bool) : BusNegateP :=
  {nBitsIn := List.replicate n (w : ℤ), binPtIn := [bp], cmplx := false,
   overflow := [BusNegateLane.overflowCode ⟨w,bp,o⟩], misc := m, latency := L}

private theorem bnu_valid (n w : ℕ) (bp : ℤ) (o : Ovf)
    (hw : 0 < w) (hbp : bp ≤ w) :
    ∀ l ∈ List.replicate n (⟨w,bp,o⟩ : BusNegateLane), l.Valid := by
  intro l hl
  have he := (List.mem_replicate.mp hl).2
  subst l
  exact ⟨hw,hbp⟩

/-- Full optional-stream semantics of the original scalar-mask generator. -/
theorem busNegate_uniform_sem (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (o : Ovf) (L : ℕ) (m : Bool)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busNegate (busNegateUniformParams n w bp o L m)) ins T =
      busNegateRunStreams (List.replicate n ⟨w,bp,o⟩) L m ins T := by
  unfold busNegateUniformParams
  rw [busNegate_uniform_generate n w hn hw bp hbp o L m]
  exact busNegateDrawing_run _ L m ins T

/-- Nested library dispatch resolves to the proved actual runner. -/
theorem busNegate_uniform_subSem (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (o : Ovf) (L : ℕ) (m : Bool) :
    subSem (busNegate (busNegateUniformParams n w bp o L m)) =
      .ok (fun ins T => busNegateRunStreams (List.replicate n ⟨w,bp,o⟩) L m ins T) := by
  unfold busNegateUniformParams
  rw [busNegate_uniform_generate n w hn hw bp hbp o L m]
  simp [subSem,busNegateDrawing_run,pure,Except.pure]

/-- Packed signed negations on a finite present, width-correct input prefix.
Input raw bits need not fit: the actual splitter selects each lane's low field. -/
theorem busNegate_uniform_sem_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (o : Ovf) (L : ℕ) (m : Bool)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hwidth : ty.w = n*w)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busNegate (busNegateUniformParams n w bp o L m)) ins T)[0]?.bind
      (·[t]?)).getD none = some (busNegateOutput (List.replicate n ⟨w,bp,o⟩) L x t) := by
  unfold busNegateUniformParams
  rw [busNegate_uniform_eq n w hn bp o L m]
  exact busNegate_sem_value _ L m (by simpa using hn) (bnu_valid n w bp o hw hbp)
    fuel T t ins ty x ht (by simpa [busNegateWidths] using hwidth) hx

/-- Each physical field contains the encoded, fitted signed negation after L cycles. -/
theorem busNegate_uniform_sem_field (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (o : Ovf) (L : ℕ) (m : Bool)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < n) (hwidth : ty.w = n*w)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busNegate (busNegateUniformParams n w bp o L m)) ins T)[0]?.bind
      (·[t]?)).getD none).map (fun v => Casper.field (List.replicate n w) v.bits i) =
      some (delayed L 0 (fun s => toBits w (fit o true w
        (-ofBits true w (Casper.field (List.replicate n w) (x s) i)))) t) := by
  rw [busNegate_uniform_sem_value n w hn hw bp hbp o L m fuel T t ins ty x ht hwidth hx]
  simp only [Option.map_some]
  have hf := busNegateOutput_field (List.replicate n ⟨w,bp,o⟩) L x t i (by simpa using hi)
  have hget : (List.replicate n (⟨w,bp,o⟩ : BusNegateLane)).getD i ⟨0,0,.wrap⟩ = ⟨w,bp,o⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  simp only [busNegateLaneBits,hget] at hf
  simpa [busNegateWidths] using congrArg some hf

/-- After latency the actual decoded output is the requested wrapped or saturated negation. -/
theorem busNegate_uniform_sem_decoded_after (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (o : Ovf) (L : ℕ) (m : Bool)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < n) (hL : L ≤ t) (hwidth : ty.w = n*w)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busNegate (busNegateUniformParams n w bp o L m)) ins T)[0]?.bind
      (·[t]?)).getD none).map (fun v => ofBits true w (Casper.field (List.replicate n w) v.bits i)) =
      some (fit o true w (-ofBits true w (Casper.field (List.replicate n w) (x (t-L)) i))) := by
  rw [busNegate_uniform_sem_value n w hn hw bp hbp o L m fuel T t ins ty x ht hwidth hx]
  simp only [Option.map_some]
  have hf := busNegateOutput_field_decoded_after (List.replicate n ⟨w,bp,o⟩) L x t i
    (by simpa using hi) hL (by simpa using hw)
  simpa [busNegateWidths] using congrArg some hf

/-- Every packed output bit is zero before the original negate latency. -/
theorem busNegate_uniform_sem_startup (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (o : Ovf) (L : ℕ) (m : Bool)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hL : t < L) (hwidth : ty.w = n*w)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busNegate (busNegateUniformParams n w bp o L m)) ins T)[0]?.bind
      (·[t]?)).getD none = some (⟨{w:=n*w},0⟩ : TV) := by
  rw [busNegate_uniform_sem_value n w hn hw bp hbp o L m fuel T t ins ty x ht hwidth hx,
    busNegateOutput_startup _ L x t hL]
  simp [busNegateWidths]

/-- The scalar-mask miscellaneous port has its own independent L-cycle delay. -/
theorem busNegate_uniform_sem_misc_value (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (o : Ovf) (L : ℕ)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busNegate (busNegateUniformParams n w bp o L true)) ins T)[1]?.bind
      (·[t]?)).getD none = some ⟨ty,delayed L 0 x t⟩ := by
  unfold busNegateUniformParams
  rw [busNegate_uniform_eq n w hn bp o L true]
  exact busNegate_sem_misc_value _ L (by simpa using hn) (bnu_valid n w bp o hw hbp)
    fuel T t ins ty x ht hx

end Casper.Blocks
