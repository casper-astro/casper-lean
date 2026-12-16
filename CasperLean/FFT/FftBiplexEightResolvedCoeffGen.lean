/- Concrete source table coefficient child with the declared four-word image. -/
import CasperLean.FFT.FftBiplexEightResolvedStageGraph
import CasperLean.Blocks.CoeffGenStageThreeResolvedMisc
import CasperLean.Blocks.CosinRunSharedResolvedFit

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Stage-three source parameters and the declared cosine child coincide with
    the general stage interfaces used by the coefficient proof. -/
theorem fftBiplexEightResolved_coeff_params :
    coeffGenStageParams fftBiplexEightResolvedCoeffP 3 =
      fftBiplexEightResolvedCoeffP ∧
    coeffGenStageSharedCosinP fftBiplexEightResolvedCoeffP 3 "distributed RAM" =
      fftBiplexEightResolvedCosinP ∧
    coeffGenStageResolvedOverride fftBiplexEightResolvedCoeffP 3 true
      fftBiplexEightResolvedWords = fftBiplexEightResolvedCosinOverride := by
  exact ⟨rfl,rfl,rfl⟩

/-- The actual generated coeff_gen table and original packer return the
    declared-ROM word at each finite-prefix clock, for Boolean sync resets. -/
theorem fftBiplexEightResolved_coeff_sem_value
    (ins : Array CGTableStream) (T : ℕ) (rst : ℕ → Bool)
    (hr : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none =
      some (syncTV (rst s))) (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen fftBiplexEightResolvedCoeffP
      fftBiplexEightResolvedCosinOverride) ins T)[0]?.bind (·[t]?)).getD none =
      some (coeffGenStageResolvedCanonicalValue fftBiplexEightResolvedCoeffP 3
        true fftBiplexEightResolvedWords rst (fun _ => true) t) := by
  simpa [fftBiplexEightResolved_coeff_params.1,
    fftBiplexEightResolved_coeff_params.2.2] using
    coeffGenStageResolved_sem_syncTV fftBiplexEightResolvedCoeffP 3
      (by decide) (by decide) (by decide)
      fftBiplexEightResolvedPlan fftBiplexEightResolved_plan.1
      true fftBiplexEightResolvedWords ins T rst hr fuel t ht

/-- Before the dual-port RAM has filled its registered output, both packed
    components are zero. The later address-fill interval is handled separately. -/
theorem fftBiplexEightResolved_coeff_sem_startup
    (ins : Array CGTableStream) (T : ℕ) (rst : ℕ → Bool)
    (hr : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none =
      some (syncTV (rst s))) (fuel t : ℕ) (ht : t≤T)
    (hstart : t < fftBiplexEightResolvedCoeffP.bramLatency+1) :
    ((Netlist.sem fuel (coeffGen fftBiplexEightResolvedCoeffP
      fftBiplexEightResolvedCosinOverride) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=36},0⟩ := by
  rw [fftBiplexEightResolved_coeff_sem_value ins T rst hr fuel t ht]
  have h := coeffGenStageResolvedCanonicalValue_startup
    fftBiplexEightResolvedCoeffP 3 true fftBiplexEightResolvedWords rst
    (fun _ => true) t hstart
  rw [h]
  rfl

/-- After the source coefficient latency, the packed output is the resolved
    leaf's real/imaginary lookup at the prior source counter address. -/
theorem fftBiplexEightResolved_coeff_sem_after
    (ins : Array CGTableStream) (T : ℕ) (rst : ℕ → Bool)
    (hr : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none =
      some (syncTV (rst s))) (fuel t : ℕ) (ht : t≤T)
    (hl : coeffGenStageLatency fftBiplexEightResolvedCoeffP 3 ≤ t) :
    ((Netlist.sem fuel (coeffGen fftBiplexEightResolvedCoeffP
      fftBiplexEightResolvedCosinOverride) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=36},
        cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
          fftBiplexEightResolvedWords false
          (coeffGenStageAddress fftBiplexEightResolvedCoeffP 3 rst (fun _ => true)
            (t-coeffGenStageLatency fftBiplexEightResolvedCoeffP 3)) * 2^18 +
        cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
          fftBiplexEightResolvedWords true
          (coeffGenStageAddress fftBiplexEightResolvedCoeffP 3 rst (fun _ => true)
            (t-coeffGenStageLatency fftBiplexEightResolvedCoeffP 3))⟩ := by
  rw [fftBiplexEightResolved_coeff_sem_value ins T rst hr fuel t ht]
  have h := coeffGenStageResolvedCanonicalValue_after
    fftBiplexEightResolvedCoeffP 3 true fftBiplexEightResolvedWords rst
    (fun _ => true) t hl
  rw [h]
  rfl

/-- The source's second coeff_gen output keeps the actual miscellaneous
    input type and delays it by the full coefficient latency. -/
theorem fftBiplexEightResolved_coeff_sem_misc
    (ins : Array CGTableStream) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen fftBiplexEightResolvedCoeffP
      fftBiplexEightResolvedCosinOverride) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (coeffGenStageLatency fftBiplexEightResolvedCoeffP 3) 0 x t⟩ := by
  simpa [fftBiplexEightResolved_coeff_params.1,
    fftBiplexEightResolved_coeff_params.2.2] using
    coeffGenStageResolved_sem_misc_value fftBiplexEightResolvedCoeffP 3
      (by decide) (by decide) (by decide) (by decide)
      fftBiplexEightResolvedPlan fftBiplexEightResolved_plan.1
      true fftBiplexEightResolvedWords ins T ty x hx fuel t ht

/-- All RAM addresses, including a defensive out-of-range default, decode to
    fitted raw 18-bit words in this declared artifact. -/
theorem fftBiplexEightResolvedWord_fitted_any (a : ℕ) :
    cosinRunSharedResolvedWord fftBiplexEightResolvedWords a <
      2 ^ fftBiplexEightResolvedCosinP.nBits := by
  by_cases ha : a < fftBiplexEightResolvedWords.size
  · simpa [cosinRunSharedResolvedWord,Array.getD_eq_getD_getElem?,ha] using
      fftBiplexEightResolvedWords_fitted a ha
  · simp [cosinRunSharedResolvedWord,Array.getD_eq_getD_getElem?,ha]

/-- The full registered/sign-selected cosine output always fits its 18-bit
    storage field, including startup and address-fill clocks. -/
theorem fftBiplexEightResolvedData_fitted (q : Bool) (theta : ℕ → ℕ) (t : ℕ) :
    cosinRunSharedResolvedData fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords q theta t < 2^18 := by
  rw [← fftBiplexEightResolvedWords_shape.2]
  exact cosinRunSharedResolvedData_fitted fftBiplexEightResolvedCosinP
    fftBiplexEightResolvedWords fftBiplexEightResolvedWord_fitted_any q theta t

theorem fftBiplexEightResolved_coeff_value_fitted (rst en : ℕ → Bool) (t : ℕ) :
    (coeffGenStageResolvedCanonicalValue fftBiplexEightResolvedCoeffP 3 true
      fftBiplexEightResolvedWords rst en t).bits < 2^36 := by
  let theta := coeffGenStageAddress fftBiplexEightResolvedCoeffP 3 rst en
  have hr := fftBiplexEightResolvedData_fitted false theta t
  have hi := fftBiplexEightResolvedData_fitted true theta t
  change cosinRunSharedResolvedData fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords false theta t * 2^18 +
    cosinRunSharedResolvedData fftBiplexEightResolvedCosinP
      fftBiplexEightResolvedWords true theta t < 2^36
  norm_num at hr hi ⊢
  omega

end Casper.FFT
