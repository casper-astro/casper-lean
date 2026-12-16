/- Typed finite-prefix values through every actual stage-two datapath child. -/
import CasperLean.Blocks.TwiddleStageTwoDataValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : TwiddleP) (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
  (hbp : p.binPtIn≤p.inputBitWidth) (hfft : 2≤p.FFTSize)
  (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
  (hwidth : ty.w=2*p.nInputs*p.inputBitWidth)
  (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
  (rst en : ℕ → Bool)
  (hr : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s)))
  (he : p.async=true → ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s)))

include hn hw hbp hwidth hx in
/-- Scalar masks are discharged through the actual broadcast negate runner. -/
theorem twiddleStageTwoRunNeg_value (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunNeg p ins T)[0]?.bind (·[t]?)).getD none =
      some (twiddleStageTwoNegValue p x t) := by
  unfold twiddleStageTwoRunNeg
  change ((runBlockStreams ins T (twiddleStageTwoNeg p)
    [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins T) T 0])[0]?.bind (·[t]?)).getD none = _
  unfold twiddleStageTwoNeg
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  apply busNegate_uniform_sem_value p.nInputs p.inputBitWidth hn hw p.binPtIn hbp
    .saturate (1+p.convLatency) false 64 T t _ {w:=p.nInputs*p.inputBitWidth}
    (fun s => complexConjHalf p.nInputs p.inputBitWidth (x s) 0) ht rfl
  intro s hs
  simpa [twiddleStageTwoRunAt,run_sample_default] using
    twiddleStageTwoRunHalves_value p hn hw ins T s 0 hs (by omega) ⟨ty,x s⟩ hwidth (hx s hs)

include hn hw hfft hwidth hx hr he in
/-- The real mux consumes the actual counter selector and both actual half delays. -/
theorem twiddleStageTwoRunMuxReal_value (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunMuxReal p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs*p.inputBitWidth},twiddleStageTwoReal p x rst en t⟩ := by
  unfold twiddleStageTwoRunMuxReal twiddleStageTwoReal
  apply twiddleStageTwoRunMux_value (ht:=ht)
  · intro s hs
    simpa [twiddleStageTwoRunAt,run_sample_default,twiddleStageTwoSelect] using
      twiddleStageTwoRunSlice_value p ins T hfft rst en hr he s hs
  · intro s hs
    simpa [twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunHalfDelay_value p hn hw ins T 0 (by omega) ty x hwidth hx s hs
  · intro s hs
    simpa [twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunHalfDelay_value p hn hw ins T 1 (by omega) ty x hwidth hx s hs
  · intro s _
    exact Nat.mod_lt _ (by omega)

include hn hw hbp hfft hwidth hx hr he in
/-- The imaginary mux consumes the delayed selector and saturating-negative branch exactly. -/
theorem twiddleStageTwoRunMuxImag_value (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunMuxImag p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs*p.inputBitWidth},twiddleStageTwoImag p x rst en t⟩ := by
  have hsel (s : ℕ) (hs : s≤T) :
      (twiddleStageTwoRunAt (twiddleStageTwoRunSlice p ins T) T 0)[s]?.getD none =
        some ⟨{w:=1},twiddleStageTwoSelect p rst en s⟩ := by
    simpa [twiddleStageTwoRunAt,run_sample_default,twiddleStageTwoSelect] using
      twiddleStageTwoRunSlice_value p ins T hfft rst en hr he s hs
  have him (s : ℕ) (hs : s≤T) :
      (twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 6) T 0)[s]?.getD none =
        some ⟨{w:=p.nInputs*p.inputBitWidth},delayed p.bramLatency 0
          (fun u => complexConjHalf p.nInputs p.inputBitWidth (x u) 1) s⟩ := by
    simpa [twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunHalfDelay_value p hn hw ins T 1 (by omega) ty x hwidth hx s hs
  have hneg (s : ℕ) (hs : s≤T) :
      (twiddleStageTwoRunAt (twiddleStageTwoRunNeg p ins T) T 0)[s]?.getD none =
        some ⟨{w:=p.nInputs*p.inputBitWidth},(twiddleStageTwoNegValue p x s).bits⟩ := by
    have h := twiddleStageTwoRunNeg_value p hn hw hbp ins T ty x hwidth hx s hs
    have hv : twiddleStageTwoNegValue p x s =
        ⟨{w:=p.nInputs*p.inputBitWidth},(twiddleStageTwoNegValue p x s).bits⟩ := by
      rw [← twiddleStageTwoNegValue_ty p x s]
    rw [hv] at h
    simpa only [twiddleStageTwoRunAt,run_sample_default] using h
  unfold twiddleStageTwoRunMuxImag twiddleStageTwoImag
  apply twiddleStageTwoRunMux_value (ht:=ht)
  · intro s hs
    simpa [twiddleStageTwoRunLateDelay,twiddleStageTwoPrims,twiddleStageTwoDelayLatency,
      twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunDelay_value ins T (twiddleStageTwoMca p-1)
        (twiddleStageTwoRunAt (twiddleStageTwoRunSlice p ins T) T 0) {w:=1}
        (twiddleStageTwoSelect p rst en) hsel s hs
  · intro s hs
    simpa [twiddleStageTwoRunLateDelay,twiddleStageTwoPrims,twiddleStageTwoDelayLatency,
      twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunDelay_value ins T (twiddleStageTwoMca p-1)
        (twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 6) T 0) {w:=p.nInputs*p.inputBitWidth}
        (delayed p.bramLatency 0 (fun u => complexConjHalf p.nInputs p.inputBitWidth (x u) 1)) him s hs
  · intro s hs
    simpa [twiddleStageTwoRunLateDelay,twiddleStageTwoPrims,twiddleStageTwoDelayLatency,
      twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunDelay_value ins T (p.bramLatency+p.multLatency+p.addLatency-2)
        (twiddleStageTwoRunAt (twiddleStageTwoRunNeg p ins T) T 0) {w:=p.nInputs*p.inputBitWidth}
        (fun u => (twiddleStageTwoNegValue p x u).bits) hneg s hs
  · intro s _
    unfold delayed
    split_ifs
    · exact Nat.mod_lt _ (by omega)
    · omega

include hn hw hbp hfft hwidth hx hr he in
/-- The actual packer joins the two complete selected half buses. -/
theorem twiddleStageTwoRunPack_value (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunPack p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        twiddleStageTwoReal p x rst en t * 2^(p.nInputs*p.inputBitWidth) +
          twiddleStageTwoImag p x rst en t⟩ := by
  unfold twiddleStageTwoRunPack
  change ((runBlockStreams ins T twBusCreate2
    [twiddleStageTwoRunAt (twiddleStageTwoRunMuxReal p ins T) T 0,
     twiddleStageTwoRunAt (twiddleStageTwoRunMuxImag p ins T) T 0])[0]?.bind (·[t]?)).getD none = _
  unfold twBusCreate2
  rw [run_lib_sample ins T _ _ 2 1 _ _ 0 t (by omega)]
  have h := busCreate_two_sem_value 64 T t
    #[twiddleStageTwoRunAt (twiddleStageTwoRunMuxReal p ins T) T 0,
      twiddleStageTwoRunAt (twiddleStageTwoRunMuxImag p ins T) T 0]
    ⟨{w:=p.nInputs*p.inputBitWidth},twiddleStageTwoReal p x rst en t⟩
    ⟨{w:=p.nInputs*p.inputBitWidth},twiddleStageTwoImag p x rst en t⟩ ht
    (by simpa [twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunMuxReal_value p hn hw hfft ins T ty x hwidth hx rst en hr he t ht)
    (by simpa [twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunMuxImag_value p hn hw hbp hfft ins T ty x hwidth hx rst en hr he t ht)
  simpa [show p.nInputs*p.inputBitWidth+p.nInputs*p.inputBitWidth=2*p.nInputs*p.inputBitWidth by ring] using h

include hn hw hbp hfft hwidth hx hr he in
/-- The actual final munge restores real/imaginary lane interleaving. -/
theorem twiddleStageTwoRunMungeOut_value (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunMungeOut p ins T)[0]?.bind (·[t]?)).getD none =
      some (twiddleStageTwoData p x rst en t) := by
  unfold twiddleStageTwoRunMungeOut
  change ((runBlockStreams ins T (twMungeOut p)
    [twiddleStageTwoRunAt (twiddleStageTwoRunPack p ins T) T 0])[0]?.bind (·[t]?)).getD none = _
  unfold twMungeOut
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  simp only [Bind.bind,Pure.pure,← List.map_eq_flatMap,List.flatMap_map]
  change ((Netlist.sem 64 (munge ⟨2*p.nInputs,List.replicate (2*p.nInputs) (p.inputBitWidth:ℤ),
    complexConjOrderOut p.nInputs,.unsigned,0⟩)
    #[twiddleStageTwoRunAt (twiddleStageTwoRunPack p ins T) T 0] T)[0]?.bind (·[t]?)).getD none = _
  rw [← complexConjOutputOrder_cast]
  have hpos : ∀ v ∈ List.replicate (2*p.nInputs) p.inputBitWidth, 0<v := by
    intro v hv
    simpa [(List.mem_replicate.mp hv).2] using hw
  have h := munge_positive_sem_value (List.replicate (2*p.nInputs) p.inputBitWidth)
    (complexConjOutputOrder p.nInputs) .unsigned 0 (by simp; omega) hpos
    (by simpa using complexConjOutputOrder_valid p.nInputs)
    (by simp only [complexConjOutput_selected_width]; positivity) (by simp; omega)
    64 T t #[twiddleStageTwoRunAt (twiddleStageTwoRunPack p ins T) T 0]
    ⟨{w:=2*p.nInputs*p.inputBitWidth},
      twiddleStageTwoReal p x rst en t * 2^(p.nInputs*p.inputBitWidth) + twiddleStageTwoImag p x rst en t⟩
    (by simp)
    (by simpa [twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunPack_value p hn hw hbp hfft ins T ty x hwidth hx rst en hr he t ht) ht
  simpa [mungeParams,List.map_replicate,twiddleStageTwoData,← List.map_eq_flatMap,Function.comp_def] using h

include hn hw hbp hfft hwidth hx hr he in
/-- The physical second output is the exact registered, counter-controlled stage-two datapath. -/
theorem twiddleStageTwoRunStreams_data_value (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunStreams p ins T)[1]?.bind (·[t]?)).getD none =
      some (twiddleStageTwoData p x rst en t) := by
  cases ha : p.async <;>
    simpa [twiddleStageTwoRunStreams,twiddleStageTwoRunAt,run_sample_default,ha] using
      twiddleStageTwoRunMungeOut_value p hn hw hbp hfft ins T ty x hwidth hx rst en hr he t ht

include hn hw hbp hfft hwidth hx hr he in
/-- Exact data semantics of the actual generated source, including startup and every reset/hold.
The guards are the initializer's original legal-latency checks. -/
theorem twiddleStageTwo_sem_data_value (hf : p.floatingPoint=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (twiddleStage2 p) ins T)[1]?.bind (·[t]?)).getD none =
      some (twiddleStageTwoData p x rst en t) := by
  rw [twiddleStageTwo_sem p (by omega) hf hm hl]
  exact twiddleStageTwoRunStreams_data_value p hn hw hbp hfft ins T ty x hwidth hx rst en hr he t ht

end Casper.Blocks
