/- Physical finite-prefix arithmetic of the original custom convert circuit. -/
import CasperLean.Blocks.ConvertRunProofs
import CasperLean.Blocks.ConvertRunValues

namespace Casper.Convert
open Casper.Fixed Casper.HW Casper.HW.Netlist

/-- Actual generated output before any ideal rounding identity. This includes
the source constant's saturation and does not require fitted raw input words. -/
theorem convert_sem_raw_value (p : ConvertP) (w : ℕ) (hw : 0 < w)
    (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (convertNl p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨cvOutputTy p,delayed p.latency 0 (fun s => cvRawWord p w (x s)) t⟩ := by
  rw [convert_sem_sample p hio fuel ins T t]
  exact cvRunAdder_raw_value p w hw (by omega) hc ins T x hx t ht

/-- All seven quantizers and both overflow modes on the actual generated
runner, with input presence and fitting required only on the finite prefix. -/
theorem convert_sem_value (p : ConvertP) (w : ℕ) (hw : 0 < w)
    (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (hfit : ∀ s ≤ T, x s < 2^w)
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (convertNl p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨cvOutputTy p,delayed p.latency 0 (fun s => cvWord p w (x s)) t⟩ := by
  rw [convert_sem_sample p hio fuel ins T t]
  exact cvRunAdder_round_value p w hw ho hio hc ins T x hx hfit t ht

/-- Decoding the physical result gives the overflow-fitted rounded integer
itself when the signed output width is positive. -/
theorem convert_sem_decoded (p : ConvertP) (w : ℕ) (hw : 0 < w)
    (hout : 0 < p.nBitsOut) (ho : 0 ≤ p.binPtOut)
    (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (hfit : ∀ s ≤ T, x s < 2^w)
    (t : ℕ) (ht : t ≤ T) :
    (((Netlist.sem fuel (convertNl p) ins T)[0]?.bind (·[t]?)).getD none).map TV.val =
      some (delayed p.latency 0 (fun s => fit p.o true p.nBitsOut
        (Fixed.round p.q (ofBits true w (x s)) (cvChop p))) t) := by
  rw [convert_sem_sample p hio fuel ins T t]
  exact cvRunAdder_decoded_value p w hw hout ho hio hc ins T x hx hfit t ht

/-- Startup is a present zero with the actual declared output type whenever
the input prefix makes the source slice valid; constant clipping is permitted. -/
theorem convert_sem_startup (p : ConvertP) (w : ℕ) (hw : 0 < w)
    (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) (x : ℕ → ℕ)
    (hx : ConvertRunInputPrefix p w ins T x) (t : ℕ) (ht : t ≤ T)
    (hstart : t < p.latency) :
    ((Netlist.sem fuel (convertNl p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨cvOutputTy p,0⟩ := by
  rw [convert_sem_raw_value p w hw hio hc ins fuel T x hx t ht,
    delayed_of_lt 0 _ hstart]

/-- The source drawing's sole physical input prefix. -/
def convertOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (fun t => inp 1 t)]

/-- The physical interface uses the same source generator and finite runner. -/
theorem convertDrawing_out_eq_sem (p : ConvertP) (hio : p.binPtOut ≤ p.binPtIn)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    (convertDrawing p).out inp fuel 1 t =
      ((Netlist.sem fuel (convertNl p) (convertOutInputs inp t) t)[0]?.bind
        (·[t]?)).getD none := by
  rw [convert_eq p hio]
  simp [Netlist.out,Netlist.sem,convertDrawing,convertOutInputs]

private theorem convertOutInputs_prefix (p : ConvertP) (w : ℕ)
    (inp : ℕ → ℕ → Option TV) (T : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, inp 1 s = some ⟨cvInputTy p w,x s⟩) :
    ConvertRunInputPrefix p w (convertOutInputs inp T) T x := by
  intro s hs
  simpa [convertOutInputs,show s < T+1 by omega] using hx s hs

/-- The returned netlist's physical raw-word contract, including clipped
source constants and unrestricted input bit patterns on a valid slice. -/
theorem convert_out_raw_value (p : ConvertP) (w : ℕ) (hw : 0 < w)
    (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨cvInputTy p w,x s⟩)
    (nl : Netlist CV) (hg : convertNl p = .ok nl) :
    nl.out inp fuel 1 t =
      some ⟨cvOutputTy p,delayed p.latency 0 (fun s => cvRawWord p w (x s)) t⟩ := by
  rw [convert_eq p hio] at hg
  cases Except.ok.inj hg
  rw [convertDrawing_out_eq_sem p hio]
  exact convert_sem_raw_value p w hw hio hc _ fuel t x
    (convertOutInputs_prefix p w inp t x hx) t (Nat.le_refl t)

/-- Physical conversion rounds the selected earlier signed word, fits the
configured output overflow mode and encodes the declared output width. -/
theorem convert_out_value (p : ConvertP) (w : ℕ) (hw : 0 < w)
    (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨cvInputTy p w,x s⟩)
    (hfit : ∀ s ≤ t, x s < 2^w) (nl : Netlist CV) (hg : convertNl p = .ok nl) :
    nl.out inp fuel 1 t =
      some ⟨cvOutputTy p,delayed p.latency 0 (fun s => cvWord p w (x s)) t⟩ := by
  rw [convert_eq p hio] at hg
  cases Except.ok.inj hg
  rw [convertDrawing_out_eq_sem p hio]
  exact convert_sem_value p w hw ho hio hc _ fuel t x
    (convertOutInputs_prefix p w inp t x hx) hfit t (Nat.le_refl t)

/-- The decoded physical output is the exact delayed fitted rounded integer,
including zero during pipeline startup. -/
theorem convert_out_decoded (p : ConvertP) (w : ℕ) (hw : 0 < w)
    (hout : 0 < p.nBitsOut) (ho : 0 ≤ p.binPtOut)
    (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨cvInputTy p w,x s⟩)
    (hfit : ∀ s ≤ t, x s < 2^w) (nl : Netlist CV) (hg : convertNl p = .ok nl) :
    (nl.out inp fuel 1 t).map TV.val =
      some (delayed p.latency 0 (fun s => fit p.o true p.nBitsOut
        (Fixed.round p.q (ofBits true w (x s)) (cvChop p))) t) := by
  rw [convert_eq p hio] at hg
  cases Except.ok.inj hg
  rw [convertDrawing_out_eq_sem p hio]
  exact convert_sem_decoded p w hw hout ho hio hc _ fuel t x
    (convertOutInputs_prefix p w inp t x hx) hfit t (Nat.le_refl t)

/-- Physical startup bits are zero under the actual source slice domain. -/
theorem convert_out_startup (p : ConvertP) (w : ℕ) (hw : 0 < w)
    (hio : p.binPtOut ≤ p.binPtIn) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨cvInputTy p w,x s⟩)
    (nl : Netlist CV) (hg : convertNl p = .ok nl) (hstart : t < p.latency) :
    nl.out inp fuel 1 t = some ⟨cvOutputTy p,0⟩ := by
  rw [convert_out_raw_value p w hw hio hc inp fuel t x hx nl hg,
    delayed_of_lt 0 _ hstart]

end Casper.Convert
