/- Public generated semantics, startup, dispatch, and output-port corollaries. -/
import CasperLean.Blocks.TwiddleStageTwoDataProofs
import CasperLean.Blocks.TwiddleStageTwoAlignment

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The real source dispatcher resolves stage two to its proved actual runner. -/
theorem twiddleStageTwo_subSem (p : TwiddleP) (hn : p.nInputs≠0) (hf : p.floatingPoint=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency) :
    subSem (twiddle "twiddle_stage_2" p) =
      .ok (fun ins T => twiddleStageTwoRunStreams p ins T) := by
  change subSem (twiddleStage2 p) = _
  rw [twiddleStageTwo_eq p hn hf hm hl]
  simp [subSem,twiddleStageTwoRaw_run,pure,Except.pure]

/-- After startup the packed halves select either (real,imag) or (imag,saturating −real),
using the proved counter phase at t−MCA and the original input at t−totalLatency. -/
theorem twiddleStageTwoData_after (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (t : ℕ) (ht : twiddleStageTwoLatency p≤t) :
    twiddleStageTwoData p x rst en t =
      mungeOutput (List.replicate (2*p.nInputs) p.inputBitWidth) (complexConjOutputOrder p.nInputs)
        .unsigned 0
        (if twiddleStageTwoSelect p rst en (t-twiddleStageTwoMca p)=0 then
          complexConjHalf p.nInputs p.inputBitWidth (x (t-twiddleStageTwoLatency p)) 0 *
              2^(p.nInputs*p.inputBitWidth) +
            complexConjHalf p.nInputs p.inputBitWidth (x (t-twiddleStageTwoLatency p)) 1
         else complexConjHalf p.nInputs p.inputBitWidth (x (t-twiddleStageTwoLatency p)) 1 *
              2^(p.nInputs*p.inputBitWidth) + twiddleStageTwoNegNow p x (t-twiddleStageTwoLatency p)) := by
  unfold twiddleStageTwoData
  rw [twiddleStageTwoReal_after p x rst en t ht,twiddleStageTwoImag_after p x rst en hm hl t ht]
  split_ifs <;> rfl

/-- Reinterleaving masks every output field to its declared width. -/
theorem twiddleStageTwoData_fitted (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool) (t : ℕ) :
    (twiddleStageTwoData p x rst en t).bits < 2^(2*p.nInputs*p.inputBitWidth) := by
  have h := mungeOutput_fitted (List.replicate (2*p.nInputs) p.inputBitWidth)
    (complexConjOutputOrder p.nInputs) .unsigned 0
    (twiddleStageTwoReal p x rst en t * 2^(p.nInputs*p.inputBitWidth) + twiddleStageTwoImag p x rst en t)
  change (twiddleStageTwoData p x rst en t).bits < 2^(twiddleStageTwoData p x rst en t).ty.w at h
  simpa using h

/-- In synchronous free run, the selector is the alternating half-period bit itself. -/
theorem twiddleStageTwoSelect_half_period (p : TwiddleP) (ha : p.async=false)
    (hfft : 2≤p.FFTSize) (en : ℕ → Bool) (t : ℕ) :
    twiddleStageTwoSelect p (fun _ => false) en t = (t / 2^(p.FFTSize-2)) % 2 := by
  rw [twiddleStageTwoSelect_free_sync p ha]
  have hp : 2^(p.FFTSize-1) = 2^(p.FFTSize-2)*2 := by
    rw [show p.FFTSize-1=p.FFTSize-2+1 by omega,pow_succ]
  rw [hp,Nat.mod_mul,Nat.add_comm,Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]
  simp

variable (p : TwiddleP) (hn : p.nInputs≠0) (hf : p.floatingPoint=false)
  (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
  (fuel T : ℕ) (ins : Array (Array (Option TV)))
include hn hf hm hl

/-- Actual generated a timing, with a finite present input prefix. -/
theorem twiddleStageTwo_sem_a_value  (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (twiddleStage2 p) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (twiddleStageTwoLatency p) 0 x t⟩ := by
  rw [twiddleStageTwo_sem p hn hf hm hl]
  exact twiddleStageTwoRunStreams_a_value p ins T ty x hx t ht

/-- Actual generated sync timing, with a finite present input prefix. -/
theorem twiddleStageTwo_sem_sync_value  (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (twiddleStage2 p) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (twiddleStageTwoLatency p) 0 x t⟩ := by
  rw [twiddleStageTwo_sem p hn hf hm hl]
  exact twiddleStageTwoRunStreams_sync_value p ins T ty x hx t ht

/-- Actual generated valid timing, with a finite present input prefix. -/
theorem twiddleStageTwo_sem_valid_value (ha : p.async=true) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (twiddleStage2 p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (twiddleStageTwoLatency p) 0 x t⟩ := by
  rw [twiddleStageTwo_sem p hn hf hm hl]
  exact twiddleStageTwoRunStreams_valid_value p ins T ha ty x hx t ht

omit hn in
/-- The actual generated data output starts at packed zero, for either counter-enable layout. -/
theorem twiddleStageTwo_sem_data_startup (hnp : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (hfft : 2≤p.FFTSize)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (rst en : ℕ → Bool)
    (hr : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s)))
    (he : p.async=true → ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s)))
    (t : ℕ) (ht : t≤T) (hstart : t<twiddleStageTwoLatency p) :
    ((Netlist.sem fuel (twiddleStage2 p) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ := by
  rw [twiddleStageTwo_sem_data_value p hnp hw hbp hfft ins T ty x hwidth hx rst en hr he hf hm hl fuel t ht,
    twiddleStageTwoData_startup p x rst en hm hl t hstart]

omit hn fuel T ins in
/-- The actual physical output interface returns the exact counter-controlled packed datapath. -/
theorem twiddleStageTwo_out_data_value (hnp : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (hfft : 2≤p.FFTSize)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (rst en : ℕ → Bool) (fuel t : ℕ) (hwidth : ty.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤t, inp 2 s = some ⟨ty,x s⟩)
    (hr : ∀ s≤t, inp 3 s = some (twiddleStageTwoControl (rst s)))
    (he : p.async=true → ∀ s≤t, inp 4 s = some (twiddleStageTwoControl (en s)))
    (nl : Netlist TW) (hg : twiddleStage2 p = .ok nl) :
    nl.out inp fuel 2 t = some (twiddleStageTwoData p x rst en t) := by
  rw [twiddleStageTwo_eq p (by omega) hf hm hl] at hg
  cases Except.ok.inj hg
  rw [twiddleStageTwoRaw_out]
  apply twiddleStageTwoRunStreams_data_value p hnp hw hbp hfft
    (twiddleStageTwoRunOutInputs p inp t) t ty x hwidth _ rst en _ _ t (Nat.le_refl t)
  · intro s hs
    cases ha : p.async <;> simp [twiddleStageTwoRunOutInputs,ha,show s<t+1 by omega,hx s hs]
  · intro s hs
    cases ha : p.async <;> simp [twiddleStageTwoRunOutInputs,ha,show s<t+1 by omega,hr s hs]
  · intro ha s hs
    simp [twiddleStageTwoRunOutInputs,ha,show s<t+1 by omega,he ha s hs]

end Casper.Blocks
