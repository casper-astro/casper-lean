/- Source latency alignment and free-running phase consequences. -/
import CasperLean.Blocks.TwiddleStageTwoDataValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem ts2_neg_after (ls : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ)
    (t : ℕ) (ht : L≤t) : busNegateOutput ls L x t = busNegateOutput ls 0 x (t-L) := by
  have hv (i : ℕ) : busNegateLaneValue ls L x t i = busNegateLaneValue ls 0 x (t-L) i := by
    simp [busNegateLaneValue,delayed,ht]
  simp only [busNegateOutput,hv]

/-- The immediate packed signed saturating negation of the real half. -/
def twiddleStageTwoNegNow (p : TwiddleP) (x : ℕ → ℕ) (t : ℕ) : ℕ :=
  (busNegateOutput (List.replicate p.nInputs ⟨p.inputBitWidth,p.binPtIn,.saturate⟩) 0
    (fun s => complexConjHalf p.nInputs p.inputBitWidth (x s) 0) t).bits

/-- Both real branches sample the input exactly total latency cycles earlier. -/
theorem twiddleStageTwoReal_after (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool)
    (t : ℕ) (ht : twiddleStageTwoLatency p≤t) :
    twiddleStageTwoReal p x rst en t =
      if twiddleStageTwoSelect p rst en (t-twiddleStageTwoMca p)=0 then
        complexConjHalf p.nInputs p.inputBitWidth (x (t-twiddleStageTwoLatency p)) 0
      else complexConjHalf p.nInputs p.inputBitWidth (x (t-twiddleStageTwoLatency p)) 1 := by
  have hm : twiddleStageTwoMca p≤t := by unfold twiddleStageTwoLatency at ht; omega
  have hb : p.bramLatency≤t-twiddleStageTwoMca p := by unfold twiddleStageTwoLatency at ht; omega
  simp [twiddleStageTwoReal,delayed,hm,hb,Nat.sub_sub,twiddleStageTwoLatency,Nat.add_comm]

/-- The negative and unchanged imaginary branches have the same source sample and selector.
The explicit initializer latency guards are necessary for this alignment. -/
theorem twiddleStageTwoImag_after (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (t : ℕ) (ht : twiddleStageTwoLatency p≤t) :
    twiddleStageTwoImag p x rst en t =
      if twiddleStageTwoSelect p rst en (t-twiddleStageTwoMca p)=0 then
        complexConjHalf p.nInputs p.inputBitWidth (x (t-twiddleStageTwoLatency p)) 1
      else twiddleStageTwoNegNow p x (t-twiddleStageTwoLatency p) := by
  have htotal : twiddleStageTwoLatency p = p.bramLatency+p.multLatency+p.addLatency+p.convLatency := by
    unfold twiddleStageTwoLatency twiddleStageTwoMca; omega
  have h1 : 1≤t := by unfold twiddleStageTwoLatency at ht; omega
  have hs : twiddleStageTwoMca p-1≤t-1 := by unfold twiddleStageTwoLatency at ht; omega
  have hsel : t-1-(twiddleStageTwoMca p-1)=t-twiddleStageTwoMca p := by omega
  have hb : p.bramLatency≤t-twiddleStageTwoMca p := by unfold twiddleStageTwoLatency at ht; omega
  have hi : t-twiddleStageTwoMca p-p.bramLatency=t-twiddleStageTwoLatency p := by
    unfold twiddleStageTwoLatency; omega
  have he : p.bramLatency+p.multLatency+p.addLatency-2≤t-1 := by omega
  have hk : 1+p.convLatency≤t-1-(p.bramLatency+p.multLatency+p.addLatency-2) := by omega
  have hn : t-1-(p.bramLatency+p.multLatency+p.addLatency-2)-(1+p.convLatency)=
      t-twiddleStageTwoLatency p := by omega
  simp only [twiddleStageTwoImag,delayed_of_le 0 _ h1,delayed_of_le 0 _ hs,hsel,
    delayed_of_le 0 _ hb,hi,delayed_of_le 0 _ he]
  split_ifs
  · rfl
  · unfold twiddleStageTwoNegValue twiddleStageTwoNegNow
    rw [ts2_neg_after _ _ _ _ hk,hn]

private theorem ts2_phase_sync (w : ℕ) (en : ℕ → Bool) (t : ℕ) :
    twiddleStageTwoPhase w false (fun _ => false) en t=t%2^w := by
  induction t with
  | zero => simp [twiddleStageTwoPhase]
  | succ t ih => simp [twiddleStageTwoPhase,ih,Nat.add_mod]

/-- With synchronous free running and no sync pulses, the counter is modulo 2^(FFTSize−1). -/
theorem twiddleStageTwoRunPhase_free_sync (p : TwiddleP) (ha : p.async=false)
    (en : ℕ → Bool) (t : ℕ) :
    twiddleStageTwoRunPhase p (fun _ => false) en t = t%2^(p.FFTSize-1) := by
  have hz : delayed p.bramLatency false (fun _ => false) = fun _ => false := by
    funext s; simp [delayed]
  simp only [twiddleStageTwoRunPhase,ha,hz]
  exact ts2_phase_sync _ _ t

/-- The free-running selector changes at half-period boundaries; the data uses the selector
at t−MCA, as proved by the alignment theorems above. -/
theorem twiddleStageTwoSelect_free_sync (p : TwiddleP) (ha : p.async=false)
    (en : ℕ → Bool) (t : ℕ) :
    twiddleStageTwoSelect p (fun _ => false) en t =
      (t%2^(p.FFTSize-1)) / 2^(p.FFTSize-2) % 2 := by
  simp [twiddleStageTwoSelect,twiddleStageTwoRunPhase_free_sync p ha]

/-- Every real-half bit is zero during the total pipeline startup. -/
theorem twiddleStageTwoReal_startup (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool)
    (t : ℕ) (ht : t<twiddleStageTwoLatency p) : twiddleStageTwoReal p x rst en t=0 := by
  unfold twiddleStageTwoReal
  by_cases hm : twiddleStageTwoMca p≤t
  · have hb : ¬p.bramLatency≤t-twiddleStageTwoMca p := by unfold twiddleStageTwoLatency at ht; omega
    simp [delayed,hm,hb]
  · simp [delayed,hm]

/-- Every imaginary-half bit is zero during startup, including the longer negative branch. -/
theorem twiddleStageTwoImag_startup (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (t : ℕ) (ht : t<twiddleStageTwoLatency p) : twiddleStageTwoImag p x rst en t=0 := by
  have htotal : twiddleStageTwoLatency p = p.bramLatency+p.multLatency+p.addLatency+p.convLatency := by
    unfold twiddleStageTwoLatency twiddleStageTwoMca; omega
  by_cases h1 : 1≤t
  · simp only [twiddleStageTwoImag,delayed_of_le 0 _ h1]
    split_ifs
    · by_cases hs : twiddleStageTwoMca p-1≤t-1
      · have hb : ¬p.bramLatency≤t-1-(twiddleStageTwoMca p-1) := by
          unfold twiddleStageTwoLatency at ht; omega
        simp [delayed,hs,hb]
      · simp [delayed,hs]
    · by_cases he : p.bramLatency+p.multLatency+p.addLatency-2≤t-1
      · have hk : t-1-(p.bramLatency+p.multLatency+p.addLatency-2)<1+p.convLatency := by omega
        simp [delayed,he,twiddleStageTwoNegValue,busNegateOutput_startup _ _ _ _ hk]
      · simp [delayed,he]
  · simp [twiddleStageTwoImag,delayed,h1]

private theorem ts2_munge_zero (ws ord : List ℕ) (a : Arith) (bp : ℤ) :
    (mungeOutput ws ord a bp 0).bits=0 := by
  change Casper.concat (ord.map fun j => (Casper.field ws 0 j,ws.getD j 0))=0
  induction ord with
  | nil => rfl
  | cons q qs ih =>
    simp only [Casper.field,Nat.zero_div,Nat.zero_mod,List.getD] at ih
    simp [Casper.concat,Casper.field,ih]

@[simp] theorem twiddleStageTwoData_ty (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool) (t : ℕ) :
    (twiddleStageTwoData p x rst en t).ty={w:=2*p.nInputs*p.inputBitWidth} := by
  simp [twiddleStageTwoData,mungeOutput]

/-- Packed zero startup follows from the original paths and final reinterleaving. -/
theorem twiddleStageTwoData_startup (p : TwiddleP) (x : ℕ → ℕ) (rst en : ℕ → Bool)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (t : ℕ) (ht : t<twiddleStageTwoLatency p) :
    twiddleStageTwoData p x rst en t=⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ := by
  have hb : (twiddleStageTwoData p x rst en t).bits=0 := by
    simp [twiddleStageTwoData,twiddleStageTwoReal_startup p x rst en t ht,
      twiddleStageTwoImag_startup p x rst en hm hl t ht,ts2_munge_zero]
  have hty := twiddleStageTwoData_ty p x rst en t
  cases hv : twiddleStageTwoData p x rst en t with
  | mk ty bits =>
    simp [hv] at hb hty
    subst ty
    subst bits
    rfl

end Casper.Blocks
