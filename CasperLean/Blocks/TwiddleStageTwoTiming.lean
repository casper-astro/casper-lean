/- Finite-prefix timing and actual counter controls for stage-two twiddle. -/
import CasperLean.Blocks.TwiddleStageTwoRunProofs
import CasperLean.Blocks.TwiddleStageTwoCounter
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Ordinary source delays are not gated by the stage-two valid/enable signal. -/
theorem twiddleStageTwoRunDelay_value (ins : Array (Array (Option TV))) (T L : ℕ)
    (src : Array (Option TV)) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, src[s]?.getD none = some ⟨ty,x s⟩) (t : ℕ) (ht : t≤T) :
    ((runBlockStreams ins T (.delay L true) [src])[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  by_cases hle : L≤t
  · simp [runBlockStreams,show t<T+1 by omega,hx t ht,hx (t-L) (by omega),delayed,hle]
  · simp [runBlockStreams,show t<T+1 by omega,hx t ht,delayed,hle]

private theorem ts2_input (ins : Array (Array (Option TV))) (T k s : ℕ) (hs : s≤T) :
    (twiddleStageTwoRunInput ins T k)[s]?.getD none = (ins[k]?.bind (·[s]?)).getD none := by
  simp [twiddleStageTwoRunInput,show s<T+1 by omega]

variable (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ)

theorem twiddleStageTwoRunA_value (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunPreDelay p ins T 0)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (twiddleStageTwoLatency p) 0 x t⟩ := by
  change ((runBlockStreams ins T (.delay (twiddleStageTwoLatency p) true)
    [twiddleStageTwoRunInput ins T 0])[0]?.bind (·[t]?)).getD none = _
  apply twiddleStageTwoRunDelay_value (ht := ht)
  intro s hs
  rw [ts2_input ins T 0 s hs]
  exact hx s hs

theorem twiddleStageTwoRunReset_value (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunPreDelay p ins T 7)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (p.bramLatency) 0 x t⟩ := by
  change ((runBlockStreams ins T (.delay (p.bramLatency) true)
    [twiddleStageTwoRunInput ins T 2])[0]?.bind (·[t]?)).getD none = _
  apply twiddleStageTwoRunDelay_value (ht := ht)
  intro s hs
  rw [ts2_input ins T 2 s hs]
  exact hx s hs

theorem twiddleStageTwoRunEnable_value (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunPreDelay p ins T 1)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (p.bramLatency) 0 x t⟩ := by
  change ((runBlockStreams ins T (.delay (p.bramLatency) true)
    [twiddleStageTwoRunInput ins T 3])[0]?.bind (·[t]?)).getD none = _
  apply twiddleStageTwoRunDelay_value (ht := ht)
  intro s hs
  rw [ts2_input ins T 3 s hs]
  exact hx s hs

theorem twiddleStageTwoRunSync_value (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunLateDelay p ins T 8)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (twiddleStageTwoLatency p) 0 x t⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 7) T 0)[s]?.getD none =
        some ⟨ty,delayed p.bramLatency 0 x s⟩ := by
    simpa [twiddleStageTwoRunAt,run_sample_default] using twiddleStageTwoRunReset_value p ins T ty x hx s hs
  have h := twiddleStageTwoRunDelay_value ins T (twiddleStageTwoMca p)
    (twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 7) T 0) ty
    (delayed p.bramLatency 0 x) hi t ht
  simpa [twiddleStageTwoRunLateDelay,twiddleStageTwoPrims,twiddleStageTwoDelayLatency,
    delayed_delayed,twiddleStageTwoLatency,Nat.add_comm] using h

theorem twiddleStageTwoRunValid_value (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunLateDelay p ins T 9)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (twiddleStageTwoLatency p) 0 x t⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 1) T 0)[s]?.getD none =
        some ⟨ty,delayed p.bramLatency 0 x s⟩ := by
    simpa [twiddleStageTwoRunAt,run_sample_default] using twiddleStageTwoRunEnable_value p ins T ty x hx s hs
  have h := twiddleStageTwoRunDelay_value ins T (twiddleStageTwoMca p)
    (twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 1) T 0) ty
    (delayed p.bramLatency 0 x) hi t ht
  simpa [twiddleStageTwoRunLateDelay,twiddleStageTwoPrims,twiddleStageTwoDelayLatency,
    delayed_delayed,twiddleStageTwoLatency,Nat.add_comm] using h

theorem twiddleStageTwoRunStreams_a_value  (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunStreams p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (twiddleStageTwoLatency p) 0 x t⟩ := by
  cases ha : p.async <;>
    simpa [twiddleStageTwoRunStreams,twiddleStageTwoRunAt,run_sample_default,ha] using
      twiddleStageTwoRunA_value p ins T ty x hx t ht

theorem twiddleStageTwoRunStreams_sync_value  (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunStreams p ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (twiddleStageTwoLatency p) 0 x t⟩ := by
  cases ha : p.async <;>
    simpa [twiddleStageTwoRunStreams,twiddleStageTwoRunAt,run_sample_default,ha] using
      twiddleStageTwoRunSync_value p ins T ty x hx t ht

theorem twiddleStageTwoRunStreams_valid_value (ha : p.async=true) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunStreams p ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (twiddleStageTwoLatency p) 0 x t⟩ := by

    simpa [twiddleStageTwoRunStreams,twiddleStageTwoRunAt,run_sample_default,ha] using
      twiddleStageTwoRunValid_value p ins T ty x hx t ht

end Casper.Blocks
