/- Phase selection derived from the actual reset/enable counter and MSB slice. -/
import CasperLean.Blocks.TwiddleStageTwoTiming

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem ts2_control_delay (L : ℕ) (x : ℕ → Bool) (t : ℕ) :
    (⟨{w:=1},delayed L 0 (fun s => if x s then 1 else 0) t⟩ : TV) =
      twiddleStageTwoControl (delayed L false x t) := by
  by_cases h : L≤t <;> simp [delayed,h,twiddleStageTwoControl]

variable (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ)

/-- The source's actual counter phase, including reset priority and delayed async enable. -/
def twiddleStageTwoRunPhase (rst en : ℕ → Bool) : ℕ → ℕ :=
  twiddleStageTwoPhase (p.FFTSize-1) p.async
    (delayed p.bramLatency false rst) (delayed p.bramLatency false en)

/-- Only earlier controls enter the counter state; finite-prefix presence is sufficient. -/
theorem twiddleStageTwoRunCounter_value (rst en : ℕ → Bool)
    (hr : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s)))
    (he : p.async=true → ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s)))
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunCounter p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.FFTSize-1},twiddleStageTwoRunPhase p rst en t⟩ := by
  have hreset (s : ℕ) (hs : s≤T) :
      (twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 7) T 0)[s]?.getD none =
        some (twiddleStageTwoControl (delayed p.bramLatency false rst s)) := by
    have h := twiddleStageTwoRunReset_value p ins T {w:=1}
      (fun u => if rst u then 1 else 0) hr s hs
    simpa [twiddleStageTwoRunAt,run_sample_default,ts2_control_delay] using h
  have henable (ha : p.async=true) (s : ℕ) (hs : s≤T) :
      (twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 1) T 0)[s]?.getD none =
        some (twiddleStageTwoControl (delayed p.bramLatency false en s)) := by
    have h := twiddleStageTwoRunEnable_value p ins T {w:=1}
      (fun u => if en u then 1 else 0) (he ha) s hs
    simpa [twiddleStageTwoRunAt,run_sample_default,ts2_control_delay] using h
  unfold twiddleStageTwoRunCounter
  rw [show twiddleStageTwoPrims p .counter = .counter {w:=p.FFTSize-1,rst:=true,en:=p.async} from rfl,
    twiddleStageTwoCounter_sample _ ins T t ht]
  apply twiddleStageTwoCounter_value
  intro s hs
  cases ha : p.async
  · simp [hreset s (by omega)]
  · simp [hreset s (by omega),henable ha s (by omega)]

/-- The MSB slice is exactly one unsigned bit of the computed counter. -/
theorem twiddleStageTwo_slice_comb (w z : ℕ) (hw : 0<w) :
    (Prim.sliceU 1 0 false).evalComb [⟨{w:=w},z⟩] =
      some ⟨{w:=1},z / 2^(w-1) % 2⟩ := by
  have hn : ((w:ℤ)-1).toNat=w-1 := by omega
  simp [Prim.evalComb,Prim.sliceTy,hn,Nat.ne_of_gt hw]

/-- Selection is derived from the actual counter, rather than assumed as an ideal clock. -/
theorem twiddleStageTwoRunSlice_value (hfft : 2≤p.FFTSize) (rst en : ℕ → Bool)
    (hr : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s)))
    (he : p.async=true → ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s)))
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunSlice p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=1},twiddleStageTwoRunPhase p rst en t / 2^(p.FFTSize-2) % 2⟩ := by
  have hc (s : ℕ) (hs : s≤T) :
      (twiddleStageTwoRunAt (twiddleStageTwoRunCounter p ins T) T 0)[s]?.getD none =
      some ⟨{w:=p.FFTSize-1},twiddleStageTwoRunPhase p rst en s⟩ := by
    simpa [twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunCounter_value p ins T rst en hr he s hs
  unfold twiddleStageTwoRunSlice
  have hcomb (s : ℕ) (_hs : s≤T) := twiddleStageTwo_slice_comb (p.FFTSize-1)
    (twiddleStageTwoRunPhase p rst en s) (by omega)
  simpa [twiddleStageTwoPrims,Prim.latency,Nat.sub_sub] using
    run_unary_delayed ins T (.sliceU 1 0 false)
      (twiddleStageTwoRunAt (twiddleStageTwoRunCounter p ins T) T 0)
      rfl rfl (by intro n h; cases h)
      (fun s => ⟨{w:=p.FFTSize-1},twiddleStageTwoRunPhase p rst en s⟩) {w:=1}
      (fun s => twiddleStageTwoRunPhase p rst en s / 2^(p.FFTSize-1-1) % 2)
      hc hcomb t ht

end Casper.Blocks
