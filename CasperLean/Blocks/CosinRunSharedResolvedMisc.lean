/- Independent misc-output timing through the resolved shared-cosine circuit. -/
import CasperLean.Blocks.CosinRunSharedResolvedProofs
import CasperLean.Blocks.CosinRunSharedMisc

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (dist : Bool) (words : Array ℕ)
  (hb : 2≤p.tableBits) (hm : p.misc=true) (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
include hb hm h1 hx

theorem cosinRunSharedResolvedInvertStage_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedResolvedInvertStage p dist words ins T true)[1]?.bind
      (·[t]?)).getD none =
      some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  let srcs := #[cosinRunAt (cosinRunSharedFlagBram p dist ins T true) T 0,
    cosinRunAt (cosinRunSharedResolvedRam p dist words ins T) T 1,
    cosinRunAt (cosinRunSharedMiscBram p dist ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[2]?.bind (·[s]?)).getD none =
      some ⟨ty,delayed (cosinRunAddressLatency p+p.bramLatency) 0 x s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using
      cosinRunSharedMiscBram_value p dist hb hm h1 ins T ty x hx s hs
  have h := cosinRunInvert_sem_misc p srcs T 64 ty
    (delayed (cosinRunAddressLatency p+p.bramLatency) 0 x) hi t ht
  unfold cosinRunSharedResolvedInvertStage
  simp only [ite_true,cosinRunSharedPrims,cosinRunPackedInvert]
  rw [run_lib_sample ins T _ _ 3 2 _ _ 1 t (by omega)]
  simpa [srcs,pure,Except.pure,delayed_delayed,cosinRunAddressLatency,
    cosinLatency,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem cosinRunSharedResolvedStreams_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedResolvedStreams p dist words ins T)[2]?.bind
      (·[t]?)).getD none =
      some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  simpa [cosinRunSharedResolvedStreams,cosinRunAt,run_sample_default,hm] using
    cosinRunSharedResolvedInvertStage_misc_value p dist words hb hm h1 ins T ty x hx t ht

/-- Misc data is unaffected by the declared ROM image, even when address/data
    samples are absent. -/
theorem cosinRunSharedResolved_sem_misc_value (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (.ok (cosinRunSharedResolvedRaw p dist words)) ins T)[2]?.bind
      (·[t]?)).getD none =
      some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  rw [cosinRunSharedResolved_sem p dist words fuel ins T]
  exact cosinRunSharedResolvedStreams_misc_value p dist words hb hm h1 ins T ty x hx t ht

end Casper.Blocks
