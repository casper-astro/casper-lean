/- Independent miscellaneous-data timing through actual cosin child runners. -/
import CasperLean.Blocks.CosinRunPackedInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (hm : p.misc=true) (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
include hm hx

theorem cosinRunPackedMisc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedMisc p ins T)[0]?.bind (·[t]?)).getD none=some ⟨ty,x t⟩ := by
  simp [cosinRunPackedMisc,cosinRunPackedPrims,hm,runBlockStreams,show t<T+1 by omega,hx t ht]

include h1 in
/-- The address child forwards misc independently of its address input. -/
theorem cosinRunPackedAddress_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedAddress p ins T true)[2]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 x t⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedAssert p ins T) T 0,cosinRunAt (cosinRunPackedMisc p ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunPackedMisc_value p hm ins T ty x hx s hs
  have h := cosinRunDirectMisc_value p srcs T ty x hi t ht
  unfold cosinRunPackedAddress
  simp only [ite_true,cosinRunPackedPrims]
  rw [run_lib_sample ins T _ _ 2 3 _ _ 2 t (by omega),cosinRunDirect_sem p p.output1 (Or.inr h1)]
  simpa [srcs,cosinRunDirectStreams,cosinRunAt,run_sample_default] using h

include h1 in
theorem cosinRunPackedMiscBram_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedMiscBram p ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p+p.bramLatency) 0 x t⟩ := by
  have hi (s : ℕ) (hs : s≤T) : (cosinRunAt (cosinRunPackedAddress p ins T true) T 2)[s]?.getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 x s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunPackedAddress_misc_value p hm h1 ins T ty x hx s hs
  have h := cosinRunDelay_value ins T p.bramLatency true _ ty (delayed (cosinRunAddressLatency p) 0 x) hi t ht
  simpa [cosinRunPackedMiscBram,cosinRunPackedPrims,delayed_delayed,Nat.add_comm] using h

include h1 in
theorem cosinRunPackedInvertStage_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedInvertStage p ins T true)[1]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedFlagBram p ins T true) T 0,
    cosinRunAt (cosinRunPackedSplit p ins T) T 1,cosinRunAt (cosinRunPackedMiscBram p ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[2]?.bind (·[s]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p+p.bramLatency) 0 x s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunPackedMiscBram_value p hm h1 ins T ty x hx s hs
  have h := cosinRunInvert_sem_misc p srcs T 64 ty (delayed (cosinRunAddressLatency p+p.bramLatency) 0 x) hi t ht
  unfold cosinRunPackedInvertStage
  simp only [ite_true,cosinRunPackedPrims,cosinRunPackedInvert]
  rw [run_lib_sample ins T _ _ 3 2 _ _ 1 t (by omega)]
  simpa [srcs,pure,Except.pure,delayed_delayed,cosinRunAddressLatency,cosinLatency,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

include h1 in
/-- The third physical output has total latency even when theta/data are absent. -/
theorem cosinRunPackedStreams_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedStreams p ins T)[2]?.bind (·[t]?)).getD none=some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  simpa [cosinRunPackedStreams,cosinRunAt,run_sample_default,hm] using
    cosinRunPackedInvertStage_misc_value p hm h1 ins T ty x hx t ht

include h1 in
/-- Finite-prefix miscellaneous data of the actual generated packed ROM branch. -/
theorem cosinRunPacked_sem_misc_value (h : CosinRunPackedDirect p) (hbits : 3≤p.tableBits)
    (hb : p.bram="BRAM" ∨ p.bram="distributed RAM") (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (cosin p) ins T)[2]?.bind (·[t]?)).getD none=some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  rw [cosinRunPacked_sem p h hbits hb]
  exact cosinRunPackedStreams_misc_value p hm h1 ins T ty x hx t ht

end Casper.Blocks
