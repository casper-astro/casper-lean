/- Independent miscellaneous-data timing through actual cosin child runners. -/
import CasperLean.Blocks.CosinRunPackedHalfInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (hb : 2≤p.tableBits) (hm : p.misc=true) (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
include hm hx

theorem cosinRunPackedHalfMisc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfMisc p ins T)[0]?.bind (·[t]?)).getD none=some ⟨ty,x t⟩ := by
  simp [cosinRunPackedHalfMisc,cosinRunPackedHalfPrims,hm,runBlockStreams,show t<T+1 by omega,hx t ht]

include h1 hb in
/-- The address child forwards misc independently of its address input. -/
theorem cosinRunPackedHalfAddress_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfAddress p ins T true)[2]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 x t⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedHalfAssert p ins T) T 0,cosinRunAt (cosinRunPackedHalfMisc p ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunPackedHalfMisc_value p hm ins T ty x hx s hs
  have h := cosinRunHalfMisc_value p false srcs T ty x hi t ht
  unfold cosinRunPackedHalfAddress
  simp only [ite_true,cosinRunPackedHalfPrims]
  rw [run_lib_sample ins T _ _ 2 3 _ _ 2 t (by omega),cosinRunPackedHalfAddress_sem p p.output1 (Or.inr h1) hb]
  simpa [srcs,cosinRunHalfStreams,cosinRunAt,run_sample_default] using h

include h1 hb in
theorem cosinRunPackedHalfMiscBram_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfMiscBram p ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p+p.bramLatency) 0 x t⟩ := by
  have hi (s : ℕ) (hs : s≤T) : (cosinRunAt (cosinRunPackedHalfAddress p ins T true) T 2)[s]?.getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 x s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunPackedHalfAddress_misc_value p hb hm h1 ins T ty x hx s hs
  have h := cosinRunDelay_value ins T p.bramLatency true _ ty (delayed (cosinRunAddressLatency p) 0 x) hi t ht
  simpa [cosinRunPackedHalfMiscBram,cosinRunPackedHalfPrims,delayed_delayed,Nat.add_comm] using h

include h1 hb in
theorem cosinRunPackedHalfInvertStage_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfInvertStage p ins T true)[1]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedHalfFlagBram p ins T true) T 0,
    cosinRunAt (cosinRunPackedHalfSplit p ins T) T 1,cosinRunAt (cosinRunPackedHalfMiscBram p ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[2]?.bind (·[s]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p+p.bramLatency) 0 x s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunPackedHalfMiscBram_value p hb hm h1 ins T ty x hx s hs
  have h := cosinRunInvert_sem_misc p srcs T 64 ty (delayed (cosinRunAddressLatency p+p.bramLatency) 0 x) hi t ht
  unfold cosinRunPackedHalfInvertStage
  simp only [ite_true,cosinRunPackedHalfPrims,cosinRunPackedHalfInvert]
  rw [run_lib_sample ins T _ _ 3 2 _ _ 1 t (by omega)]
  simpa [srcs,pure,Except.pure,delayed_delayed,cosinRunAddressLatency,cosinLatency,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

include h1 hb in
/-- The third physical output has total latency even when theta/data are absent. -/
theorem cosinRunPackedHalfStreams_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfStreams p ins T)[2]?.bind (·[t]?)).getD none=some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  simpa [cosinRunPackedHalfStreams,cosinRunAt,run_sample_default,hm] using
    cosinRunPackedHalfInvertStage_misc_value p hb hm h1 ins T ty x hx t ht

include h1 hb in
/-- Finite-prefix miscellaneous data of the actual generated packed ROM branch. -/
theorem cosinRunPackedHalf_sem_misc_value (h : CosinRunPackedHalf p)
    (hbr : p.bram="BRAM" ∨ p.bram="distributed RAM") (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (cosin p) ins T)[2]?.bind (·[t]?)).getD none=some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  rw [cosinRunPackedHalf_sem p h hb hbr]
  exact cosinRunPackedHalfStreams_misc_value p hb hm h1 ins T ty x hx t ht

end Casper.Blocks
