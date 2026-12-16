/- Independent miscellaneous-data timing through actual cosin child runners. -/
import CasperLean.Blocks.CosinRunSharedInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (dist : Bool) (hb : 2≤p.tableBits) (hm : p.misc=true) (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
include hm hx

theorem cosinRunSharedMisc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedMisc p dist ins T)[0]?.bind (·[t]?)).getD none=some ⟨ty,x t⟩ := by
  simp [cosinRunSharedMisc,cosinRunSharedPrims,hm,runBlockStreams,show t<T+1 by omega,hx t ht]

include h1 hb in
/-- The address child forwards misc independently of its address input. -/
theorem cosinRunSharedAddress_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedAddress p dist ins T true)[2]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 x t⟩ := by
  let srcs := #[cosinRunAt (cosinRunSharedAssert p dist ins T) T 0,cosinRunAt (cosinRunSharedMisc p dist ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunSharedMisc_value p dist hm ins T ty x hx s hs
  have h := cosinRunHalfMisc_value p true srcs T ty x hi t ht
  unfold cosinRunSharedAddress
  simp only [ite_true,cosinRunSharedPrims]
  rw [run_lib_sample ins T _ _ 2 3 _ _ 2 t (by omega),h1]
  have hr := cosinRunHalf_sem p true hb 64 T srcs
  simp only [ite_true,srcs] at hr
  rw [hr]
  simpa [srcs,cosinRunHalfStreams,cosinRunAt,run_sample_default] using h

include h1 hb in
theorem cosinRunSharedMiscBram_value (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedMiscBram p dist ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p+p.bramLatency) 0 x t⟩ := by
  have hi (s : ℕ) (hs : s≤T) : (cosinRunAt (cosinRunSharedAddress p dist ins T true) T 2)[s]?.getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 x s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunSharedAddress_misc_value p dist hb hm h1 ins T ty x hx s hs
  have h := cosinRunDelay_value ins T p.bramLatency true _ ty (delayed (cosinRunAddressLatency p) 0 x) hi t ht
  simpa [cosinRunSharedMiscBram,cosinRunSharedPrims,delayed_delayed,Nat.add_comm] using h

include h1 hb in
theorem cosinRunSharedInvertStage_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedInvertStage p dist ins T true)[1]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  let srcs := #[cosinRunAt (cosinRunSharedFlagBram p dist ins T true) T 0,
    cosinRunAt (cosinRunSharedRam p dist ins T) T 1,cosinRunAt (cosinRunSharedMiscBram p dist ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[2]?.bind (·[s]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p+p.bramLatency) 0 x s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunSharedMiscBram_value p dist hb hm h1 ins T ty x hx s hs
  have h := cosinRunInvert_sem_misc p srcs T 64 ty (delayed (cosinRunAddressLatency p+p.bramLatency) 0 x) hi t ht
  unfold cosinRunSharedInvertStage
  simp only [ite_true,cosinRunSharedPrims,cosinRunPackedInvert]
  rw [run_lib_sample ins T _ _ 3 2 _ _ 1 t (by omega)]
  simpa [srcs,pure,Except.pure,delayed_delayed,cosinRunAddressLatency,cosinLatency,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

include h1 hb in
/-- The third physical output has total latency even when theta/data are absent. -/
theorem cosinRunSharedStreams_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunSharedStreams p dist ins T)[2]?.bind (·[t]?)).getD none=some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  simpa [cosinRunSharedStreams,cosinRunAt,run_sample_default,hm] using
    cosinRunSharedInvertStage_misc_value p dist hb hm h1 ins T ty x hx t ht

include h1 hb in
/-- Finite-prefix miscellaneous data of the actual generated shared RAM branch. -/
theorem cosinRunShared_sem_misc_value (h : CosinRunHalfShared p)
    (hbr : p.bram=if dist then "distributed RAM" else "BRAM") (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (cosin p) ins T)[2]?.bind (·[t]?)).getD none=some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  rw [cosinRunShared_sem p dist h hb hbr]
  exact cosinRunSharedStreams_misc_value p dist hb hm h1 ins T ty x hx t ht

end Casper.Blocks
