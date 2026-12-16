/- Independent miscellaneous-data timing through actual cosin child runners. -/
import CasperLean.Blocks.CosinRunQuarterSharedInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (dist : Bool) (hb : 2≤p.tableBits) (hm : p.misc=true) (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
include hm hx

theorem cosinRunQuarterSharedMisc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedMisc p dist ins T)[0]?.bind (·[t]?)).getD none=some ⟨ty,x t⟩ := by
  simp [cosinRunQuarterSharedMisc,cosinRunQuarterSharedPrims,hm,runBlockStreams,show t<T+1 by omega,hx t ht]

include h1 hb in
/-- The address child forwards misc independently of its address input. -/
theorem cosinRunQuarterSharedAddress_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedAddress p dist ins T true)[2]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 x t⟩ := by
  let srcs := #[cosinRunAt (cosinRunQuarterSharedAssert p dist ins T) T 0,cosinRunAt (cosinRunQuarterSharedMisc p dist ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunQuarterSharedMisc_value p dist hm ins T ty x hx s hs
  have h := cosinRunQuarterMisc_value p true srcs T ty x hi t ht
  unfold cosinRunQuarterSharedAddress
  simp only [ite_true,cosinRunQuarterSharedPrims]
  rw [run_lib_sample ins T _ _ 2 3 _ _ 2 t (by omega),h1]
  have hr := cosinRunQuarter_sem p true hb 64 T srcs
  simp only [ite_true,srcs] at hr
  rw [hr]
  simpa [srcs,cosinRunQuarterStreams,cosinRunAt,run_sample_default] using h

include h1 hb in
theorem cosinRunQuarterSharedMiscBram_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedMiscBram p dist ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p+p.bramLatency) 0 x t⟩ := by
  have hi (s : ℕ) (hs : s≤T) : (cosinRunAt (cosinRunQuarterSharedAddress p dist ins T true) T 2)[s]?.getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p) 0 x s⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunQuarterSharedAddress_misc_value p dist hb hm h1 ins T ty x hx s hs
  have h := cosinRunDelay_value ins T p.bramLatency true _ ty (delayed (cosinRunAddressLatency p) 0 x) hi t ht
  simpa [cosinRunQuarterSharedMiscBram,cosinRunQuarterSharedPrims,delayed_delayed,Nat.add_comm] using h

include h1 hb in
theorem cosinRunQuarterSharedInvertStage_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedInvertStage p dist ins T true)[1]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  let srcs := #[cosinRunAt (cosinRunQuarterSharedFlagBram p dist ins T true) T 0,
    cosinRunAt (cosinRunQuarterSharedRam p dist ins T) T 1,cosinRunAt (cosinRunQuarterSharedMiscBram p dist ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[2]?.bind (·[s]?)).getD none=
      some ⟨ty,delayed (cosinRunAddressLatency p+p.bramLatency) 0 x s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunQuarterSharedMiscBram_value p dist hb hm h1 ins T ty x hx s hs
  have h := cosinRunInvert_sem_misc p srcs T 64 ty (delayed (cosinRunAddressLatency p+p.bramLatency) 0 x) hi t ht
  unfold cosinRunQuarterSharedInvertStage
  simp only [ite_true,cosinRunQuarterSharedPrims,cosinRunPackedInvert]
  rw [run_lib_sample ins T _ _ 3 2 _ _ 1 t (by omega)]
  simpa [srcs,pure,Except.pure,delayed_delayed,cosinRunAddressLatency,cosinLatency,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

include h1 hb in
/-- The third physical output has total latency even when theta/data are absent. -/
theorem cosinRunQuarterSharedStreams_misc_value (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedStreams p dist ins T)[2]?.bind (·[t]?)).getD none=some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  simpa [cosinRunQuarterSharedStreams,cosinRunAt,run_sample_default,hm] using
    cosinRunQuarterSharedInvertStage_misc_value p dist hb hm h1 ins T ty x hx t ht

include h1 hb in
/-- Finite-prefix miscellaneous data of the actual generated shared RAM branch. -/
theorem cosinRunQuarterShared_sem_misc_value (h : CosinRunQuarterShared p)
    (hbr : p.bram=if dist then "distributed RAM" else "BRAM") (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (cosin p) ins T)[2]?.bind (·[t]?)).getD none=some ⟨ty,delayed (cosinLatency p) 0 x t⟩ := by
  rw [cosinRunQuarterShared_sem p dist h hb hbr]
  exact cosinRunQuarterSharedStreams_misc_value p dist hb hm h1 ins T ty x hx t ht

end Casper.Blocks
