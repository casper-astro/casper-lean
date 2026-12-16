/- Typed translated-address and negate-control inputs of the shared cosin parent. -/
import CasperLean.Blocks.CosinRunQuarterSharedProofs
import CasperLean.Blocks.CosinRunQuarterAddressValues
import CasperLean.Blocks.CosinRunInvertControl

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (dist : Bool) (hb : 2≤p.tableBits) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ)

/-- The original assertion checks the complete unsigned address type. -/
theorem cosinRunQuarterSharedAssert_value (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedAssert p dist ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=p.tableBits},theta t⟩ := by
  simp [cosinRunQuarterSharedAssert,cosinRunQuarterSharedPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,cosinRunInput,show t<T+1 by omega,hx t ht]

include h0 h1 hb in
/-- Each actual child returns its translated, registered address; misc presence is irrelevant. -/
theorem cosinRunQuarterSharedAddress_value (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedAddress p dist ins T q)[1]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits-1},delayed (cosinRunAddressLatency p) 0 (fun s => cosinRunQuarterAddress p q (theta s)) t⟩ := by
  let srcs := #[cosinRunAt (cosinRunQuarterSharedAssert p dist ins T) T 0,
    cosinRunAt (if q then cosinRunQuarterSharedMisc p dist ins T else cosinRunQuarterSharedConstant p dist ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunQuarterSharedAssert_value p dist ins T theta hx s hs
  have h := cosinRunQuarterConvert_value p q srcs T hb theta hi t ht
  unfold cosinRunQuarterSharedAddress
  cases q <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunQuarterSharedPrims,h0,h1] <;>
    rw [run_lib_sample ins T _ _ 2 3 _ _ 1 t (by omega)]
  · have hr := cosinRunQuarter_sem p false hb 64 T srcs
    simp only [srcs,Bool.false_eq_true,ite_false] at hr
    rw [hr]
    simpa [srcs,cosinRunQuarterStreams,cosinRunAt,run_sample_default] using h
  · have hr := cosinRunQuarter_sem p true hb 64 T srcs
    simp only [srcs,ite_true] at hr
    rw [hr]
    simpa [srcs,cosinRunQuarterStreams,cosinRunAt,run_sample_default] using h

include h0 h1 hb in
/-- Unlike the full-cycle direct child, this sign flag depends on present theta samples. -/
theorem cosinRunQuarterSharedAddress_flag (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedAddress p dist ins T q)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (cosinRunAddressLatency p) 0
        (fun s => cosinRunQuarterFlagBit p q (theta s)) t⟩ := by
  let srcs := #[cosinRunAt (cosinRunQuarterSharedAssert p dist ins T) T 0,
    cosinRunAt (if q then cosinRunQuarterSharedMisc p dist ins T else cosinRunQuarterSharedConstant p dist ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunQuarterSharedAssert_value p dist ins T theta hx s hs
  have h := cosinRunQuarterFlag_value p q srcs T hb theta hi t ht
  unfold cosinRunQuarterSharedAddress
  cases q <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunQuarterSharedPrims,h0,h1] <;>
    rw [run_lib_sample ins T _ _ 2 3 _ _ 0 t (by omega)]
  · have hr := cosinRunQuarter_sem p false hb 64 T srcs
    simp only [srcs,Bool.false_eq_true,ite_false] at hr
    rw [hr]
    simpa [srcs,cosinRunQuarterStreams,cosinRunAt,run_sample_default] using h
  · have hr := cosinRunQuarter_sem p true hb 64 T srcs
    simp only [srcs,ite_true] at hr
    rw [hr]
    simpa [srcs,cosinRunQuarterStreams,cosinRunAt,run_sample_default] using h

include h0 h1 hb in
theorem cosinRunQuarterSharedFlagBram_value (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunQuarterSharedFlagBram p dist ins T q)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (cosinRunAddressLatency p+p.bramLatency) 0
        (fun s => cosinRunQuarterFlagBit p q (theta s)) t⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunQuarterSharedAddress p dist ins T q) T 0)[s]?.getD none=
        some ⟨{w:=1,bool:=true},delayed (cosinRunAddressLatency p) 0
          (fun s => cosinRunQuarterFlagBit p q (theta s)) s⟩ := by
    simpa [cosinRunAt,run_sample_default] using
      cosinRunQuarterSharedAddress_flag p dist hb h0 h1 ins T theta hx q s hs
  have h := cosinRunDelay_value ins T p.bramLatency true _ {w:=1,bool:=true}
    (delayed (cosinRunAddressLatency p) 0 (fun s => cosinRunQuarterFlagBit p q (theta s))) hi t ht
  cases q <;> simpa [cosinRunQuarterSharedFlagBram,cosinRunQuarterSharedPrims,delayed_delayed,Nat.add_comm] using h

end Casper.Blocks
