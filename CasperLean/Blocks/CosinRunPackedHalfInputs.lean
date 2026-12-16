/- Typed actual translated address and sign control in packed half-cycle cosin. -/
import CasperLean.Blocks.CosinRunPackedHalfProofs
import CasperLean.Blocks.CosinRunPackedHalfAddress
import CasperLean.Blocks.CosinRunInvertControl

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (hb : 2≤p.tableBits) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ)

/-- The original assertion checks the complete unsigned address type. -/
theorem cosinRunPackedHalfAssert_value (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfAssert p ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=p.tableBits},theta t⟩ := by
  simp [cosinRunPackedHalfAssert,cosinRunPackedHalfPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,cosinRunInput,show t<T+1 by omega,hx t ht]

include h0 h1 hb in
/-- Each actual child returns the same masked, registered address; misc presence is irrelevant. -/
theorem cosinRunPackedHalfAddress_value (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfAddress p ins T q)[1]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits},delayed (cosinRunAddressLatency p) 0 (fun s => cosinRunHalfAddress p false (theta s)) t⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedHalfAssert p ins T) T 0,
    cosinRunAt (if q then cosinRunPackedHalfMisc p ins T else cosinRunPackedHalfConstant p ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunPackedHalfAssert_value p ins T theta hx s hs
  have hf : (if q then p.output1 else p.output0)="cos" ∨ (if q then p.output1 else p.output0)="-sin" := by
    cases q <;> simp [h0,h1]
  have h := cosinRunHalfConvert_value p false srcs T theta hi hb t ht
  unfold cosinRunPackedHalfAddress
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hf <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunPackedHalfPrims] <;>
    rw [run_lib_sample ins T _ _ 2 3 _ _ 1 t (by omega),cosinRunPackedHalfAddress_sem p _ hf hb] <;>
    simpa [srcs,cosinRunHalfStreams,cosinRunAt,run_sample_default] using h

include h0 h1 hb in
/-- The source's sign flag is retained even for raw words outside the asserted width. -/
theorem cosinRunPackedHalfAddress_flag (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfAddress p ins T q)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (cosinRunAddressLatency p) 0
        (fun s => cosinRunHalfFlagBit p false (theta s)) t⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedHalfAssert p ins T) T 0,
    cosinRunAt (if q then cosinRunPackedHalfMisc p ins T else cosinRunPackedHalfConstant p ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunPackedHalfAssert_value p ins T theta hx s hs
  have hf : (if q then p.output1 else p.output0)="cos" ∨ (if q then p.output1 else p.output0)="-sin" := by
    cases q <;> simp [h0,h1]
  have h := cosinRunHalfFlag_value p false srcs T theta hi hb t ht
  unfold cosinRunPackedHalfAddress
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hf <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunPackedHalfPrims] <;>
    rw [run_lib_sample ins T _ _ 2 3 _ _ 0 t (by omega),cosinRunPackedHalfAddress_sem p _ hf hb] <;>
    simpa [srcs,cosinRunHalfStreams,cosinRunAt,run_sample_default] using h

include h0 h1 hb in
theorem cosinRunPackedHalfFlagBram_value (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfFlagBram p ins T q)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (cosinRunAddressLatency p+p.bramLatency) 0
        (fun s => cosinRunHalfFlagBit p false (theta s)) t⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunPackedHalfAddress p ins T q) T 0)[s]?.getD none=
        some ⟨{w:=1,bool:=true},delayed (cosinRunAddressLatency p) 0
          (fun s => cosinRunHalfFlagBit p false (theta s)) s⟩ := by
    simpa [cosinRunAt,run_sample_default] using
      cosinRunPackedHalfAddress_flag p hb h0 h1 ins T theta hx q s hs
  have h := cosinRunDelay_value ins T p.bramLatency true _ {w:=1,bool:=true}
    (delayed (cosinRunAddressLatency p) 0 (fun s => cosinRunHalfFlagBit p false (theta s))) hi t ht
  cases q <;> simpa [cosinRunPackedHalfFlagBram,cosinRunPackedHalfPrims,delayed_delayed,Nat.add_comm] using h

end Casper.Blocks
