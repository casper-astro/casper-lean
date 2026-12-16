/- Typed direct-address and negate-control inputs of the actual packed cosin parent. -/
import CasperLean.Blocks.CosinRunPackedProofs
import CasperLean.Blocks.CosinRunDirectValues
import CasperLean.Blocks.CosinRunInvertValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable (p : CosinP) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ)

/-- The original assertion checks the complete unsigned address type. -/
theorem cosinRunPackedAssert_value (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedAssert p ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=p.tableBits},theta t⟩ := by
  simp [cosinRunPackedAssert,cosinRunPackedPrims,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,cosinRunInput,show t<T+1 by omega,hx t ht]

include h0 h1 in
/-- Each actual child returns the same masked, registered address; misc presence is irrelevant. -/
theorem cosinRunPackedAddress_value (theta : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
    (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedAddress p ins T q)[1]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.tableBits},delayed (cosinRunAddressLatency p) 0 (fun s => theta s % 2^p.tableBits) t⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedAssert p ins T) T 0,
    cosinRunAt (if q then cosinRunPackedMisc p ins T else cosinRunPackedConstant p ins T) T 0]
  have hi (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunPackedAssert_value p ins T theta hx s hs
  have hf : (if q then p.output1 else p.output0)="cos" ∨ (if q then p.output1 else p.output0)="-sin" := by
    cases q <;> simp [h0,h1]
  have h := cosinRunDirectConvert_value p srcs T theta hi t ht
  unfold cosinRunPackedAddress
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hf <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunPackedPrims] <;>
    rw [run_lib_sample ins T _ _ 2 3 _ _ 1 t (by omega),cosinRunDirect_sem p _ hf] <;>
    simpa [srcs,cosinRunDirectStreams,cosinRunAt,run_sample_default] using h

include h0 h1 in
/-- The direct-address negate flag is false even without any theta or misc samples. -/
theorem cosinRunPackedAddress_flag (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedAddress p ins T q)[0]?.bind (·[t]?)).getD none=some ⟨{w:=1,bool:=true},0⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedAssert p ins T) T 0,
    cosinRunAt (if q then cosinRunPackedMisc p ins T else cosinRunPackedConstant p ins T) T 0]
  have hf : (if q then p.output1 else p.output0)="cos" ∨ (if q then p.output1 else p.output0)="-sin" := by
    cases q <;> simp [h0,h1]
  have h := cosinRunDirectConst_value p srcs T t ht
  unfold cosinRunPackedAddress
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hf <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunPackedPrims] <;>
    rw [run_lib_sample ins T _ _ 2 3 _ _ 0 t (by omega),cosinRunDirect_sem p _ hf] <;>
    simpa [srcs,cosinRunDirectStreams,cosinRunAt,run_sample_default] using h

include h0 h1 in
theorem cosinRunPackedFlagBram_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedFlagBram p ins T q)[0]?.bind (·[t]?)).getD none=some ⟨{w:=1,bool:=true},0⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunPackedAddress p ins T q) T 0)[s]?.getD none=some ⟨{w:=1,bool:=true},0⟩ := by
    simpa [cosinRunAt,run_sample_default] using cosinRunPackedAddress_flag p h0 h1 ins T q s hs
  have h := cosinRunDelay_value ins T p.bramLatency true _ {w:=1,bool:=true} (fun _=>0) hi t ht
  cases q <;> simpa [cosinRunPackedFlagBram,cosinRunPackedPrims,delayed] using h

end Casper.Blocks
