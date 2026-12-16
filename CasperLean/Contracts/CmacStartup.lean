import CasperLean.Contracts.CmacContract

namespace Casper.Contracts.Cmac
open Casper.Generated

/-- A checked finite control-table lemma only; arbitrary data are never enumerated. -/
theorem fill_reset_table : ∀ t : Fin 21,
    (controlRun coldSync t.val).reset = decide (t.val=1 ∨ t.val=9 ∨ t.val=13) := by
  decide +kernel

/-- Exact early selector schedule. Local selection occurs before a full frame. -/
theorem fill_selector (input : Nat → Input) (sync : ∀ k, (input k).sync=coldSync k)
    (t : Nat) (ht : t<21) :
    reset input t = decide (t=1 ∨ t=9 ∨ t=13) := by
  have heq : (fun k => (input k).sync)=coldSync := funext sync
  simpa only [reset,heq] using fill_reset_table ⟨t,ht⟩

/-- All intervening fill clocks forward both upstream fields at two clocks.
This does not falsely promise low valid when upstream valid is high. -/
theorem fill_forwarding (input : Nat → Input) (initial : ProductRegs)
    (sync : ∀ k, (input k).sync=coldSync k) (t : Nat)
    (ht : 2≤t ∧ t<23) (gap : t≠3 ∧ t≠11 ∧ t≠15) :
    output input initial t = ⟨(input (t-2)).accIn,(input (t-2)).validIn⟩ := by
  have hr : reset input (t-2)=false := by
    rw [fill_selector input sync (t-2) (by omega)]
    simp; omega
  simpa only [show t-2+2=t by omega] using forwarding input initial (t-2) hr

/-- Cold output at clock three is an arbitrary initial pipeline word, not a
completed eight-product frame. Its valid flag nevertheless asserts. -/
theorem fill_clock_three (input : Nat → Input) (initial : ProductRegs)
    (sync : ∀ k, (input k).sync=coldSync k) :
    output input initial 3 =
      ⟨pack (BitVec.ofInt 12 initial.p2.1) (BitVec.ofInt 12 initial.p2.2),true⟩ := by
  have h := arbitrary_history_contract input initial 1
  have heq : (fun k => (input k).sync)=coldSync := funext sync
  simpa [CmacWindow.sumSinceReset,reset,heq,controlRun,controlStep,coldControl,coldSync,sync,
    delayedProduct,productRun] using h

/-- Clock eleven contains the other two initial product words followed by the
first six real input products. This is not a qualified frame. -/
theorem fill_clock_eleven (input : Nat → Input) (initial : ProductRegs)
    (sync : ∀ k, (input k).sync=coldSync k) :
    output input initial 11 =
      ⟨pack (BitVec.ofInt 12 (initial.p1.1+initial.p0.1+
        CmacWindow.intervalSum (fun t => (product (input t)).1) 0 6))
        (BitVec.ofInt 12 (initial.p1.2+initial.p0.2+
        CmacWindow.intervalSum (fun t => (product (input t)).2) 0 6)),true⟩ := by
  have h := arbitrary_history_contract input initial 9
  have heq : (fun k => (input k).sync)=coldSync := funext sync
  simpa [CmacWindow.sumSinceReset,CmacWindow.intervalSum,reset,heq,controlRun,
    controlStep,coldControl,coldSync,sync,delayedProduct,productRun,productStep,add_assoc] using h

/-- Clock fifteen is exactly a four-product partial window from input6..9.
No pipeline initialization survives into this partial result. -/
theorem fill_clock_fifteen (input : Nat → Input) (initial : ProductRegs)
    (sync : ∀ k, (input k).sync=coldSync k) :
    output input initial 15 =
      ⟨pack (BitVec.ofInt 12 (CmacWindow.intervalSum (fun t => (product (input t)).1) 6 4))
        (BitVec.ofInt 12 (CmacWindow.intervalSum (fun t => (product (input t)).2) 6 4)),true⟩ := by
  have h := arbitrary_history_contract input initial 13
  have heq : (fun k => (input k).sync)=coldSync := funext sync
  simpa [CmacWindow.sumSinceReset,CmacWindow.intervalSum,reset,heq,controlRun,
    controlStep,coldControl,coldSync,sync,delayedProduct,productRun,productStep,add_assoc] using h

/-- A concrete legal power-on state produces a nonzero valid fill word despite
zero a/b inputs and upstream valid always false. It is not a full-frame result. -/
theorem fill_counterexample :
    output zeroEpoch ⟨(0,0),(0,0),(1,0)⟩ 3 = ⟨4096,true⟩ := by decide +kernel

/-- Public fill-period behavior, exposed explicitly for certificate consumers. -/
structure FillContract (input : Nat → Input) (initial : ProductRegs) : Prop where
  at_three : output input initial 3 =
    ⟨pack (BitVec.ofInt 12 initial.p2.1) (BitVec.ofInt 12 initial.p2.2),true⟩
  at_eleven : output input initial 11 =
    ⟨pack (BitVec.ofInt 12 (initial.p1.1+initial.p0.1+
      CmacWindow.intervalSum (fun t => (product (input t)).1) 0 6))
      (BitVec.ofInt 12 (initial.p1.2+initial.p0.2+
      CmacWindow.intervalSum (fun t => (product (input t)).2) 0 6)),true⟩
  at_fifteen : output input initial 15 =
    ⟨pack (BitVec.ofInt 12 (CmacWindow.intervalSum (fun t => (product (input t)).1) 6 4))
      (BitVec.ofInt 12 (CmacWindow.intervalSum (fun t => (product (input t)).2) 6 4)),true⟩
  forwarded : ∀ t, 2≤t ∧ t<23 → t≠3 ∧ t≠11 ∧ t≠15 →
    output input initial t=⟨(input (t-2)).accIn,(input (t-2)).validIn⟩

/-- Combined selected model certificate includes the actual early valid words,
not only the qualified eight-product reports and generic history recurrence. -/
theorem complete_contract_with_fill (input : Nat → Input) (initial : ProductRegs)
    (sync : ∀ k, (input k).sync=coldSync k) :
    EpochContract input initial ∧ FillContract input initial := by
  exact ⟨complete_contract input initial sync,
    ⟨fill_clock_three input initial sync,fill_clock_eleven input initial sync,
      fill_clock_fifteen input initial sync,fill_forwarding input initial sync⟩⟩

end Casper.Contracts.Cmac
