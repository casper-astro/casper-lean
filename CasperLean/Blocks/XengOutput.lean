import CasperLean.Blocks.XengConfig

/-! The four-antenna output is specified by finite event histories and latest
memory writes, including its two initialized public pipeline stages. The general
branch uses the accepted independent contract over an arbitrary supplied trace.
Neither specification invokes a descrambler evaluator or its state recursion. -/
namespace Casper.Xeng.Descrambler

open Casper.Blocks CasperLean.Blocks

/-- A raw sync is pending exactly when no subsequent start, including a start
on that sync clock, has consumed it. Both quantifiers range over a finite prefix. -/
def fourSyncHistory (c : XengDescramble4Ant.Config)
    (input : Nat → XengDescramble4Ant.Input c) (t : Nat) : Bool :=
  decide (∃ k : Fin t, (input k.val).sync = true ∧
    ∀ j : Fin t, k.val ≤ j.val → XengDescramble4Ant.startTrace c input j.val = false)

theorem four_sync_history_iff (c : XengDescramble4Ant.Config)
    (input : Nat → XengDescramble4Ant.Input c) (t : Nat) :
    fourSyncHistory c input t = true ↔
      ∃ k, k < t ∧ (input k).sync = true ∧
        ∀ j, k ≤ j → j < t → XengDescramble4Ant.startTrace c input j = false := by
  simp only [fourSyncHistory, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hs, hquiet⟩
    exact ⟨k.val, k.isLt, hs, fun j hkj hj => hquiet ⟨j, hj⟩ hkj⟩
  · rintro ⟨k, hk, hs, hquiet⟩
    exact ⟨⟨k, hk⟩, hs, fun j hkj => hquiet j.val hkj j.isLt⟩

/-- Full public result from accepted controller histories, latest memory-write
events and exact typed lane selection. Every data clock is represented, including
clocks on which validOut is false. A collision or out-of-range address yields none
as in the accepted resolved RAM convention; startup yields a present zero sample. -/
def fourSpecWith (c : XengDescramble4Ant.Config)
    (image : XengDescramble4Ant.InitialMemory c)
    (input : Nat → XengDescramble4Ant.Input c) : Nat → XengDescramble4Ant.Output c
  | 0 => ⟨some (XengDescramble4Ant.zeroSample c), false, false⟩
  | 1 => ⟨some (XengDescramble4Ant.zeroSample c), false, false⟩
  | t + 2 =>
      ⟨if XengDescramble4Ant.readable c input t then
        some (XengDescramble4Ant.sampleCell c
          (XengDescramble4Ant.memorySpec c image input
            ((XengDescramble4Ant.readTrace c input t).address / c.demux.factor) t)
          (XengDescramble4Ant.readTrace c input t).address)
        else none,
        XengDescramble4Ant.readFire (XengDescramble4Ant.familyReadConfig c)
          (XengDescramble4Ant.readTrace c input t) && XengDescramble4Ant.readArmed c input t,
        XengDescramble4Ant.startTrace c input t && fourSyncHistory c input t⟩

def fourSpec (c : XengDescramble4Ant.Config)
    (input : Nat → XengDescramble4Ant.Input c) (t : Nat) : XengDescramble4Ant.Output c :=
  fourSpecWith c (XengDescramble4Ant.sourceInitialMemory c) input t

theorem four_output_ext {c : XengDescramble4Ant.Config}
    {a b : XengDescramble4Ant.Output c}
    (ha : a.accOut = b.accOut) (hv : a.validOut = b.validOut)
    (hs : a.syncOut = b.syncOut) : a = b := by
  cases a
  cases b
  cases ha
  cases hv
  cases hs
  rfl

theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Refinement covers arbitrary memories, arbitrary inputs and every clock,
without assuming a child result, event schedule, identity, or numerical value. -/
theorem four_executeWith_eq_spec (c : XengDescramble4Ant.Config)
    (image : XengDescramble4Ant.InitialMemory c)
    (input : Nat → XengDescramble4Ant.Input c) (t : Nat) :
    XengDescramble4Ant.executeWith c image input t = fourSpecWith c image input t := by
  cases t with
  | zero => exact (XengDescramble4Ant.initial_public_outputs c image input).1
  | succ t =>
    cases t with
    | zero => exact (XengDescramble4Ant.initial_public_outputs c image input).2
    | succ t =>
      apply four_output_ext
      · exact (XengDescramble4Ant.public_latency_exact c image input t).1.trans
          (XengDescramble4Ant.ram_readability c image input t)
      · exact (XengDescramble4Ant.public_latency_exact c image input t).2.1
      · apply bool_eq_of_true_iff
        change (XengDescramble4Ant.executeWith c image input (t + 2)).syncOut = true ↔
          (XengDescramble4Ant.startTrace c input t && fourSyncHistory c input t) = true
        rw [Bool.and_eq_true, four_sync_history_iff]
        exact (XengDescramble4Ant.complete_output_contract c image input t).2.2.2.2

theorem four_execute_eq_spec (c : XengDescramble4Ant.Config)
    (input : Nat → XengDescramble4Ant.Input c) (t : Nat) :
    XengDescramble4Ant.execute c input t = fourSpec c input t := by
  exact four_executeWith_eq_spec c (XengDescramble4Ant.sourceInitialMemory c) input t

theorem four_spec_startup (c : XengDescramble4Ant.Config)
    (image : XengDescramble4Ant.InitialMemory c)
    (input : Nat → XengDescramble4Ant.Input c) :
    fourSpecWith c image input 0 = ⟨some (XengDescramble4Ant.zeroSample c), false, false⟩ ∧
    fourSpecWith c image input 1 = ⟨some (XengDescramble4Ant.zeroSample c), false, false⟩ := by
  exact ⟨rfl, rfl⟩

/-- Every observed lane retains the accepted signed-numerator, source-write and
subword identities. Equal payloads cannot erase these explicit event identities. -/
theorem four_spec_numerical (c : XengDescramble4Ant.Config)
    (image : XengDescramble4Ant.InitialMemory c)
    (input : Nat → XengDescramble4Ant.Input c) (t : Nat)
    (s : XengDescramble4Ant.Sample c)
    (h : (fourSpecWith c image input (t + 2)).accOut = some s) :
    s.writer = XengDescramble4Ant.expectedWriter c input
        (XengDescramble4Ant.readTrace c input t).address t ∧
    s.subword = (XengDescramble4Ant.readTrace c input t).address % c.demux.factor ∧
    ∀ lane, (s.lanes lane).toInt =
      XengDescramble4Ant.expectedNumerator c image input
        (XengDescramble4Ant.readTrace c input t).address t lane := by
  apply (XengDescramble4Ant.complete_output_contract c image input t).2.1 s
  rw [four_executeWith_eq_spec]
  exact h

/-- The general branch's independent scalar-controller, memory-search, signed
word, origin, restart and conditional-delivery laws accept an arbitrary trace.
Execution is supplied only by the separate refinement theorem below. -/
def GeneralLaws (c : XengDescramble.Config)
    (input : Nat → XengDescramble.Input (XengDescramble.Circuit.Payload c))
    (states : Nat → XengDescramble.Circuit.State c) : Prop :=
  XengDescramble.FullContract c input states

theorem general_full_contract (c : XengDescramble.Config) (hc : XengDescramble.Resolved c)
    (input : Nat → XengDescramble.Input (XengDescramble.Circuit.Payload c)) :
    GeneralLaws c input (XengDescramble.Circuit.run c input) := by
  exact XengDescramble.full_contract c hc input

end Casper.Xeng.Descrambler
