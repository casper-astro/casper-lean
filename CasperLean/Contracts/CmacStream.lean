import CasperLean.Contracts.CmacControl

namespace Casper.Contracts.Cmac
open Casper.Generated Casper.Program

structure Input where
  a : BitVec 8
  b : BitVec 8
  accIn : BitVec 24
  validIn : Bool
  sync : Bool
  deriving Repr

/-- Signed BP3 components, real in the high nibble and imaginary in the low. -/
def decode4 (x : BitVec 8) : IQ :=
  ((BitVec.ofNat 4 (x.toNat/16)).toInt,(BitVec.ofNat 4 x.toNat).toInt)

def product (i : Input) : IQ :=
  let a := decode4 i.a
  let b := decode4 i.b
  (a.1*b.1+a.2*b.2,a.2*b.1-a.1*b.2)

structure ProductRegs where
  p0 : IQ
  p1 : IQ
  p2 : IQ
  deriving Repr

def productStep (s : ProductRegs) (p : IQ) : ProductRegs := ⟨p,s.p0,s.p1⟩

def productRun (input : Nat → Input) (initial : ProductRegs) : Nat → ProductRegs
  | 0 => initial
  | t+1 => productStep (productRun input initial t) (product (input t))

def delayedProduct (input : Nat → Input) (initial : ProductRegs) (t : Nat) : IQ := (productRun input initial t).p2

theorem product_three_clocks (input : Nat → Input) (initial : ProductRegs) (t : Nat) :
    delayedProduct input initial (t+3) = product (input t) := by rfl

def reset (input : Nat → Input) (t : Nat) : Bool :=
  (controlRun (fun s => (input s).sync) t).reset

def realSum (input : Nat → Input) (initial : ProductRegs) : Nat → BitVec 12 :=
  CmacWindow.run (reset input) (fun t => (delayedProduct input initial t).1)

def imagSum (input : Nat → Input) (initial : ProductRegs) : Nat → BitVec 12 :=
  CmacWindow.run (reset input) (fun t => (delayedProduct input initial t).2)

/-- Real signed12 field is high and imaginary signed12 field is low. -/
def pack (re im : BitVec 12) : BitVec 24 := BitVec.ofNat 24 (4096*re.toNat+im.toNat)

def selected (input : Nat → Input) (initial : ProductRegs) (t : Nat) : CmacWindow.Out :=
  CmacWindow.select (reset input t) (pack (realSum input initial t) (imagSum input initial t))
    (input t).accIn (input t).validIn

def output (input : Nat → Input) (initial : ProductRegs) (t : Nat) : CmacWindow.Out :=
  CmacWindow.muxRun (selected input initial) t

/-- Complete arbitrary-sync word/valid trace after the two output registers.
The local value is an independent unbounded reset-delimited sum reduced to12bits;
otherwise both fields of the upstream output are forwarded from the same clock. -/
theorem arbitrary_history_contract (input : Nat → Input) (initial : ProductRegs) (t : Nat) :
    output input initial (t+2) =
      if reset input t then
        ⟨pack
          (BitVec.ofInt 12 (CmacWindow.sumSinceReset (reset input)
            (fun k => (delayedProduct input initial k).1) t))
          (BitVec.ofInt 12 (CmacWindow.sumSinceReset (reset input)
            (fun k => (delayedProduct input initial k).2) t)),true⟩
      else ⟨(input t).accIn,(input t).validIn⟩ := by
  change CmacWindow.muxRun (selected input initial) (t+2) = _
  simp only [CmacWindow.muxRun,CmacWindow.muxState,CmacWindow.muxStep]
  simp only [selected,CmacWindow.select,realSum,imagSum,CmacWindow.arbitrary_history]

/-- Startup is included explicitly, not hidden behind a data-valid hypothesis. -/
theorem startup_contract (input : Nat → Input) (initial : ProductRegs) :
    output input initial 0 = CmacWindow.coldOut ∧ output input initial 1 = CmacWindow.coldOut := by
  exact CmacWindow.mux_startup (selected input initial)

/-- For any sync history, nonlocal slots preserve both arbitrary upstream data
and arbitrary upstream valid with exactly the same two-clock latency. -/
theorem forwarding (input : Nat → Input) (initial : ProductRegs) (t : Nat) (h : reset input t=false) :
    output input initial (t+2) = ⟨(input t).accIn,(input t).validIn⟩ := by
  rw [arbitrary_history_contract input initial t,h]
  rfl

/-- Product window indices are input clocks, independent of data/valid forwarding. -/
theorem product_window (input : Nat → Input) (initial : ProductRegs) (f n : Nat) (imag : Bool) :
    CmacWindow.intervalSum (fun t => if imag then (delayedProduct input initial t).2
      else (delayedProduct input initial t).1) (13+8*f) n =
    CmacWindow.intervalSum (fun t => if imag then (product (input t)).2
      else (product (input t)).1) (10+8*f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [CmacWindow.intervalSum,ih]
    rw [show 13+8*f+n=(10+8*f+n)+3 by omega,product_three_clocks]

/-- Exact eight-product local word and valid progress, derived from source
control registers and arithmetic windows. No output-valid or pin premise. -/
theorem local_result (input : Nat → Input) (initial : ProductRegs) (f : Nat)
    (sync : ∀ t, (input t).sync = coldSync t) :
    output input initial (23+8*f) =
      ⟨pack
        (BitVec.ofInt 12 (CmacWindow.intervalSum (fun t => (product (input t)).1) (10+8*f) 8))
        (BitVec.ofInt 12 (CmacWindow.intervalSum (fun t => (product (input t)).2) (10+8*f) 8)),true⟩ := by
  have heq : (fun t => (input t).sync) = coldSync := funext sync
  have hr : ∀ t, reset input t = (controlRun coldSync t).reset := by
    intro t
    simp only [reset,heq]
  have quiet : ∀ j, 0<j → j<8 → reset input (13+8*f+j)=false := by
    intro j h0 h8
    rw [hr]
    exact cold_reset_quiet f j ⟨h0,h8⟩
  have first : reset input (13+8*f)=true := by rw [hr]; exact cold_reset_true f
  have re := CmacWindow.interval_contract (reset input)
    (fun t => (delayedProduct input initial t).1) (13+8*f) 7 first quiet
  have im := CmacWindow.interval_contract (reset input)
    (fun t => (delayedProduct input initial t).2) (13+8*f) 7 first quiet
  have re' : realSum input initial (21+8*f) =
      BitVec.ofInt 12 (CmacWindow.intervalSum (fun t => (product (input t)).1) (10+8*f) 8) := by
    change CmacWindow.run _ _ _ = _
    convert re using 1
    · congr 1; omega
    · congr 1
      exact (product_window input initial f 8 false).symm
  have im' : imagSum input initial (21+8*f) =
      BitVec.ofInt 12 (CmacWindow.intervalSum (fun t => (product (input t)).2) (10+8*f) 8) := by
    change CmacWindow.run _ _ _ = _
    convert im using 1
    · congr 1; omega
    · congr 1
      exact (product_window input initial f 8 true).symm
  change CmacWindow.muxRun (selected input initial) (23+8*f) = _
  rw [show 23+8*f=(21+8*f)+2 by omega]
  simp only [CmacWindow.muxRun,CmacWindow.muxState,CmacWindow.muxStep]
  simp only [selected,CmacWindow.select,hr (21+8*f),completed_reset,ite_true]
  rw [re',im']

/-- Every nonlocal post-fill slot preserves the upstream word and its own valid,
not an invented continuously-high valid schedule. -/
theorem cold_forwarding (input : Nat → Input) (initial : ProductRegs) (t : Nat)
    (sync : ∀ k, (input k).sync = coldSync k)
    (ht : 23 ≤ t) (gap : (t-23)%8 ≠ 0) :
    output input initial t = ⟨(input (t-2)).accIn,(input (t-2)).validIn⟩ := by
  have hs : reset input (t-2) = false := by
    have heq : (fun k => (input k).sync) = coldSync := funext sync
    rw [reset,heq,show t-2=13+(t-15) by omega,cold_reset_phase]
    have h : (t-15)%8 ≠ 0 := by omega
    simp [h]
  have h := forwarding input initial (t-2) hs
  simpa [show t-2+2=t by omega] using h

/-- Concrete productive environment: nonvacuity does not rely on local valid
being asserted as an input. All upstream valid inputs here are false. -/
def zeroEpoch (t : Nat) : Input := ⟨0,0,0,false,coldSync t⟩

theorem productive_witness (initial : ProductRegs) (f : Nat) : (output zeroEpoch initial (23+8*f)).valid = true := by
  have h := local_result zeroEpoch initial f (fun _ => rfl)
  exact congrArg CmacWindow.Out.valid h

/-- The conjugation sign is distinguished on a concrete supported raw input. -/
theorem conjugation_control : product ⟨16,1,0,false,false⟩ = (0,-1) := by
  decide +kernel

end Casper.Contracts.Cmac
