import CasperLean.Program.Correlation

namespace Casper.Contracts.CmacWindow

/-- One selected signed12 accumulator component. These are actual finite words,
not an unbounded accumulator assumed to fit. -/
def wordStep (reset : Bool) (q : BitVec 12) (p : Int) : BitVec 12 :=
  if reset then BitVec.ofInt 12 p else q + BitVec.ofInt 12 p

def run (reset : Nat → Bool) (product : Nat → Int) : Nat → BitVec 12
  | 0 => 0
  | t+1 => wordStep (reset t) (run reset product t) (product t)

/-- Independent mathematical sum of the consecutive products in one interval. -/
def intervalSum (product : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | n+1 => intervalSum product start n + product (start+n)

/-- Zero-based sum at startup, or a new sum including the product at the latest
reset. This specification has no implementation-state or pin premise. -/
def sumSinceReset (reset : Nat → Bool) (product : Nat → Int) : Nat → Int
  | 0 => 0
  | t+1 => if reset t then product t else sumSinceReset reset product t + product t

theorem encode_add (a b : Int) :
    BitVec.ofInt 12 a + BitVec.ofInt 12 b = BitVec.ofInt 12 (a+b) := by
  simp [BitVec.ofInt_add]

/-- Exact arbitrary-history modular arithmetic, including simultaneous reset/data. -/
theorem arbitrary_history (reset : Nat → Bool) (product : Nat → Int) (t : Nat) :
    run reset product t = BitVec.ofInt 12 (sumSinceReset reset product t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases h : reset t <;> simp [run,wordStep,sumSinceReset,h,ih,encode_add]

/-- A reset starts with the same clock's product, rather than clearing it away. -/
theorem reset_includes_current (reset : Nat → Bool) (product : Nat → Int) (start : Nat)
    (h : reset start = true) :
    run reset product (start+1) = BitVec.ofInt 12 (product start) := by
  simp [run,wordStep,h]

/-- Sum identity over each nonempty reset-delimited interval. No history before
start contributes and no product in the interval may be omitted. -/
theorem interval_contract (reset : Nat → Bool) (product : Nat → Int) (start n : Nat)
    (first : reset start = true)
    (quiet : ∀ j, 0 < j → j < n+1 → reset (start+j) = false) :
    run reset product (start+n+1) = BitVec.ofInt 12 (intervalSum product start (n+1)) := by
  induction n with
  | zero => simpa [intervalSum] using reset_includes_current reset product start first
  | succ n ih =>
    have hs : start+(n+1)+1 = (start+n+1)+1 := by omega
    have hn : reset (start+n+1) = false := by
      simpa [Nat.add_assoc] using quiet (n+1) (by omega) (by omega)
    rw [hs,run,wordStep,hn]
    simp only [Bool.false_eq_true,ite_false]
    rw [ih (fun j hj hj' => quiet j hj (by omega)),encode_add]
    simp [intervalSum,Nat.add_assoc]

/-- On all histories, outputs of the component's two-clock bypass/local mux.
Every clock returns a word and a valid level; local selection forces valid high. -/
structure Out where
  data : BitVec 24
  valid : Bool
  deriving DecidableEq, Repr

def coldOut : Out := ⟨0,false⟩

def select (chooseLocal : Bool) (sum forward : BitVec 24) (valid : Bool) : Out :=
  if chooseLocal then ⟨sum,true⟩ else ⟨forward,valid⟩

/-- Actual two-register selector state; output is the second register. -/
structure MuxState where
  stage0 : Out
  stage1 : Out
  deriving Repr

def muxStep (s : MuxState) (selected : Out) : MuxState := ⟨selected,s.stage0⟩

def muxState (selected : Nat → Out) : Nat → MuxState
  | 0 => ⟨coldOut,coldOut⟩
  | t+1 => muxStep (muxState selected t) (selected t)

def muxRun (selected : Nat → Out) (t : Nat) : Out := (muxState selected t).stage1

/-- Root contract for the registered public selector, including startup and
arbitrary forwarded valid values, rather than only valid local result slots. -/
theorem mux_contract (chooseLocal : Nat → Bool) (sum forward : Nat → BitVec 24)
    (valid : Nat → Bool) (t : Nat) :
    muxRun (fun s => select (chooseLocal s) (sum s) (forward s) (valid s)) (t+2) =
      if chooseLocal t then ⟨sum t,true⟩ else ⟨forward t,valid t⟩ := by
  simp [muxRun,muxState,muxStep,select]

theorem mux_startup (selected : Nat → Out) :
    muxRun selected 0 = coldOut ∧ muxRun selected 1 = coldOut := by exact ⟨rfl,rfl⟩

end Casper.Contracts.CmacWindow
