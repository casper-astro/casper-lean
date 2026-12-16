/- Explicit bit semantics for the captured saturation/mux circuit. HDL/Yosys
frontend correctness remains external. The represented operators are defined
here; no emitted pin value is assumed. -/
import CasperLean.Migration.M2025a.ReadCone

namespace Casper.Migration.M2025a

inductive InvertBit
  | wordBit (bit : Nat)
  | flag
  | constant (value : Bool)
  | neg19Bit (bit : Nat)
  | not (a : InvertBit)
  | and (a b : InvertBit)
  | or (a b : InvertBit)
  | mux (s a b : InvertBit)
  deriving Repr, DecidableEq

/-- 19-bit two's-complement negation of the exact sign-extended 18-bit input.
The extractor checks the repeated sign bit and the 19-bit Yosys negation widths. -/
def negate19 (word : Nat) : Nat :=
  (2^19 - (word + bitAt word 17 * 2^18)) % 2^19

def InvertBit.eval (word : Nat) (flag : Bool) : InvertBit → Nat
  | .wordBit bit => bitAt word bit
  | .flag => if flag then 1 else 0
  | .constant value => if value then 1 else 0
  | .neg19Bit bit => bitAt (negate19 word) bit
  | .not a => if a.eval word flag = 0 then 1 else 0
  | .and a b => if a.eval word flag = 0 then 0 else b.eval word flag
  | .or a b => if a.eval word flag = 0 then b.eval word flag else 1
  | .mux s a b => if s.eval word flag = 0 then a.eval word flag else b.eval word flag

def invertWord (bits : Array InvertBit) (word : Nat) (flag : Bool) : Nat :=
  ((List.range bits.size).map fun bit =>
    (bits.getD bit (.constant false)).eval word flag * 2^bit).sum

structure InvertCircuit where
  bits : Array InvertBit
  kind : Nat
  init : Nat
  clock : Nat
  ce : Bool
  deriving Repr

def InvertCircuit.check (c : InvertCircuit) : Bool :=
  c.bits.size = 18 && c.kind ≤ 1 && c.init = 0 && c.clock = 0 && c.ce

def InvertCircuit.run (c : InvertCircuit) (word : Nat → Nat) (flag : Nat → Bool)
    (rise : Nat → Nat → Bool) : Nat → Nat
  | 0 => c.init % 2^18
  | t+1 => if c.ce && rise c.clock t then invertWord c.bits (word t) (flag t)
      else c.run word flag rise t

theorem InvertCircuit.startup (c : InvertCircuit) (ok : c.check = true)
    (word : Nat → Nat) (flag : Nat → Bool) (rise : Nat → Nat → Bool) :
    c.run word flag rise 0 = 0 := by
  have h : c.bits.size=18 ∧ c.kind≤1 ∧ c.init=0 ∧ c.clock=0 ∧ c.ce=true := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok
  simp [run,h.2.2.1]

theorem InvertCircuit.next (c : InvertCircuit) (ok : c.check = true)
    (word : Nat → Nat) (flag : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    c.run word flag rise (t+1) = invertWord c.bits (word t) (flag t) := by
  have h : c.bits.size=18 ∧ c.kind≤1 ∧ c.init=0 ∧ c.clock=0 ∧ c.ce=true := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok
  simp [run,h.2.2.2.1,h.2.2.2.2,clock0]

end Casper.Migration.M2025a
