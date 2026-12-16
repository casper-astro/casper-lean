import CasperLean.Core.DpramReadProofs

namespace Casper.Generated
open Casper.HW Casper.HW.Netlist

/-- Word-level IR for read-only memory fanout. The extractor requires identical
cell types and connectivity for every bit before grouping them into a word. -/
inductive ReadPath
  | read (portB : Bool)
  | srl0 (d : ReadPath)
  | fde (d : ReadPath)
  deriving Repr

/-- Rising-edge samples, CE high. SRLC32E tap zero and FDE have zero INIT.
Cycle 0 observes power-up contents before the first active transition. -/
def ReadPath.run (words : Array Nat) (a b : ℕ → ℕ) : ReadPath → ℕ → ℕ
  | .read second,t => words.getD ((if second then b else a) t) 0
  | .srl0 d,t | .fde d,t => match t with
    | 0 => 0
    | k+1 => d.run words a b k

theorem registeredRead (depth : ℕ) (ty : Ty) (words : Array ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (a b : ℕ → ℕ)
    (h : DpramReadOnlyPrefix depth false ins T a b) (portB : Bool)
    (t : ℕ) (ht : t ≤ T) :
    ((dpramSem depth 2 ty words false ins T)[if portB then 1 else 0]?.bind
      (·[t]?)).getD none =
      some ⟨ty, (ReadPath.fde (.srl0 (.read portB))).run words a b t⟩ := by
  rw [dpramSem_readOnly_value depth 2 ty words false ins T a b h _ t
    (by cases portB <;> decide) ht]
  cases portB <;> cases t with
    | zero => rfl
    | succ t => cases t <;> rfl

end Casper.Generated
