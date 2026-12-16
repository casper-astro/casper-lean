/- Exact optional execution trace of the `current_map` dual-port RAM helper. -/
import CasperLean.Blocks.Reorder
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The actual physical input sample; metadata and raw bits are unrestricted. -/
def reorderDpramInput (ins : Array (Array (Option TV))) (j t : ℕ) : Option TV :=
  (ins.getD j #[]).getD t none

/-- The front register's startup value uses the input's cycle-zero type.
Only A's address and write-enable have this register. -/
def reorderDpramDelay (fan : ℕ) (ins : Array (Array (Option TV))) (j t : ℕ) : Option TV :=
  if t < fan then (reorderDpramInput ins j 0).map fun v => {v with bits := 0}
  else reorderDpramInput ins j (t-fan)

/-- Pre-update port-A observation, including its actual three-input gate. -/
def reorderDpramReadAFrom (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) (mem : Array ℕ) : Option TV :=
  match reorderDpramDelay fan ins 0 t, reorderDpramInput ins 1 t,
      reorderDpramDelay fan ins 2 t with
  | some a, some _, some _ => some ⟨ty,mem.getD (a.bits % init.length) 0⟩
  | _,_,_ => none

/-- Port B reads independently of missing A inputs. -/
def reorderDpramReadBFrom (init : List ℕ) (ty : Ty)
    (ins : Array (Array (Option TV))) (t : ℕ) (mem : Array ℕ) : Option TV :=
  (reorderDpramInput ins 3 t).map fun b => ⟨ty,mem.getD (b.bits % init.length) 0⟩

/-- A write changes only its modulo-depth address, with the source's word mask. -/
def reorderDpramStep (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) (mem : Array ℕ) : Array ℕ :=
  match reorderDpramDelay fan ins 0 t, reorderDpramInput ins 1 t,
      reorderDpramDelay fan ins 2 t with
  | some a, some d, some w =>
      if w.bits != 0 then mem.set! (a.bits % init.length) (d.bits % 2^ty.w) else mem
  | _,_,_ => mem

/-- The actual memory immediately before cycle `t`; no horizon is involved. -/
def reorderDpramMemory (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) : ℕ → Array ℕ
  | 0 => init.toArray
  | t+1 => reorderDpramStep init ty fan ins t (reorderDpramMemory init ty fan ins t)

def reorderDpramReadA (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  reorderDpramReadAFrom init ty fan ins t (reorderDpramMemory init ty fan ins t)

def reorderDpramReadB (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  reorderDpramReadBFrom init ty ins t (reorderDpramMemory init ty fan ins t)

/-- Registered physical output: port zero is A and port one is B. -/
def reorderDpramOutput (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (q t : ℕ) : Option TV :=
  if t < bram then some ⟨ty,0⟩
  else if q = 0 then reorderDpramReadA init ty fan ins (t-bram)
  else reorderDpramReadB init ty fan ins (t-bram)

/-- Input-array access in the usual optional-index form. -/
theorem reorderDpramInput_eq (ins : Array (Array (Option TV))) (j t : ℕ) :
    reorderDpramInput ins j t = (ins[j]?.bind (·[t]?)).getD none := by
  cases h : ins[j]? <;> simp [reorderDpramInput,Array.getD_eq_getD_getElem?,h]

end Casper.Blocks
