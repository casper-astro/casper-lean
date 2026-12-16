/- Explicit packed-stream specification for the source's conjugation hierarchy. -/
import CasperLean.Blocks.ComplexConjLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

def complexConjGrouped (n w x : ℕ) : TV :=
  mungeOutput (List.replicate (2*n) w) (complexConjInputOrder n) .unsigned 0 x

def complexConjHalf (n w x q : ℕ) : ℕ :=
  Casper.field (List.replicate 2 (n*w)) (complexConjGrouped n w x).bits q

def complexConjRealOutput (n w L : ℕ) (x : ℕ → ℕ) (t : ℕ) : TV :=
  ⟨{w := n*w},delayed L 0 (fun s => complexConjHalf n w (x s) 0) t⟩

def complexConjImagOutput (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t : ℕ) : TV :=
  busNegateOutput (List.replicate n ⟨w,bp,o⟩) L
    (fun s => complexConjHalf n w (x s) 1) t

def complexConjJoined (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t : ℕ) : TV :=
  ⟨{w := 2*n*w},(complexConjRealOutput n w L x t).bits * 2^(n*w) +
    (complexConjImagOutput n w bp L o x t).bits⟩

/-- Group real/imaginary lanes, delay real lanes, negate imaginary lanes with
the requested overflow rule, and restore the original interleaving. -/
def complexConjOutput (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t : ℕ) : TV :=
  mungeOutput (List.replicate (2*n) w) (complexConjOutputOrder n) .unsigned 0
    (complexConjJoined n w bp L o x t).bits

@[simp] theorem complexConjGrouped_ty (n w x : ℕ) :
    (complexConjGrouped n w x).ty = {w := 2*n*w} := by
  simp [complexConjGrouped,mungeOutput]

@[simp] theorem complexConjImagOutput_ty (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t : ℕ) :
    (complexConjImagOutput n w bp L o x t).ty = {w := n*w} := by
  have hwidth : (complexConjImagOutput n w bp L o x t).ty.w = n*w := by
    simpa [complexConjImagOutput,busNegateWidths] using
      busNegateOutput_width (List.replicate n ⟨w,bp,o⟩) L
        (fun s => complexConjHalf n w (x s) 1) t
  change ({w := (complexConjImagOutput n w bp L o x t).ty.w} : Ty) = _
  rw [hwidth]

@[simp] theorem complexConjOutput_ty (n w : ℕ) (bp : ℤ) (L : ℕ) (o : Ovf)
    (x : ℕ → ℕ) (t : ℕ) :
    (complexConjOutput n w bp L o x t).ty = {w := 2*n*w} := by
  simp [complexConjOutput,mungeOutput]

end Casper.Blocks
