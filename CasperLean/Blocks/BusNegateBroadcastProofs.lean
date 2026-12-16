/- Scalar parameter expansion used by the actual complex_conj child. -/
import CasperLean.Blocks.BusNegateProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

theorem compCount_vector_scalar (n : ℕ) (hn : 0 < n) (what : String) :
    compCount [n,1] what = .ok n := by
  by_cases h : n = 1
  · subst n
    simp [compCount,List.eraseDups_cons]
    rfl
  · have hgt : ¬ n ≤ 1 := by omega
    have hne : 1 ≠ n := Ne.symm h
    simp [compCount,List.eraseDups_cons,hne,hgt]
    rfl

/-- Broadcasting scalar binary point and overflow parameters gives exactly
the same generated drawing as explicit full vectors, including error behavior. -/
theorem busNegate_broadcast_params (ws : List ℤ) (hn : 0 < ws.length)
    (bp ovf : ℤ) (L : ℕ) (c m : Bool) :
    busNegate
      {nBitsIn := ws, binPtIn := [bp], cmplx := c,
       overflow := [ovf], misc := m, latency := L} =
    busNegate
      {nBitsIn := ws, binPtIn := List.replicate ws.length bp, cmplx := c,
       overflow := List.replicate ws.length ovf, misc := m, latency := L} := by
  have hcomp : compCount [ws.length,ws.length] "input" = .ok ws.length := by
    simpa using compCount_repeat ws.length 2 (by omega) "input"
  have hbp : repTo (List.replicate ws.length bp) ws.length =
      .ok (List.replicate ws.length bp) := repTo_of_length _ _ hn (by simp)
  have hovf : repTo (List.replicate ws.length ovf) ws.length =
      .ok (List.replicate ws.length ovf) := repTo_of_length _ _ hn (by simp)
  simp [busNegate,compCount_vector_scalar _ hn,hcomp,repTo_self _ hn,
    repTo_singleton,hbp,hovf,Bind.bind,Except.bind]

/-- Uniform lanes of the real signed negate, with the source's scalar
binary-point and overflow mask fields. -/
theorem busNegate_uniform_eq (n w : ℕ) (hn : 0 < n) (bp : ℤ) (o : Ovf)
    (L : ℕ) (m : Bool) :
    busNegate
      {nBitsIn := List.replicate n (w : ℤ), binPtIn := [bp], cmplx := false,
       overflow := [BusNegateLane.overflowCode ⟨w,bp,o⟩], misc := m, latency := L} =
      busNegate (busNegateParams (List.replicate n ⟨w,bp,o⟩) L m) := by
  rw [busNegate_broadcast_params _ (by simpa using hn)]
  congr 1
  simp [busNegateParams]

/-- Exact cleaned graph reached by the scalar mask parameters in a uniform
signed bus, including all positive lane counts and legal binary points. -/
theorem busNegate_uniform_generate (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (bp : ℤ) (hbp : bp ≤ w) (o : Ovf) (L : ℕ) (m : Bool) :
    busNegate
      {nBitsIn := List.replicate n (w : ℤ), binPtIn := [bp], cmplx := false,
       overflow := [BusNegateLane.overflowCode ⟨w,bp,o⟩], misc := m, latency := L} =
      .ok (busNegateDrawing (List.replicate n ⟨w,bp,o⟩) L m) := by
  rw [busNegate_uniform_eq n w hn bp o L m]
  apply busNegate_eq _ L m (by simpa using hn)
  intro l hl
  have he : l = ⟨w,bp,o⟩ := (List.mem_replicate.mp hl).2
  subst l
  exact ⟨hw,hbp⟩

end Casper.Blocks
