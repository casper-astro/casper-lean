/- The special source stage-two mux agrees with the concrete ideal quarter-turn.
This is separate from the finite-width saturating-negation displacement. -/
import CasperLean.FFT.BiplexComplexTwoTrace
import CasperLean.FFT.BiplexForwardRoot

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Quarter turn of the concrete standard forward root. -/
theorem biplexForwardRoot_quarter (m : ℕ) (hm : 2 ≤ m) :
    biplexForwardRoot m ^ (2^(m-2)) = -Complex.I := by
  unfold biplexForwardRoot
  rw [←Complex.exp_nat_mul]
  have hp : (2:ℂ)^m=(2:ℂ)^(m-2)*4 := by
    calc
      (2:ℂ)^m=(2:ℂ)^((m-2)+2) := congrArg ((2:ℂ)^·) (by omega)
      _=_ := by rw [pow_add]; norm_num
  have hn : (2:ℂ)^(m-2)≠0 := pow_ne_zero _ (by norm_num)
  have he : ((2^(m-2):ℕ):ℂ)*
      (((-(2:ℝ)*Real.pi/(2:ℝ)^m:ℝ):ℂ)*Complex.I)=
      ((-(Real.pi/2):ℝ):ℂ)*Complex.I := by
    push_cast
    rw [hp]
    field_simp [hn]
    ring
  rw [he,Complex.exp_mul_I]
  simp

/-- Source selector extracted from the real reset-counted phase. -/
theorem biplexStageTwoSelect_eq (p : BiplexCoreP) (index : ℕ) (hn : 2 ≤ p.FFTSize) :
    biplexStageTwoSelect p index=index/2^(p.FFTSize-2)%2 := by
  have hp : (2:ℕ)^(p.FFTSize-1)=2^(p.FFTSize-2)*2 := by
    rw [show p.FFTSize-1=(p.FFTSize-2)+1 by omega,pow_succ]
  unfold biplexStageTwoSelect
  rw [hp,Nat.mod_mul, Nat.add_comm, Nat.mul_add_div (by positivity)]
  rw [Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]
  simp

/-- At stage two the concrete forward root matches the actual selected 1/−i
coefficient. No ROM or floating-point identity is needed. -/
theorem biplexStageRoot_two_forward (p : BiplexCoreP) (index : ℕ) (hn : 2 ≤ p.FFTSize) :
    biplexStageRoot p (biplexForwardRoot p.FFTSize) 1 index=
      biplexTwoCoefficient (biplexStageTwoSelect p index) := by
  rw [biplexStageTwoSelect_eq p index hn]
  unfold biplexStageRoot
  simp only [show 1+1=2 by rfl,reverseBits,List.range_succ,List.range_zero]
  rw [pow_mul,biplexForwardRoot_quarter p.FFTSize hn]
  have hi := Nat.mod_lt (index/2^(p.FFTSize-2)) (by omega : 0<2)
  generalize index/2^(p.FFTSize-2)%2 = j at *
  interval_cases j <;> simp [biplexTwoCoefficient]

end Casper.FFT
