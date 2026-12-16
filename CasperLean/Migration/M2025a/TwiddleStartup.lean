/- Zero startup derived through the captured B-sideband, products, combine and
converter pipelines; no desired output/startup premise is supplied. -/
import CasperLean.Migration.M2025a.TwiddleArithmetic

namespace Casper.Migration.M2025a.TwiddleStartup
open Casper.Fixed Casper.Migration.M2025a
open SignedProduct ProductComposition ComplexProduct TwiddleArithmetic

theorem product_zero (af bf : Field) (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : t<8) :
    (productWord af bf theta b rise clock0 t).val=0 := by
  unfold productWord
  change (SignedProduct.run (SignedProduct.canonical af bf) (coefficientWord theta rise clock0) (dataWord b) rise t).getD 0=0
  rw [SignedProduct.canonical_run af bf _ _ rise clock0 t]
  simp only [Option.getD_some]
  split
  · have hd : dataWord b (t-2)=⟨0,by decide⟩ := by simp [dataWord,show ¬6≤t-2 by omega]
    rw [hd]
    cases bf <;> simp [SignedProduct.raw,SignedProduct.canonical,select,Casper.field,ofBits,toBits]
  · rfl

theorem realWord_zero (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : t<9) :
    (realWord theta b rise clock0 t).val=0 := by
  unfold realWord combineWord
  change (ComplexCombine.run (ComplexCombine.canonical true) _ _ rise t).getD 0=0
  rw [ComplexCombine.canonical_run true _ _ rise clock0 t]
  simp only [Option.getD_some]
  split
  · have hr := product_zero .real .real theta b rise clock0 (t-1) (by omega)
    have hi := product_zero .imaginary .imaginary theta b rise clock0 (t-1) (by omega)
    simp [ComplexCombine.raw,ComplexCombine.canonical,ComplexCombine.operation,ComplexCombine.extend36,hr,hi,bitAt,ofBits,toBits]
  · rfl

theorem imaginaryWord_zero (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : t<9) :
    (imaginaryWord theta b rise clock0 t).val=0 := by
  unfold imaginaryWord combineWord
  change (ComplexCombine.run (ComplexCombine.canonical false) _ _ rise t).getD 0=0
  rw [ComplexCombine.canonical_run false _ _ rise clock0 t]
  simp only [Option.getD_some]
  split
  · have hr := product_zero .imaginary .real theta b rise clock0 (t-1) (by omega)
    have hi := product_zero .real .imaginary theta b rise clock0 (t-1) (by omega)
    simp [ComplexCombine.raw,ComplexCombine.canonical,ComplexCombine.operation,ComplexCombine.extend36,hr,hi,bitAt,ofBits,toBits]
  · rfl

theorem outputs_zero (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : t<10) :
    realOutput theta b rise clock0 t=some 0 ∧ imaginaryOutput theta b rise clock0 t=some 0 := by
  constructor
  · unfold realOutput
    rw [RoundInfCapture.real_checked,RoundInf37.canonical_run _ rise clock0 t]
    split
    · have h := realWord_zero theta b rise clock0 (t-1) (by omega)
      simp [RoundInf37.convert_eq,h,ofBits,Casper.Fixed.round,fit,lo,hi,toBits]
    · rfl
  · unfold imaginaryOutput
    rw [RoundInfCapture.imaginary_checked,RoundInf37.canonical_run _ rise clock0 t]
    split
    · have h := imaginaryWord_zero theta b rise clock0 (t-1) (by omega)
      simp [RoundInf37.convert_eq,h,ofBits,Casper.Fixed.round,fit,lo,hi,toBits]
    · rfl

theorem all_ports_zero (theta : Nat → Fin 4) (a b : Nat → Fin (2^36)) (sync : Nat → Bool)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : t<10) :
    bwo theta b rise clock0 t=0 ∧ PublicSideband.run a sync rise t=(fun _ => 0) := by
  obtain ⟨hr,hi⟩ := outputs_zero theta b rise clock0 t ht
  refine ⟨?_,PublicSideband.startup a sync rise clock0 t ht⟩
  simp [bwo,hr,hi,Casper.concat]

#print axioms product_zero
#print axioms realWord_zero
#print axioms imaginaryWord_zero
#print axioms outputs_zero
#print axioms all_ports_zero
end Casper.Migration.M2025a.TwiddleStartup
