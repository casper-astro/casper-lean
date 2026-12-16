/- Composition through actual captured37-bit add/sub and final roundInf/saturate
converter. Legal arbitrary phase histories; actual phase counter/reset wrapper,
HDL frontend and primitive interpretation remain external boundaries. -/
import CasperLean.Migration.M2025a.ComplexProductComposition
import CasperLean.Migration.M2025a.CapturedRoundInf
import CasperLean.Migration.M2025a.CapturedPublicSideband

namespace Casper.Migration.M2025a.TwiddleArithmetic
open Casper.Fixed Casper.Migration.M2025a
open SignedProduct ProductComposition ComplexProduct

def combineWord (subtract : Bool) (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Fin (2^37) :=
  ⟨(ComplexCombine.run (ComplexCombine.canonical subtract) a b rise t).getD 0,by
    rw [ComplexCombine.canonical_run subtract a b rise clock0 t]
    simp only [Option.getD_some]
    split
    · rw [ComplexCombine.canonical_raw]; exact toBits_lt _ _
    · decide +kernel⟩

def realWord (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Fin (2^37) :=
  combineWord true (productWord .real .real theta b rise clock0)
    (productWord .imaginary .imaginary theta b rise clock0) rise clock0 t

def imaginaryWord (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Fin (2^37) :=
  combineWord false (productWord .imaginary .real theta b rise clock0)
    (productWord .real .imaginary theta b rise clock0) rise clock0 t

def realInteger (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (t : Nat) : Int :=
  coefficientInteger false theta t * dataInteger .real b t -
    coefficientInteger true theta t * dataInteger .imaginary b t

def imaginaryInteger (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (t : Nat) : Int :=
  coefficientInteger true theta t * dataInteger .real b t +
    coefficientInteger false theta t * dataInteger .imaginary b t

theorem realWord_decoded (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 9≤t) :
    ofBits true 37 (realWord theta b rise clock0 t).val = realInteger theta b (t-9) := by
  obtain ⟨re,im,hr,hi,hre,him⟩ := after9 theta b rise clock0 t ht
  have he : (realWord theta b rise clock0 t).val = (realRun theta b rise clock0 t).getD 0 := by
    rw [realRun,CombineCapture.real_checked]; rfl
  rw [he,hr]; exact hre

theorem imaginaryWord_decoded (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 9≤t) :
    ofBits true 37 (imaginaryWord theta b rise clock0 t).val = imaginaryInteger theta b (t-9) := by
  obtain ⟨re,im,hr,hi,hre,him⟩ := after9 theta b rise clock0 t ht
  have he : (imaginaryWord theta b rise clock0 t).val = (imaginaryRun theta b rise clock0 t).getD 0 := by
    rw [imaginaryRun,CombineCapture.imaginary_checked]; rfl
  rw [he,hi]; exact him

def realOutput (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Option Nat :=
  RoundInf37.run RoundInfCapture.real (realWord theta b rise clock0) rise t

def imaginaryOutput (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Option Nat :=
  RoundInf37.run RoundInfCapture.imaginary (imaginaryWord theta b rise clock0) rise t

def quantized (z : Int) : Nat := toBits 19 (fit .saturate true 19 (round .roundInf z 17))

/-- Both public BWO components derive from the same original typed B/phase
sample ten clocks earlier. No requested arithmetic result or fit assumption is
supplied as a premise. -/
theorem after10 (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 10≤t) :
    realOutput theta b rise clock0 t = some (quantized (realInteger theta b (t-10))) ∧
    imaginaryOutput theta b rise clock0 t = some (quantized (imaginaryInteger theta b (t-10))) := by
  constructor
  · unfold realOutput
    rw [RoundInfCapture.real_after _ rise clock0 t (by omega),
      realWord_decoded theta b rise clock0 (t-1) (by omega)]
    simp only [quantized,show t-1-9=t-10 by omega]
  · unfold imaginaryOutput
    rw [RoundInfCapture.imaginary_after _ rise clock0 t (by omega),
      imaginaryWord_decoded theta b rise clock0 (t-1) (by omega)]
    simp only [quantized,show t-1-9=t-10 by omega]

def bwo (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Nat :=
  Casper.concat [((realOutput theta b rise clock0 t).getD 0,19),
    ((imaginaryOutput theta b rise clock0 t).getD 0,19)]

/-- Complete selected represented twiddle public data interface, under continuous
clock/CE-high and arbitrary supplied legal phases. Actual counter/theta wrapper
and the raw HDL/frontend/vendor bridge are separate obligations. -/
theorem all_ports_after10 (theta : Nat → Fin 4) (a b : Nat → Fin (2^36)) (sync : Nat → Bool)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 10≤t) :
    bwo theta b rise clock0 t = Casper.concat [(quantized (realInteger theta b (t-10)),19),
      (quantized (imaginaryInteger theta b (t-10)),19)] ∧
    (∀ bit : Fin 36, PublicSideband.run a sync rise t ⟨bit.val,by omega⟩ = bitAt (a (t-10)).val bit.val) ∧
    PublicSideband.run a sync rise t ⟨36,by decide⟩ = (sync (t-10)).toNat := by
  obtain ⟨hr,hi⟩ := after10 theta b rise clock0 t ht
  refine ⟨?_,?_,?_⟩
  · simp only [bwo,hr,hi,Option.getD_some]
  · intro bit; exact PublicSideband.ao_after a sync rise clock0 t ht bit
  · exact PublicSideband.sync_after a sync rise clock0 t ht

#print axioms realWord_decoded
#print axioms imaginaryWord_decoded
#print axioms after10
#print axioms all_ports_after10
end Casper.Migration.M2025a.TwiddleArithmetic
