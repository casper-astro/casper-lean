import CasperLean.Migration.M2025a.RoundInf37
namespace Casper.Migration.M2025a.RoundInfCapture
open Casper.Migration.M2025a.RoundInf37
open Casper.Fixed
def real : Config := {guardBit := 16, signBit := 36, lowWidth := 16, signMuxA := true, signMuxB := false, lowMuxB := true, guardMuxA := false, shift := 17, extension := 2, workWidth := 22, addASigned := false, addBSigned := false, safeBits := [21, 18, 19, 20], clampSign := 21, clampPositive := 262143, clampNegative := 262144, outWidth := 19, stages := [{width := 19, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}]}
theorem real_checked : real = canonical := by decide +kernel
theorem real_after (input : Nat → Fin (2^37)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 1≤t) :
    run real input rise t = some (toBits 19 (fit .saturate true 19
      (round .roundInf (ofBits true 37 (input (t-1)).val) 17))) := by
  rw [real_checked]; exact canonical_after input rise clock0 t ht
#print axioms real_after
def imaginary : Config := {guardBit := 16, signBit := 36, lowWidth := 16, signMuxA := true, signMuxB := false, lowMuxB := true, guardMuxA := false, shift := 17, extension := 2, workWidth := 22, addASigned := false, addBSigned := false, safeBits := [21, 18, 19, 20], clampSign := 21, clampPositive := 262143, clampNegative := 262144, outWidth := 19, stages := [{width := 19, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}]}
theorem imaginary_checked : imaginary = canonical := by decide +kernel
theorem imaginary_after (input : Nat → Fin (2^37)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 1≤t) :
    run imaginary input rise t = some (toBits 19 (fit .saturate true 19
      (round .roundInf (ofBits true 37 (input (t-1)).val) 17))) := by
  rw [imaginary_checked]; exact canonical_after input rise clock0 t ht
#print axioms imaginary_after
end Casper.Migration.M2025a.RoundInfCapture
