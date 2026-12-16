import CasperLean.Migration.M2025a.ComplexCombine
namespace Casper.Migration.M2025a.CombineCapture
open Casper.Fixed
open Casper.Migration.M2025a.ComplexCombine
def real : Config := {subtract := true, aSigned := true, bSigned := true, aWidth := 37, bWidth := 37, yWidth := 37, aSignExtend := true, bSignExtend := true, stages := [{width := 37, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}]}
theorem real_checked : real = canonical true := by decide +kernel
theorem real_decoded (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 1≤t) :
    ∃ word, run real a b rise t = some word ∧
      ofBits true 37 word = operation true (ofBits true 36 (a (t-1)).val) (ofBits true 36 (b (t-1)).val) := by
  rw [real_checked]; exact canonical_decoded true a b rise clock0 t ht
#print axioms real_decoded
def imaginary : Config := {subtract := false, aSigned := true, bSigned := true, aWidth := 37, bWidth := 37, yWidth := 37, aSignExtend := true, bSignExtend := true, stages := [{width := 37, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}]}
theorem imaginary_checked : imaginary = canonical false := by decide +kernel
theorem imaginary_decoded (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 1≤t) :
    ∃ word, run imaginary a b rise t = some word ∧
      ofBits true 37 word = operation false (ofBits true 36 (a (t-1)).val) (ofBits true 36 (b (t-1)).val) := by
  rw [imaginary_checked]; exact canonical_decoded false a b rise clock0 t ht
#print axioms imaginary_decoded
def output74 : Array (Nat × Nat) := #[(1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (1,20), (1,21), (1,22), (1,23), (1,24), (1,25), (1,26), (1,27), (1,28), (1,29), (1,30), (1,31), (1,32), (1,33), (1,34), (1,35), (1,36), (0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (0,16), (0,17), (0,18), (0,19), (0,20), (0,21), (0,22), (0,23), (0,24), (0,25), (0,26), (0,27), (0,28), (0,29), (0,30), (0,31), (0,32), (0,33), (0,34), (0,35), (0,36)]
theorem output74_checked (bit : Fin 74) : output74.getD bit.val (999,999) = if bit.val<37 then (1,bit.val) else (0,bit.val-37) := by
  fin_cases bit <;> decide +kernel
end Casper.Migration.M2025a.CombineCapture
