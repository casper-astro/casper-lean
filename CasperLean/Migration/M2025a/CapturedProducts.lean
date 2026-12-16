import CasperLean.Migration.M2025a.SignedProduct
namespace Casper.Migration.M2025a.ProductCapture
open Casper.Fixed
open Casper.Migration.M2025a.SignedProduct
def rere : Config :=
  {aSigned := true, bSigned := true, aWidth := 18, bWidth := 18, yWidth := 36, aField := .real, bField := .real, stages := [{width := 36, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}, {width := 36, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}]}
theorem rere_checked : rere = canonical .real .real := by decide +kernel
theorem rere_word (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) :
    run rere a b rise t = some (if 2≤t then raw rere (a (t-2)) (b (t-2)) else 0) := by
  rw [rere_checked]; exact canonical_run _ _ a b rise clock0 t
theorem rere_decoded (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 2≤t) :
    ∃ word, run rere a b rise t = some word ∧
      ofBits true 36 word = ofBits true 18 (select .real (a (t-2))).val *
        ofBits true 18 (select .real (b (t-2))).val := by
  rw [rere_checked]; exact canonical_decoded _ _ a b rise clock0 t ht
#print axioms rere_decoded
def imim : Config :=
  {aSigned := true, bSigned := true, aWidth := 18, bWidth := 18, yWidth := 36, aField := .imaginary, bField := .imaginary, stages := [{width := 36, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}, {width := 36, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}]}
theorem imim_checked : imim = canonical .imaginary .imaginary := by decide +kernel
theorem imim_word (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) :
    run imim a b rise t = some (if 2≤t then raw imim (a (t-2)) (b (t-2)) else 0) := by
  rw [imim_checked]; exact canonical_run _ _ a b rise clock0 t
theorem imim_decoded (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 2≤t) :
    ∃ word, run imim a b rise t = some word ∧
      ofBits true 36 word = ofBits true 18 (select .imaginary (a (t-2))).val *
        ofBits true 18 (select .imaginary (b (t-2))).val := by
  rw [imim_checked]; exact canonical_decoded _ _ a b rise clock0 t ht
#print axioms imim_decoded
def imre : Config :=
  {aSigned := true, bSigned := true, aWidth := 18, bWidth := 18, yWidth := 36, aField := .imaginary, bField := .real, stages := [{width := 36, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}, {width := 36, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}]}
theorem imre_checked : imre = canonical .imaginary .real := by decide +kernel
theorem imre_word (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) :
    run imre a b rise t = some (if 2≤t then raw imre (a (t-2)) (b (t-2)) else 0) := by
  rw [imre_checked]; exact canonical_run _ _ a b rise clock0 t
theorem imre_decoded (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 2≤t) :
    ∃ word, run imre a b rise t = some word ∧
      ofBits true 36 word = ofBits true 18 (select .imaginary (a (t-2))).val *
        ofBits true 18 (select .real (b (t-2))).val := by
  rw [imre_checked]; exact canonical_decoded _ _ a b rise clock0 t ht
#print axioms imre_decoded
def reim : Config :=
  {aSigned := true, bSigned := true, aWidth := 18, bWidth := 18, yWidth := 36, aField := .real, bField := .imaginary, stages := [{width := 36, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}, {width := 36, init := 0, clock := 0, ce := true, clockPositive := true, enablePositive := true}]}
theorem reim_checked : reim = canonical .real .imaginary := by decide +kernel
theorem reim_word (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) :
    run reim a b rise t = some (if 2≤t then raw reim (a (t-2)) (b (t-2)) else 0) := by
  rw [reim_checked]; exact canonical_run _ _ a b rise clock0 t
theorem reim_decoded (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 2≤t) :
    ∃ word, run reim a b rise t = some word ∧
      ofBits true 36 word = ofBits true 18 (select .real (a (t-2))).val *
        ofBits true 18 (select .imaginary (b (t-2))).val := by
  rw [reim_checked]; exact canonical_decoded _ _ a b rise clock0 t ht
#print axioms reim_decoded
end Casper.Migration.M2025a.ProductCapture
