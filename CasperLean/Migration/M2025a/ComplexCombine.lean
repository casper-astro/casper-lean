/- Exact signed37 real/imaginary combination of signed36 product words.
HDL/extractor and primitive interpretation remain external boundaries. -/
import CasperLean.Migration.M2025a.SignedProduct

namespace Casper.Migration.M2025a.ComplexCombine
open Casper.Fixed Casper.Migration.M2025a.SignedProduct

structure Config where
  subtract : Bool
  aSigned : Bool
  bSigned : Bool
  aWidth : Nat
  bWidth : Nat
  yWidth : Nat
  aSignExtend : Bool
  bSignExtend : Bool
  stages : List Register
  deriving DecidableEq, Repr

def outputRegister : Register := ⟨37,0,0,true,true,true⟩
def canonical (subtract : Bool) : Config := ⟨subtract,true,true,37,37,37,true,true,[outputRegister]⟩

def extend36 (signed : Bool) (word : Fin (2^36)) : Nat :=
  word.val + (if signed then bitAt word.val 35 else 0) * 2^36

theorem high_bit (word : Fin (2^36)) :
    bitAt word.val 35 = if 2^35≤word.val then 1 else 0 := by
  have hw := word.isLt
  unfold bitAt
  norm_num at hw ⊢
  split <;> omega

theorem extend36_decode (word : Fin (2^36)) :
    ofBits true 37 (extend36 true word) = ofBits true 36 word.val := by
  unfold extend36
  simp only [ite_true,high_bit]
  have hw := word.isLt
  split
  · rename_i hs
    norm_num [ofBits] at hw hs ⊢
    omega
  · rename_i hs
    norm_num [ofBits] at hw hs ⊢
    omega

def operation (subtract : Bool) (a b : Int) : Int := if subtract then a-b else a+b

theorem operation_range (subtract : Bool) (a b : Fin (2^36)) :
    -(2:Int)^36 ≤ operation subtract (ofBits true 36 a.val) (ofBits true 36 b.val) ∧
    operation subtract (ofBits true 36 a.val) (ofBits true 36 b.val) < (2:Int)^36 := by
  have ha := ofBits_signed_bounds 36 a.val (by decide) a.isLt
  have hb := ofBits_signed_bounds 36 b.val (by decide) b.isLt
  cases subtract <;> norm_num [operation] at ha hb ⊢ <;> omega

def raw (cfg : Config) (a b : Fin (2^36)) : Nat :=
  toBits cfg.yWidth (operation cfg.subtract
    (ofBits cfg.aSigned cfg.aWidth (extend36 cfg.aSignExtend a))
    (ofBits cfg.bSigned cfg.bWidth (extend36 cfg.bSignExtend b)))

def run (cfg : Config) (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool) (t : Nat) : Option Nat :=
  registersRun (fun s => raw cfg (a s) (b s)) rise cfg.stages t

theorem canonical_raw (subtract : Bool) (a b : Fin (2^36)) :
    raw (canonical subtract) a b = toBits 37 (operation subtract (ofBits true 36 a.val) (ofBits true 36 b.val)) := by
  simp only [raw,canonical,extend36_decode]

theorem canonical_run (subtract : Bool) (a b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) :
    run (canonical subtract) a b rise t =
      some (if 1≤t then raw (canonical subtract) (a (t-1)) (b (t-1)) else 0) := by
  cases t with
  | zero => simp [run,canonical,outputRegister,registersRun]
  | succ t =>
      have hf := toBits_lt 37 (operation subtract (ofBits true 36 (a t).val) (ofBits true 36 (b t).val))
      simp [run,canonical,outputRegister,registersRun,clock0,raw,extend36_decode]
      simpa using hf

theorem canonical_decoded (subtract : Bool) (a b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 1≤t) :
    ∃ word, run (canonical subtract) a b rise t = some word ∧
      ofBits true 37 word = operation subtract (ofBits true 36 (a (t-1)).val) (ofBits true 36 (b (t-1)).val) := by
  refine ⟨raw (canonical subtract) (a (t-1)) (b (t-1)),?_,?_⟩
  · simp [canonical_run subtract a b rise clock0 t,ht]
  · rw [canonical_raw]
    exact ofBits_toBits_signed 37 _ (by decide) (operation_range subtract _ _).1 (operation_range subtract _ _).2

-- Controls distinguish sign extension and the required extra sum bit.
theorem sign_extension_matters :
    ofBits true 37 (extend36 true ⟨68719476735,by decide⟩) = -1 ∧
    ofBits true 37 (extend36 false ⟨68719476735,by decide⟩) = 68719476735 := by decide +kernel

theorem output_width_matters :
    ofBits true 37 (toBits 37 (17179869184+17179869184)) = 34359738368 ∧
    ofBits true 36 (toBits 36 (17179869184+17179869184)) = -34359738368 := by decide +kernel

#print axioms extend36_decode
#print axioms operation_range
#print axioms canonical_decoded
#print axioms sign_extension_matters
#print axioms output_width_matters
end Casper.Migration.M2025a.ComplexCombine
