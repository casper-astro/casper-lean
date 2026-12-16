/- Word-level semantics of the actual converter: carry/mux/reduce/add, signed19
roundInf/saturation and one represented FDE stage. Vendor default INIT and HDL
frontend interpretation remain external; all histories are typed Fin words. -/
import CasperLean.Migration.M2025a.ComplexCombine
namespace Casper.Migration.M2025a.RoundInf37
open Casper.Fixed
set_option maxHeartbeats 2000000

def truncated (word : Fin (2^37)) : Int :=
  if 2^36≤word.val then ((word.val/131072 : Nat):Int)-1048576 else ((word.val/131072 : Nat):Int)

def carry (word : Fin (2^37)) : Nat :=
  if bitAt word.val 16=0 then 0 else
    if 2^36≤word.val ∧ word.val%65536=0 then 0 else 1

theorem carry_round (word : Fin (2^37)) :
    truncated word + (carry word : Int) = round .roundInf (ofBits true 37 word.val) 17 := by
  have hw := word.isLt
  unfold truncated carry bitAt Casper.Fixed.round Casper.Fixed.ofBits
  norm_num at hw ⊢
  split_ifs <;> omega

def work22 (word : Fin (2^37)) : Nat :=
  (word.val/131072 + (if 2^36≤word.val then 3145728 else 0) + carry word) % 4194304

theorem work22_eq (word : Fin (2^37)) :
    work22 word = toBits 22 (round .roundInf (ofBits true 37 word.val) 17) := by
  rw [←carry_round]
  have hw := word.isLt
  unfold work22 truncated carry bitAt toBits
  norm_num at hw ⊢
  split_ifs <;> omega

theorem rounded_range (word : Fin (2^37)) :
    -(2:Int)^21 ≤ round .roundInf (ofBits true 37 word.val) 17 ∧
      round .roundInf (ofBits true 37 word.val) 17 < (2:Int)^21 := by
  rw [←carry_round]
  have hw := word.isLt
  unfold truncated carry bitAt
  norm_num at hw ⊢
  split_ifs <;> omega

def workWord (word : Fin (2^37)) : Fin (2^22) :=
  ⟨work22 word,by unfold work22; exact Nat.mod_lt _ (by decide)⟩

theorem work_decode (word : Fin (2^37)) :
    ofBits true 22 (workWord word).val = round .roundInf (ofBits true 37 word.val) 17 := by
  rw [show (workWord word).val = work22 word by rfl,work22_eq]
  exact ofBits_toBits_signed 22 _ (by decide) (rounded_range word).1 (rounded_range word).2

def saturate19 (word : Fin (2^22)) : Nat :=
  if word.val/262144=0 ∨ word.val/262144=15 then word.val%524288
  else if 2097152≤word.val then 262144 else 262143

theorem saturate19_eq (word : Fin (2^22)) :
    saturate19 word = toBits 19 (fit .saturate true 19 (ofBits true 22 word.val)) := by
  have hw := word.isLt
  unfold saturate19 fit toBits ofBits lo hi
  norm_num [max_def,min_def] at hw ⊢
  split_ifs <;> omega

def convert (word : Fin (2^37)) : Nat := saturate19 (workWord word)

theorem convert_eq (word : Fin (2^37)) :
    convert word = toBits 19 (fit .saturate true 19 (round .roundInf (ofBits true 37 word.val) 17)) := by
  rw [convert,saturate19_eq,work_decode]


structure Config where
  guardBit : Nat
  signBit : Nat
  lowWidth : Nat
  signMuxA : Bool
  signMuxB : Bool
  lowMuxB : Bool
  guardMuxA : Bool
  shift : Nat
  extension : Nat
  workWidth : Nat
  addASigned : Bool
  addBSigned : Bool
  safeBits : List Nat
  clampSign : Nat
  clampPositive : Nat
  clampNegative : Nat
  outWidth : Nat
  stages : List SignedProduct.Register
  deriving DecidableEq, Repr

def canonical : Config :=
  ⟨16,36,16,true,false,true,false,17,2,22,false,false,[21,18,19,20],21,
    262143,262144,19,[⟨19,0,0,true,true,true⟩]⟩

def mux (s a b : Bool) : Bool := if s then b else a
def carryGate (cfg : Config) (w : Fin (2^37)) : Bool :=
  mux (decide (bitAt w.val cfg.guardBit ≠ 0)) cfg.guardMuxA
    (mux (decide (w.val % 2^cfg.lowWidth ≠ 0))
      (mux (decide (bitAt w.val cfg.signBit ≠ 0)) cfg.signMuxA cfg.signMuxB) cfg.lowMuxB)

def workGate (cfg : Config) (w : Fin (2^37)) : Nat :=
  let a := w.val / 2^cfg.shift + bitAt w.val cfg.signBit * 2^(37-cfg.shift) * (2^cfg.extension-1)
  toBits cfg.workWidth (ofBits cfg.addASigned cfg.workWidth a +
    ofBits cfg.addBSigned cfg.workWidth (carryGate cfg w).toNat)

def safeGate (cfg : Config) (w : Nat) : Bool :=
  !(cfg.safeBits.any fun bit => decide (bitAt w bit ≠ 0)) ||
    (cfg.safeBits.all fun bit => decide (bitAt w bit ≠ 0))

def raw (cfg : Config) (w : Fin (2^37)) : Nat :=
  let v := workGate cfg w
  if safeGate cfg v then v % 2^cfg.outWidth
  else if bitAt v cfg.clampSign ≠ 0 then cfg.clampNegative else cfg.clampPositive

theorem highBit37 (w : Fin (2^37)) :
    bitAt w.val 36 = if 2^36≤w.val then 1 else 0 := by
  have hw := w.isLt
  unfold bitAt
  norm_num at hw ⊢
  split <;> omega

theorem carryGate_eq (w : Fin (2^37)) : (carryGate canonical w).toNat = carry w := by
  by_cases hs : 68719476736≤w.val <;> by_cases hg : bitAt w.val 16=0 <;>
    by_cases hl : w.val%65536=0 <;>
    simp [carryGate,canonical,mux,carry,highBit37,hs,hg,hl]

theorem workGate_eq (w : Fin (2^37)) : workGate canonical w = work22 w := by
  unfold workGate
  rw [carryGate_eq]
  simp only [canonical]
  rw [highBit37]
  unfold work22 ofBits toBits
  norm_num
  split_ifs <;> norm_num <;> omega

theorem safeGate_eq (w : Fin (2^22)) :
    safeGate canonical w.val = decide (w.val/262144=0 ∨ w.val/262144=15) := by
  have hw := w.isLt
  apply Bool.eq_iff_iff.mpr
  simp [safeGate,canonical,bitAt]
  norm_num at hw ⊢
  omega

theorem highBit22 (w : Fin (2^22)) :
    bitAt w.val 21 ≠ 0 ↔ 2097152≤w.val := by
  have hw := w.isLt
  unfold bitAt
  norm_num at hw ⊢
  omega

theorem raw_eq (w : Fin (2^37)) : raw canonical w = convert w := by
  unfold raw
  rw [workGate_eq]
  change (if safeGate canonical (workWord w).val then _ else _) = _
  rw [safeGate_eq]
  change (if decide ((workWord w).val/262144=0 ∨ (workWord w).val/262144=15) then
    (workWord w).val%524288 else if bitAt (workWord w).val 21 ≠ 0 then 262144 else 262143) = convert w
  simp [highBit22,convert,saturate19]

theorem raw_conversion (w : Fin (2^37)) :
    raw canonical w = toBits 19 (fit .saturate true 19 (round .roundInf (ofBits true 37 w.val) 17)) := by
  rw [raw_eq,convert_eq]

def run (cfg : Config) (input : Nat → Fin (2^37)) (rise : Nat → Nat → Bool) (t : Nat) : Option Nat :=
  SignedProduct.registersRun (fun s => raw cfg (input s)) rise cfg.stages t

theorem canonical_run (input : Nat → Fin (2^37)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) :
    run canonical input rise t = some (if 1≤t then convert (input (t-1)) else 0) := by
  cases t with
  | zero => simp [run,canonical,SignedProduct.registersRun]
  | succ t =>
    have hf : convert (input t) < 2^19 := by rw [convert_eq]; exact toBits_lt _ _
    unfold run
    change SignedProduct.registersRun _ rise [⟨19,0,0,true,true,true⟩] (t+1) = _
    simp [SignedProduct.registersRun,clock0,raw_eq]
    simpa using hf

theorem canonical_after (input : Nat → Fin (2^37)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 1≤t) :
    run canonical input rise t = some (toBits 19 (fit .saturate true 19
      (round .roundInf (ofBits true 37 (input (t-1)).val) 17))) := by
  rw [canonical_run input rise clock0 t,ite_eq_left ht,convert_eq]

-- Half ties, lower residue, and saturation distinguish roundInf from truncation,
-- roundEven, and wrapping, including the negative half-tie exception.
theorem controls :
    carry ⟨65536,by decide⟩=1 ∧ carry ⟨137438887936,by decide⟩=0 ∧
    carry ⟨137438887937,by decide⟩=1 ∧
    convert ⟨34359738368,by decide⟩=262143 ∧
    convert ⟨103079084032,by decide⟩=262144 := by decide +kernel

#print axioms carry_round
#print axioms raw_conversion
#print axioms canonical_after
#print axioms controls
end Casper.Migration.M2025a.RoundInf37
