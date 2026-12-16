/- Bit-level equations of the actual convert_of overflow logic, before any numerical claim. -/
import CasperLean.Blocks.ConvertOfProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Convert
open Casper.HW

/-- Canonical one-bit Boolean values used by the generated slices and logical gates. -/
def convertOfBool (b : Bool) : TV := ⟨{w:=1,bool:=true},if b then 1 else 0⟩

/-- One of the source's consecutive MSB-relative input bits. -/
def convertOfTopBit (w x j : ℕ) : Bool := decide (x / 2^(w-1-j) % 2 = 1)

def convertOfTopBits (p : ConvertOfP) (x : ℕ) : List Bool :=
  (List.range (convertOfCount p)).map (convertOfTopBit p.bitWidthI.toNat x)

/-- The stock flag checks whether the inspected bits contain both Boolean values.
The zero-lost-bit branch is the source's constant false, independently of rounding. -/
def convertOfFlag (p : ConvertOfP) (x : ℕ) : Bool :=
  if convertOfLost p = 0 then false else
    (!(convertOfTopBits p x).all (!·)) && (!(convertOfTopBits p x).all id)

theorem convertOfBool_invert (b : Bool) :
    (Prim.inverter 0).evalComb [convertOfBool b] = some (convertOfBool (!b)) := by
  cases b <;> rfl

/-- The actual arbitrary-arity NAND primitive on one-bit Boolean inputs. -/
theorem convertOfBool_nand (bs : List Bool) (hn : bs ≠ []) (L : ℕ) :
    (Prim.logical .nand bs.length L).evalComb (bs.map convertOfBool) =
      some (convertOfBool (!(bs.all id))) := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    cases b <;> simp [Prim.evalComb,convertOfBool,List.map_map,Function.comp_def]

theorem convertOfBool_and (a b : Bool) (L : ℕ) :
    (Prim.logical .and 2 L).evalComb [convertOfBool a,convertOfBool b] =
      some (convertOfBool (a && b)) := by
  cases a <;> cases b <;> rfl

/-- Each actual source slice extracts the specified Boolean bit whenever its position fits. -/
theorem convertOfTopBit_slice (p : ConvertOfP) (x j : ℕ) (hj : j < p.bitWidthI.toNat) :
    (Prim.sliceU 1 (-(j : ℤ)) true).evalComb [⟨convertOfInputTy p,x⟩] =
      some (convertOfBool (convertOfTopBit p.bitWidthI.toNat x j)) := by
  have hlow : 0 ≤ (p.bitWidthI.toNat : ℤ) + (-(j : ℤ)) - 1 := by omega
  have hnat : ((p.bitWidthI.toNat : ℤ) + (-(j : ℤ)) - 1).toNat =
      p.bitWidthI.toNat-1-j := by omega
  have hbit : x / 2^(p.bitWidthI.toNat-1-j) % 2 < 2 := Nat.mod_lt _ (by omega)
  simp only [Prim.evalComb,convertOfInputTy]
  rw [ite_eq_left ⟨by omega, hlow, by simp⟩]
  simp only [Nat.cast_one,hnat,Prim.sliceTy,convertOfBool,convertOfTopBit,Nat.pow_one,
    ↓reduceIte,decide_eq_true_eq]
  split_ifs with h
  · rw [h]
  · have hz : x / 2^(p.bitWidthI.toNat-1-j) % 2 = 0 := by omega
    rw [hz]

/-- The two NAND gates and final AND compute the stock mixed-bit predicate. -/
theorem convertOfFlag_comb (p : ConvertOfP) (x : ℕ) (hz : convertOfLost p ≠ 0) :
    (Prim.logical .and 2 (convertOfAndLatency p)).evalComb
      [convertOfBool (!(convertOfTopBits p x).all (!·)),
       convertOfBool (!(convertOfTopBits p x).all id)] = some (convertOfBool (convertOfFlag p x)) := by
  rw [convertOfBool_and]
  simp [convertOfFlag,hz]

/-- The stock nonconstant flag is exactly a test for mixed high input bits. -/
theorem convertOfFlag_eq_true (p : ConvertOfP) (x : ℕ) (hz : convertOfLost p ≠ 0) :
    convertOfFlag p x = true ↔
      false ∈ convertOfTopBits p x ∧ true ∈ convertOfTopBits p x := by
  simp [convertOfFlag,hz,Bool.and_eq_true,and_comm]

end Casper.Convert
