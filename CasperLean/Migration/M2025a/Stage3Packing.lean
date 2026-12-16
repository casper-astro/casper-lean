/- Exact word packing algebra used by the captured stage3 wire maps. -/
import CasperLean.Migration.M2025a.CoefficientInterface

namespace Casper.Migration.M2025a.Stage3Packing

def pieces (a b : Fin (2^36)) (sync : Bool) : List (Nat × Nat) :=
  [(b.val,36),(sync.toNat,1),(a.val,36)]

theorem pieces_fit (a b : Fin (2^36)) (sync : Bool) : Casper.Fits (pieces a b sync) := by
  intro pair hp
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact b.isLt
  · cases sync <;> decide +kernel
  · exact a.isLt

def pack73 (a b : Fin (2^36)) (sync : Bool) : Fin (2^73) :=
  ⟨Casper.concat (pieces a b sync),by
    have h := Casper.concat_lt (pieces a b sync) (pieces_fit a b sync)
    simpa [pieces] using h⟩

theorem field_b (a b : Fin (2^36)) (sync : Bool) :
    Casper.field [36,1,36] (pack73 a b sync).val 0 = b.val := by
  simpa [pieces,pack73] using Casper.field_concat (pieces a b sync) (pieces_fit a b sync) 0 (by simp [pieces])

theorem field_sync (a b : Fin (2^36)) (sync : Bool) :
    Casper.field [36,1,36] (pack73 a b sync).val 1 = sync.toNat := by
  simpa [pieces,pack73] using Casper.field_concat (pieces a b sync) (pieces_fit a b sync) 1 (by simp [pieces])

theorem field_a (a b : Fin (2^36)) (sync : Bool) :
    Casper.field [36,1,36] (pack73 a b sync).val 2 = a.val := by
  simpa [pieces,pack73] using Casper.field_concat (pieces a b sync) (pieces_fit a b sync) 2 (by simp [pieces])

/-- A field's bit corresponds to the exact physical bit at its MSB-first offset. -/
theorem bitAt_field (ws : List Nat) (word field bit : Nat) (hb : bit < ws.getD field 0) :
    bitAt (Casper.field ws word field) bit = bitAt word (bit+(ws.drop (field+1)).sum) := by
  calc
    _ = (Nat.testBit (Casper.field ws word field) bit).toNat := (Nat.toNat_testBit _ _).symm
    _ = (Nat.testBit word (bit+(ws.drop (field+1)).sum)).toNat := by
      congr 1
      change bit < (ws[field]?).getD 0 at hb
      simp [Casper.field,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,hb]
    _ = _ := Nat.toNat_testBit _ _

theorem bit_a (a b : Fin (2^36)) (sync : Bool) (bit : Fin 36) :
    bitAt (pack73 a b sync).val bit.val = bitAt a.val bit.val := by
  have h := bitAt_field [36,1,36] (pack73 a b sync).val 2 bit.val bit.isLt
  simpa only [field_a,List.drop_succ_cons,List.drop_zero,List.sum_nil,Nat.add_zero] using h.symm

theorem bit_b (a b : Fin (2^36)) (sync : Bool) (bit : Fin 36) :
    bitAt (pack73 a b sync).val (bit.val+37) = bitAt b.val bit.val := by
  have h := bitAt_field [36,1,36] (pack73 a b sync).val 0 bit.val bit.isLt
  simpa [field_b] using h.symm

theorem bit_sync (a b : Fin (2^36)) (sync : Bool) :
    bitAt (pack73 a b sync).val 36 = sync.toNat := by
  have h := bitAt_field [36,1,36] (pack73 a b sync).val 1 0 (by decide)
  rw [field_sync] at h
  cases sync <;> simpa [bitAt] using h.symm

def coefficientPieces (cos negativeSin : Fin (2^18)) : List (Nat × Nat) :=
  [(cos.val,18),(negativeSin.val,18)]

theorem coefficient_fit (cos negativeSin : Fin (2^18)) : Casper.Fits (coefficientPieces cos negativeSin) := by
  intro pair hp
  simp only [coefficientPieces,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact cos.isLt
  · exact negativeSin.isLt

def coefficient36 (cos negativeSin : Fin (2^18)) : Fin (2^36) :=
  ⟨Casper.concat (coefficientPieces cos negativeSin),by
    simpa [coefficientPieces] using Casper.concat_lt _ (coefficient_fit cos negativeSin)⟩

theorem coefficient_real (cos negativeSin : Fin (2^18)) :
    Casper.field [18,18] (coefficient36 cos negativeSin).val 0 = cos.val := by
  simpa [coefficientPieces,coefficient36] using Casper.field_concat _ (coefficient_fit cos negativeSin) 0 (by simp [coefficientPieces])

theorem coefficient_imaginary (cos negativeSin : Fin (2^18)) :
    Casper.field [18,18] (coefficient36 cos negativeSin).val 1 = negativeSin.val := by
  simpa [coefficientPieces,coefficient36] using Casper.field_concat _ (coefficient_fit cos negativeSin) 1 (by simp [coefficientPieces])

#print axioms bitAt_field
#print axioms field_b
#print axioms coefficient_real
end Casper.Migration.M2025a.Stage3Packing
