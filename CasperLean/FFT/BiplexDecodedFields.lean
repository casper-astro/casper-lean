/- Uniform field composition for the actual packed local butterfly. -/
import CasperLean.FFT.BiplexNumericalProduct

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

theorem biplexField_field_replicate (n w x i : ℕ) (hi : i < n) :
    field (List.replicate n w) x i = x / 2^((n-i-1)*w) % 2^w := by
  have hget : (List.replicate n w).getD i 0 = w := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  simp only [Casper.field,hget,List.drop_replicate,List.sum_replicate]
  congr 1

theorem biplexField_mod_div_low (x e f w : ℕ) (h : e+w ≤ f) :
    (x % 2^f) / 2^e % 2^w = x / 2^e % 2^w := by
  have heq : f = e + (f-e) := by omega
  rw [heq,pow_add,Nat.mod_mul_right_div_self]
  rw [Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (by omega)

theorem biplexField_field_half (m w x k i : ℕ) (hk : k < 2) (hi : i < m) :
    field (List.replicate m w) (field [m*w,m*w] x k) i =
      field (List.replicate (2*m) w) x (k*m+i) := by
  have heq : m*w = (m-i-1)*w + (i+1)*w := by
    rw [← add_mul]
    congr 1
    omega
  have hle : (m-i-1)*w + w ≤ m*w := by
    rw [heq]
    have hwi : w ≤ (i+1)*w := by
      simpa using Nat.mul_le_mul_right w (by omega : 1 ≤ i+1)
    omega
  interval_cases k
  · simp only [zero_mul,zero_add]
    rw [biplexField_field_replicate m w _ i hi,
      biplexField_field_replicate (2*m) w _ i (by omega)]
    change (x / 2^(m*w) % 2^(m*w)) / 2^((m-i-1)*w) % 2^w =
      x / 2^((2*m-i-1)*w) % 2^w
    rw [biplexField_mod_div_low _ _ _ _ hle, Nat.div_div_eq_div_mul, ←pow_add]
    congr 1
    congr 1
    rw [←add_mul]
    have hcoef : m + (m-i-1) = 2*m-i-1 := by omega
    rw [hcoef]
  · simp only [one_mul]
    rw [biplexField_field_replicate m w _ i hi,
      biplexField_field_replicate (2*m) w _ (m+i) (by omega)]
    simp only [Casper.field,List.drop_succ_cons,List.drop_nil,List.sum_nil,
      pow_zero,Nat.div_one]
    change (x % 2^(m*w)) / 2^((m-i-1)*w) % 2^w =
      x / 2^((2*m-(m+i)-1)*w) % 2^w
    rw [biplexField_mod_div_low _ _ _ _ hle]
    congr 1
    congr 1
    have h : 2*m-(m+i)-1 = m-i-1 := by omega
    rw [h]

/-- Masking a whole uniform bus leaves each declared field unchanged. -/
theorem biplexField_mask (m w x i : ℕ) (hi : i < m) :
    Casper.field (List.replicate m w) (x%2^(m*w)) i=Casper.field (List.replicate m w) x i := by
  rw [biplexField_field_replicate m w _ i hi,biplexField_field_replicate m w _ i hi]
  apply biplexField_mod_div_low
  have h : (m-i-1)+1 ≤ m := by omega
  have hm := Nat.mul_le_mul_right w h
  simpa [Nat.add_mul] using hm

/-- Reading one component after joining two complete packed buses. -/
theorem biplexField_join (m w a b k i : ℕ) (hk : k<2) (hi : i < m) (hb : b<2^(m*w)) :
    Casper.field (List.replicate (2*m) w) (a*2^(m*w)+b) (k*m+i)=
      Casper.field (List.replicate m w) (if k=0 then a else b) i := by
  rw [←biplexField_field_half m w _ k i hk hi]
  interval_cases k
  · change Casper.field (List.replicate m w) (((a*2^(m*w)+b)/2^(m*w))%2^(m*w)) i =
      Casper.field (List.replicate m w) a i
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hb,Nat.zero_add]
    exact biplexField_mask m w a i hi
  · have hfield (x : ℕ) : Casper.field [m*w,m*w] x 1=x%2^(m*w) := by simp [Casper.field]
    rw [hfield]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt hb]
    rw [Nat.mod_eq_of_lt hb]

end Casper.FFT
