/- Packing and field extraction for a duplicated two-word complex input. -/
import CasperLean.Core.Bits

namespace Casper.ComplexBits

/-- Two `w`-bit fields, most significant field first. -/
def packed (w a b : ℕ) : ℕ := a * 2^w + b

/-- Two copies of the packed pair, making four fields `a,b,a,b`. -/
def dup (w a b : ℕ) : ℕ := packed w a b * 2^(2*w) + packed w a b

private def fields (w a b : ℕ) : List (ℕ × ℕ) :=
  [(a,w), (b,w), (a,w), (b,w)]

private theorem fields_fit (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    Casper.Fits (fields w a b) := by
  simp [Casper.Fits, fields, ha, hb]

private theorem fields_concat (w a b : ℕ) :
    Casper.concat (fields w a b) = dup w a b := by
  simp [Casper.concat, fields, packed, dup, pow_add]
  ring

/-- The two-field word fits its declared total width. -/
theorem packed_lt (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    packed w a b < 2^(2*w) := by
  have h : Casper.Fits [(a,w), (b,w)] := by simp [Casper.Fits, ha, hb]
  have hc := Casper.concat_lt [(a,w), (b,w)] h
  simpa [Casper.concat, packed, two_mul] using hc

/-- The four-field duplicated word fits `4*w` bits, including when `w=0`. -/
theorem dup_lt (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    dup w a b < 2^(4*w) := by
  have hc := Casper.concat_lt (fields w a b) (fields_fit w a b ha hb)
  change Casper.concat (fields w a b) < 2^(w+(w+(w+w))) at hc
  rw [fields_concat, show w+(w+(w+w)) = 4*w by omega] at hc
  exact hc

/-- Field `q` of the duplicated pair is `a` at even positions and `b` at odd positions. -/
theorem dup_slice (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w)
    (q : ℕ) (hq : q < 4) :
    dup w a b / 2^((3-q)*w) % 2^w = if q%2=0 then a else b := by
  have hf := Casper.field_concat (fields w a b) (fields_fit w a b ha hb) q
    (by simpa [fields] using hq)
  rw [← fields_concat w a b]
  interval_cases q <;> simpa [Casper.field, fields, Nat.add_assoc,
      show 3*w = w+w+w by omega, show 2*w = w+w by omega] using hf

end Casper.ComplexBits
