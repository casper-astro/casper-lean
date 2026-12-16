/-
  Packing and splitting laws for arbitrary bus widths. This is the mathematical
  layer used to compose proofs about generated bus_create and bus_expand drawings.
-/
import CasperLean.Core.Bits

namespace Casper

/-- All fields in MSB-first order, with their declared widths. -/
def busFields (ws : List ℕ) (x : ℕ) : List (ℕ × ℕ) :=
  ws.mapIdx fun i w => (field ws x i, w)

@[simp] theorem busFields_nil (x : ℕ) : busFields [] x = [] := rfl

@[simp] theorem busFields_cons (w : ℕ) (ws : List ℕ) (x : ℕ) :
    busFields (w :: ws) x = (x / 2 ^ ws.sum % 2 ^ w, w) :: busFields ws x := by
  simp [busFields, List.mapIdx_cons, field]

@[simp] theorem busFields_widths (ws : List ℕ) (x : ℕ) :
    (busFields ws x).map Prod.snd = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih]

/-- Splitting produces legal field values even if the supplied raw word is oversized. -/
theorem busFields_fits (ws : List ℕ) (x : ℕ) : Fits (busFields ws x) := by
  induction ws with
  | nil => simp [Fits]
  | cons w ws ih =>
    intro p hp
    simp only [busFields_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Nat.mod_lt _ (by positivity)
    · exact ih p hp

/-- Splitting and repacking keeps exactly the low `sum widths` bits, for all width
lists (including empty lists and zero-width fields) and all raw words. -/
theorem concat_busFields (ws : List ℕ) (x : ℕ) :
    concat (busFields ws x) = x % 2 ^ ws.sum := by
  induction ws with
  | nil => simp [concat, Nat.mod_one]
  | cons w ws ih =>
    simp only [busFields_cons, concat, busFields_widths, ih, List.sum_cons, pow_add]
    rw [Nat.mul_comm (2 ^ w) (2 ^ ws.sum), Nat.mod_mul]
    ring

/-- A word fitting the total width is recovered exactly after splitting and packing. -/
theorem concat_busFields_of_lt (ws : List ℕ) (x : ℕ) (hx : x < 2 ^ ws.sum) :
    concat (busFields ws x) = x := by
  rw [concat_busFields, Nat.mod_eq_of_lt hx]

/-- Reading all fields of a fitted concatenation recovers the original field list. -/
theorem busFields_concat (l : List (ℕ × ℕ)) (h : Fits l) :
    busFields (l.map Prod.snd) (concat l) = l := by
  apply List.ext_getElem
  · simp [busFields]
  · intro i hleft hright
    simp only [busFields, List.getElem_mapIdx, List.getElem_map]
    exact Prod.ext (field_concat l h i hright) rfl

end Casper
