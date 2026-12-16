import CasperLean.Blocks.BusConvert

namespace Casper.Blocks

/-- Full-length nonempty parameter vectors require no replication. -/
theorem repTo_self (xs : List ℤ) (hn : 0 < xs.length) : repTo xs xs.length = .ok xs := by
  simp [repTo, Nat.ne_of_gt hn, Nat.div_self hn]
  rfl

/-- A parameter vector already has the requested positive component count. -/
theorem repTo_of_length (xs : List ℤ) (n : ℕ) (hn : 0 < n) (h : xs.length = n) :
    repTo xs n = .ok xs := by
  simpa [h] using repTo_self xs (by omega)

/-- Scalars are broadcast to every component. -/
theorem repTo_singleton (x : ℤ) (n : ℕ) : repTo [x] n = .ok (List.replicate n x) := by
  simp [repTo, Nat.mod_one]
  rfl

/-- Any positive number of identical length entries gives that component count. -/
theorem compCount_repeat (n k : ℕ) (hk : 0 < k) (what : String) :
    compCount (List.replicate k n) what = .ok n := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  simp [compCount, List.replicate_succ, List.eraseDups_cons]
  rfl

/-- Common explicit-vector input parameter counts. -/
theorem compCount_three (n : ℕ) (what : String) : compCount [n,n,n] what = .ok n := by
  simpa using compCount_repeat n 3 (by omega) what

theorem compCount_four (n : ℕ) (what : String) : compCount [n,n,n,n] what = .ok n := by
  simpa using compCount_repeat n 4 (by omega) what

theorem compCount_five (n : ℕ) (what : String) : compCount [n,n,n,n,n] what = .ok n := by
  simpa using compCount_repeat n 5 (by omega) what

/-- Explicit arithmetic lane vectors, optionally expanded into real/imaginary pairs. -/
def busParamExpand (cmplx : Bool) (xs : List ℤ) : List ℤ :=
  if cmplx then dup xs else xs

@[simp] theorem busParamExpand_false (xs : List ℤ) : busParamExpand false xs = xs := rfl
@[simp] theorem busParamExpand_true (xs : List ℤ) : busParamExpand true xs = dup xs := rfl

end Casper.Blocks
