/- The literal source current-map image and its finite hardware-model meaning. -/
import CasperLean.Blocks.Reorder
import CasperLean.Reorder.HW.Cfg

namespace Casper.Blocks
open Casper.HW

@[simp] theorem reorderCm0_length (N : ℕ) : (reorderCm0 N).length = N := by
  simp [reorderCm0]

/-- Each source image entry is the saturated address, before any RAM write. -/
theorem reorderCm0_get (N i : ℕ) (hi : i < N) :
    (reorderCm0 N)[i]'(by simpa using hi) = min i (N / 2 - 1) := by
  simp [reorderCm0]

theorem reorderCm0_getD (N i : ℕ) (hi : i < N) :
    (reorderCm0 N).getD i 0 = min i (N / 2 - 1) := by
  simp [List.getD, List.getElem?_eq_getElem (show i < (reorderCm0 N).length by simpa using hi),
    reorderCm0_get N i hi]

/-- The exact list used by the transcribed RAM agrees with the existing
finite-address model; no identity-map replacement is involved. -/
theorem reorderCm0_genCm0 (N : ℕ) [NeZero N] (i : Fin N) :
    (reorderCm0 N).getD i.val 0 = (Reorder.HW.genCm0 N i).val := by
  rw [reorderCm0_getD N i.val i.isLt]
  rfl

/-- Every initialized source word fits the address space, including the
saturated upper half. -/
theorem reorderCm0_getD_lt (N i : ℕ) (hi : i < N) :
    (reorderCm0 N).getD i 0 < N := by
  rw [reorderCm0_getD N i hi]
  exact lt_of_le_of_lt (Nat.min_le_left _ _) hi

/-- The top two distinct addresses contain the same source initialization
word. This image is not a permutation when the depth is at least four. -/
theorem reorderCm0_top_collision (N : ℕ) (hN : 4 ≤ N) :
    N - 1 ≠ N - 2 ∧
      (reorderCm0 N).getD (N-1) 0 = (reorderCm0 N).getD (N-2) 0 := by
  constructor
  · omega
  · rw [reorderCm0_getD N (N-1) (by omega), reorderCm0_getD N (N-2) (by omega)]
    omega

/-- The actual source initializer differs from the identity address image. -/
theorem reorderCm0_not_identity (N : ℕ) (hN : 4 ≤ N) :
    (reorderCm0 N).getD (N-1) 0 ≠ N-1 := by
  rw [reorderCm0_getD N (N-1) (by omega)]
  omega

end Casper.Blocks
