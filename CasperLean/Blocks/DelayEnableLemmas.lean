/- Enable-count startup laws for the exact shared-enable register chain. -/
import CasperLean.Blocks.DelayEnableProofs

namespace Casper.Blocks

/-- Number of enabled transitions before cycle `t`. -/
def enabledCount (en : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => enabledCount en t + if en t then 1 else 0

theorem enabledCount_le_time (en : ℕ → Bool) (t : ℕ) : enabledCount en t ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [enabledCount]
    cases en t <;> simp <;> omega

/-- Before `L` enabled transitions, the entire delay chain still outputs zero. -/
theorem enabledPipeline_startup_count (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool)
    (t : ℕ) (ht : enabledCount en t < L) : enabledPipeline L x en t = 0 := by
  induction t generalizing L with
  | zero => exact enabledPipeline_initial L x en ht
  | succ t ih =>
    cases L with
    | zero => omega
    | succ L =>
      rw [enabledPipeline_succ_time]
      cases he : en t
      · simp only [enabledCount,he,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at ht
        simpa [he] using ih (L+1) ht
      · simp only [enabledCount,he,↓reduceIte] at ht
        simpa [he] using ih L (by omega)

/-- In particular the first `L` clock cycles are zero; stalls may extend startup. -/
theorem enabledPipeline_startup (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool)
    (t : ℕ) (ht : t < L) : enabledPipeline L x en t = 0 :=
  enabledPipeline_startup_count L x en t (lt_of_le_of_lt (enabledCount_le_time en t) ht)

end Casper.Blocks
