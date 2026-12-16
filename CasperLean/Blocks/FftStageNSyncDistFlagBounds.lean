/- Bounds of the actual word-wise stage flag merge, for chaining stages. -/
import CasperLean.Blocks.FftStageNSyncDistFlags

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The source Logical block discards all input bits beyond its packed width. -/
theorem fsdFlagOr_lt (w x y : ℕ) : fsdFlagOr w x y<2^w := by
  induction w with
  | zero => simp [fsdFlagOr]
  | succ w ih =>
    have he : fsdFlagOr (w+1) x y=fsdFlagOr w x y+
        if x/2^w%2=1 ∨ y/2^w%2=1 then 2^w else 0 := by
      simp [fsdFlagOr,List.range_succ,List.foldl_append]
    rw [he,pow_succ]
    split <;> omega

/-- Even unrestricted incoming raw flag words yield a fitted registered flag bus. -/
theorem fsdFlagOr_delayed_lt (w L : ℕ) (x y : ℕ → ℕ) (t : ℕ) :
    delayed L 0 (fun s => fsdFlagOr w (x s) (y s)) t<2^w := by
  apply fsdDelayed_fit L w t t _ (by omega)
  intro s _
  exact fsdFlagOr_lt w (x s) (y s)

/-- The final flag accumulator always starts with a zero output word. -/
theorem fsdFlagOr_startup (w : ℕ) (x y : ℕ → ℕ) :
    delayed 1 0 (fun s => fsdFlagOr w (x s) (y s)) 0=0 := by
  simp [delayed]

end Casper.Blocks
