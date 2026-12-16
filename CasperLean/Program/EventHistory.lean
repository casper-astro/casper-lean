import CasperLean.Blocks.DelayBramEnabledValueProofs

namespace Casper.Program
open Casper.Blocks Casper.HW

/-- Input clock identities, newest first, at the start of clock t. A low
enable consumes neither an event nor an index. -/
def accepted (en : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | t+1 => if en t then t :: accepted en t else accepted en t

theorem accepted_count (en : ℕ → Bool) (t : ℕ) : (accepted en t).length = enabledCount en t := by
  induction t with
  | zero => rfl
  | succ t ih => cases h : en t <;> simp [accepted,enabledCount,h,ih]

theorem pipeline_history (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) :
    enabledPipeline (L+1) x en t = (((accepted en t)[L]?).map x).getD 0 := by
  induction t generalizing L with
  | zero => simp [accepted,enabledPipeline_initial]
  | succ t ih =>
    rw [enabledPipeline_succ_time]
    cases h : en t with
    | false => simp [accepted,h,ih]
    | true =>
      cases L with
      | zero => simp [accepted,h,enabledPipeline]
      | succ l => simp [accepted,h,ih]

/-- Under the external uninitialized-memory contract the physical statement
begins when five events have been admitted; that event's clock is the input ID. -/
theorem delay5_identity (x : ℕ → ℕ) (en : ℕ → Bool) (t s : ℕ)
    (which : (accepted en t)[4]?=some s) : enabledPipeline 5 x en t=x s := by
  rw [show 5=4+1 by decide,pipeline_history,which];rfl

end Casper.Program
