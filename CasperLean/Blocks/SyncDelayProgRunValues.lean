/- Finite-prefix interpretation of the real programmable feedback trace. -/
import CasperLean.Blocks.SyncDelayProgRunArithmetic
import CasperLean.Blocks.SyncDelayProgRunTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem sdpConst_zero (w : ℕ) : sdpConst w 3 = some ⟨{w:=w},0⟩ := by
  simpa [sdpConst,sdpPrims] using sdpRun_const_zero w

theorem sdpConst_one (w : ℕ) (hw : 0 < w) : sdpConst w 2 = some ⟨{w:=w},1⟩ := by
  simpa [sdpConst,sdpPrims] using sdpRun_const_one w hw

/-- The actual feedback comparator sees the current counter, then ORs its
nonzero test with the real sync input. -/
theorem sdpFeedbackLogical_value (w c : ℕ) (b : Bool) :
    sdpFeedbackLogical w (some (syncTV b)) (some ⟨{w:=w},c⟩) =
      some (syncTV (b || decide (c≠0))) := by
  have hr : sdpRelation "a!=b" (some ⟨{w:=w},c⟩) (sdpConst w 3) =
      some (syncTV (decide (c≠0))) := by
    simpa [sdpRelation,sdpConst_zero] using sdpRun_ne_zero w c
  simp only [sdpFeedbackLogical,hr]
  simpa using sdpRun_or c b

/-- Actual pre-update state on finite present prefixes. Program values may
change type and signedness at each cycle; only their binary point is zero. -/
theorem sdpCountTrace_value (w T : ℕ) (hw : 0 < w)
    (x d : ℕ → Option TV) (s : ℕ → Bool) (v : ℕ → TV)
    (hx : ∀ u ≤ T, x u = some (syncTV (s u)))
    (hd : ∀ u ≤ T, d u = some (v u))
    (hbp : ∀ u ≤ T, (v u).ty.bp = 0) :
    ∀ t ≤ T, sdpCountTrace w x d t = some ⟨{w:=w},syncProgCount w s v t⟩ := by
  intro t ht
  induction t with
  | zero => simp [sdpCountTrace,sdpCounterPrim,Prim.initState,syncProgCount]
  | succ t ih =>
    have ht0 : t ≤ T := by omega
    simp only [sdpCountTrace,ih ht0,hx t ht0,hd t ht0,sdpFeedbackLogical_value]
    simpa [sdpCounterPrim,syncProgCount,ne_eq,decide_not] using
      syncDelayProg_counter_step w (syncProgCount w s v t) hw (syncProgCount_lt w s v t)
        (s t) (v t) (hbp t ht0)

/-- The output comparator reports precisely whether the current count is one. -/
theorem sdpRelTrace_value (w T t : ℕ) (hw : 0 < w)
    (x d : ℕ → Option TV) (s : ℕ → Bool) (v : ℕ → TV)
    (hx : ∀ u ≤ T, x u = some (syncTV (s u)))
    (hd : ∀ u ≤ T, d u = some (v u))
    (hbp : ∀ u ≤ T, (v u).ty.bp = 0) (ht : t ≤ T) :
    sdpRelTrace w x d t = some (syncTV (syncProgOutput w s v t)) := by
  simpa [sdpRelTrace,sdpRelation,sdpConst_one w hw,
    sdpCountTrace_value w T hw x d s v hx hd hbp t ht,syncProgOutput] using
    sdpRun_eq_one w (syncProgCount w s v t)

/-- The current source feedback-enable value, including sync reloads while
a prior countdown is in progress. -/
theorem sdpLogicalTrace_value (w T t : ℕ) (hw : 0 < w)
    (x d : ℕ → Option TV) (s : ℕ → Bool) (v : ℕ → TV)
    (hx : ∀ u ≤ T, x u = some (syncTV (s u)))
    (hd : ∀ u ≤ T, d u = some (v u))
    (hbp : ∀ u ≤ T, (v u).ty.bp = 0) (ht : t ≤ T) :
    sdpLogicalTrace w x d t =
      some (syncTV (s t || decide (syncProgCount w s v t ≠ 0))) := by
  simp [sdpLogicalTrace,hx t ht,sdpCountTrace_value w T hw x d s v hx hd hbp t ht,
    sdpFeedbackLogical_value]

end Casper.Blocks
