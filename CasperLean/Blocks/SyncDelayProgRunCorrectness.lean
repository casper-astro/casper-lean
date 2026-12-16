/- Physical finite-prefix behavior of the original programmable sync delay. -/
import CasperLean.Blocks.SyncDelayProgRunProofs
import CasperLean.Blocks.SyncDelayProgRunValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The original feedback runner implements the programmed countdown on
finite present prefixes. Programming words may vary in width and signedness. -/
theorem syncDelayProg_sem_value (w : ℕ) (hw : 0 < w)
    (ins : Array SDRStream) (fuel T : ℕ) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u ≤ T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (hd : ∀ u ≤ T, (ins[1]?.bind (·[u]?)).getD none = some (d u))
    (hbp : ∀ u ≤ T, (d u).ty.bp = 0) (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T)[0]?.bind
      (·[t]?)).getD none = some (syncTV (syncProgOutput w s d t)) := by
  rw [syncDelayProg_sem_sample w fuel T t ins ht]
  apply sdpRelTrace_value w T t hw _ _ s d _ _ hbp ht
  · intro u hu
    simpa [sdpStageSync,sdpInput,show u < T+1 by omega] using hs u hu
  · intro u hu
    simpa [sdpStageDelay,sdpInput,show u < T+1 by omega] using hd u hu

/-- Startup is low for every positive counter width, even with absent
physical inputs. The source counter initializes before consuming them. -/
theorem syncDelayProg_sem_startup (w : ℕ) (hw : 0 < w)
    (ins : Array SDRStream) (fuel T : ℕ) :
    ((Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T)[0]?.bind
      (·[0]?)).getD none = some (syncTV false) := by
  rw [syncDelayProg_sem_sample w fuel T 0 ins (by omega)]
  simpa [sdpRelTrace,sdpRelation,sdpConst_one w hw,sdpCountTrace,
    sdpCounterPrim,Prim.initState] using sdpRun_eq_one w 0

/-- The exact two physical input prefixes: sync first, programmed load second. -/
def syncDelayProgOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array SDRStream :=
  (List.range 2).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => inp (k+1) t

theorem syncDelayProgOutInputs_sample (inp : ℕ → ℕ → Option TV)
    (T k t : ℕ) (hk : k < 2) (ht : t ≤ T) :
    ((syncDelayProgOutInputs inp T)[k]?.bind (·[t]?)).getD none = inp (k+1) t := by
  simp [syncDelayProgOutInputs,hk,show t < T+1 by omega]

/-- Physical output reads precisely the two source inports and the requested
finite horizon of the same generated runner. -/
theorem syncDelayProgDrawing_out_eq_sem (w : ℕ) (inp : ℕ → ℕ → Option TV)
    (fuel t : ℕ) :
    (syncDelayProgDrawing w).out inp fuel 1 t =
      ((Netlist.sem fuel (syncDelay "sync_delay_prog" w) (syncDelayProgOutInputs inp t) t)[0]?.bind
        (·[t]?)).getD none := by
  rw [syncDelayProg_eq]
  simp [Netlist.out,Netlist.sem,syncDelayProgDrawing,syncDelayProgOutInputs]

/-- The physical returned netlist follows the programmed recurrence:
every sync reloads the decoded width-truncated load, otherwise it counts
down to zero. Its output is the pre-update test count=1. -/
theorem syncDelayProg_out_value (w : ℕ) (hw : 0 < w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (s : ℕ → Bool) (d : ℕ → TV)
    (hs : ∀ u ≤ t, inp 1 u = some (syncTV (s u)))
    (hd : ∀ u ≤ t, inp 2 u = some (d u))
    (hbp : ∀ u ≤ t, (d u).ty.bp = 0)
    (nl : Netlist SyncV) (hg : syncDelay "sync_delay_prog" w = .ok nl) :
    nl.out inp fuel 1 t = some (syncTV (syncProgOutput w s d t)) := by
  rw [syncDelayProg_eq] at hg
  cases Except.ok.inj hg
  rw [syncDelayProgDrawing_out_eq_sem]
  apply syncDelayProg_sem_value w hw _ fuel t s d _ _ hbp t (Nat.le_refl t)
  · intro u hu
    rw [syncDelayProgOutInputs_sample inp t 0 u (by omega) hu]
    exact hs u hu
  · intro u hu
    rw [syncDelayProgOutInputs_sample inp t 1 u (by omega) hu]
    exact hd u hu

/-- Physical cycle zero is low independently of the two input samples. -/
theorem syncDelayProg_out_startup (w : ℕ) (hw : 0 < w)
    (inp : ℕ → ℕ → Option TV) (fuel : ℕ)
    (nl : Netlist SyncV) (hg : syncDelay "sync_delay_prog" w = .ok nl) :
    nl.out inp fuel 1 0 = some (syncTV false) := by
  rw [syncDelayProg_eq] at hg
  cases Except.ok.inj hg
  rw [syncDelayProgDrawing_out_eq_sem]
  exact syncDelayProg_sem_startup w hw _ fuel 0

/-- An isolated sync with a positive sampled load produces exactly the
physical pulse delayed by that load; later programming changes do not reload it. -/
theorem syncDelayProg_out_impulse (w : ℕ) (hw : 0 < w)
    (inp : ℕ → ℕ → Option TV) (fuel t0 t : ℕ) (d : ℕ → TV)
    (hs : ∀ u ≤ t, inp 1 u = some (syncTV (syncImpulse t0 u)))
    (hd : ∀ u ≤ t, inp 2 u = some (d u))
    (hbp : ∀ u ≤ t, (d u).ty.bp = 0) (hload : 0 < syncProgLoad w (d t0))
    (nl : Netlist SyncV) (hg : syncDelay "sync_delay_prog" w = .ok nl) :
    nl.out inp fuel 1 t =
      some (syncTV (decide (t = t0 + syncProgLoad w (d t0)))) := by
  rw [syncDelayProg_out_value w hw inp fuel t (syncImpulse t0) d hs hd hbp nl hg,
    syncProgOutput_impulse w t0 t d hload]

/-- F7 on the actual physical output: a zero-loaded isolated pulse is lost.
There is no zero-delay bypass in the original programmable source graph. -/
theorem syncDelayProg_out_zero_defect (w : ℕ) (hw : 0 < w)
    (inp : ℕ → ℕ → Option TV) (fuel t0 t : ℕ) (d : ℕ → TV)
    (hs : ∀ u ≤ t, inp 1 u = some (syncTV (syncImpulse t0 u)))
    (hd : ∀ u ≤ t, inp 2 u = some (d u))
    (hbp : ∀ u ≤ t, (d u).ty.bp = 0) (hload : syncProgLoad w (d t0) = 0)
    (nl : Netlist SyncV) (hg : syncDelay "sync_delay_prog" w = .ok nl) :
    nl.out inp fuel 1 t = some (syncTV false) := by
  rw [syncDelayProg_out_value w hw inp fuel t (syncImpulse t0) d hs hd hbp nl hg,
    syncProgOutput_impulse_zero w t0 t d hload]

/-- An unsigned programmed load fitting the counter width gives the source's
ordinary isolated pulse timing directly on the returned physical output. -/
theorem syncDelayProg_out_impulse_unsigned (w : ℕ) (hw : 0 < w)
    (inp : ℕ → ℕ → Option TV) (fuel t0 t D vwidth : ℕ) (d : ℕ → TV)
    (hD : 0 < D) (hfit : D < 2^w) (hprogram : d t0 = ⟨{w:=vwidth},D⟩)
    (hs : ∀ u ≤ t, inp 1 u = some (syncTV (syncImpulse t0 u)))
    (hd : ∀ u ≤ t, inp 2 u = some (d u))
    (hbp : ∀ u ≤ t, (d u).ty.bp = 0)
    (nl : Netlist SyncV) (hg : syncDelay "sync_delay_prog" w = .ok nl) :
    nl.out inp fuel 1 t = some (syncTV (decide (t = t0+D))) := by
  have hload : syncProgLoad w (d t0) = D := by
    rw [hprogram,syncProgLoad_unsigned,Nat.mod_eq_of_lt hfit]
  simpa only [hload] using syncDelayProg_out_impulse w hw inp fuel t0 t d hs hd hbp
    (by omega) nl hg

end Casper.Blocks
