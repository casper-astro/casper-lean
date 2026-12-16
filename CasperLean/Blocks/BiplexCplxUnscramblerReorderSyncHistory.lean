/- Recovery of real reorder sync counters from a late isolated marker. -/
import CasperLean.Blocks.BiplexCplxUnscramblerSyncValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The genuine sync-delay counter reloads at the later marker. Earlier sync
pulses and counter state are erased on the following clock. -/
theorem reorderSync_cc_history {N ni : ℕ} [NeZero N] {α : Type}
    (c : Reorder.HW.Cfg N ni α) (marker Pd T k : ℕ)
    (hs : ∀ s, marker ≤ s → s ≤ T → c.sync s = decide (s = marker))
    (he : ∀ s, marker ≤ s → s ≤ T → c.en s = true)
    (ht : marker+1+k≤T) :
    c.cc Pd (marker+1+k)=N-k := by
  induction k with
  | zero =>
      rw [show marker+1+0=marker+1 by omega,c.cc_succ,hs marker (by omega) (by omega)]
      simp
  | succ k ih =>
      have hi := ih (by omega)
      rw [show marker+1+(k+1)=(marker+1+k)+1 by omega,c.cc_succ,
        hs (marker+1+k) (by omega) (by omega),
        he (marker+1+k) (by omega) (by omega)]
      have hneq : marker+1+k ≠ marker := by omega
      simp only [hneq, decide_false, Bool.false_eq_true, Bool.and_true,hi]
      by_cases hk : N-k=0 <;> simp [hk] <;> omega

/-- From the actual output marker onward, the source sync-delay path agrees
with one isolated marker, with its exact pre-delay and output register latency. -/
theorem reorderSyncOut_history {N ni : ℕ} [NeZero N] {α : Type}
    (c : Reorder.HW.Cfg N ni α) (marker Pd L2 T t : ℕ)
    (hs : ∀ s, marker ≤ s → s ≤ T → c.sync s = decide (s = marker))
    (he : ∀ s, marker ≤ s → s ≤ T → c.en s = true)
    (hm : marker+N+Pd+L2≤t) (ht : t≤T) :
    c.syncOut Pd L2 t=decide (t=marker+N+Pd+L2) := by
  have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  let k := t-(marker+1+Pd+L2)
  have hk : marker+1+k≤T := by dsimp [k]; omega
  have heq : t=marker+1+k+(Pd+L2) := by dsimp [k]; omega
  conv_lhs => rw [heq,c.syncOut_at Pd L2 (marker+1+k),
    reorderSync_cc_history c marker Pd T k hs he hk]
  simp only [decide_eq_decide]
  omega

private theorem bcurDelayedReset_history (rst : ℕ → Bool) (marker T s : ℕ)
    (hr : ∀ u, marker ≤ u → u ≤ T → rst u = syncImpulse marker u)
    (hm : marker + 1 ≤ s) (ht : s ≤ T) :
    delayed 1 false rst s=syncImpulse (marker+1) s := by
  have hu := hr (s-1) (by omega) (by omega)
  have heq : (s-1=marker) ↔ (s=marker+1) := by omega
  simp only [delayed,show 1 ≤ s by omega,↓reduceIte]
  rw [hu]
  simp [syncImpulse,heq]

/-- The first real reorder emits the late isolated sync marker after its
actual map, pipeline and frame latencies. Its input may have arbitrary earlier
Boolean sync pulses; only the shared marker and later reset/enable matter. -/
theorem bcurReorder0_sync_history (p : BiplexCplxUnscramblerP)
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T marker t : ℕ) (rst : ℕ → Bool)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s = syncImpulse marker s)
    (hm : marker+1+2^p.FFTSize+bcuReorderValidDelay p false≤t) (ht : t≤T) :
    (bcurAt (bcurReorder p ins T false) T 0)[t]?.getD none=
      some (syncTV (syncImpulse (marker+1+2^p.FFTSize+
        bcuReorderValidDelay p false) t)) := by
  let rst1 := delayed 1 false rst
  let c := bcuReorderCfg p (by omega : 0<p.FFTSize) false {w:=1,bool:=true}
    rst1 (fun _=>true) (fun _=>0)
  have hsync : ∀ s≤T,
      (bcurAt (bcurBarrel0 p ins T) T 0)[s]?.getD none=some (syncTV (rst1 s)) := by
    intro s hst
    have h := bcurBarrel0_sync p ins T {w:=1,bool:=true}
      (fun u => if rst u then 1 else 0) (by simpa [syncTV] using hs) s hst
    by_cases hdelay : 1 ≤ s <;> simpa [rst1,syncTV,delayed,hdelay] using h
  have hen : ∀ s≤T,
      (bcurAt (bcurEnableConst p ins T) T 0)[s]?.getD none=some (syncTV true) := by
    intro s hst
    simpa [he,syncTV] using bcurEnableConst_value p ins T s hst
  have hlate : ∀ s, marker + 1 ≤ s → s ≤ T → c.sync s = decide (s = marker + 1) := by
    intro s hm' hs'
    simpa [c,Reorder.HW.Cfg.sync,bcuReorderCfg,rst1,syncImpulse] using
      bcurDelayedReset_history rst marker T s hr hm' hs'
  have hena : ∀ s, marker + 1 ≤ s → s ≤ T → c.en s = true := by
    intro s _ _
    rfl
  have hmarker : c.o2SyncOut t=syncImpulse
      (marker+1+2^p.FFTSize+bcuReorderValidDelay p false) t := by
    have hdelay := bcuReorderValidDelay_large p hn false
    have hPd : c.o2P=bcuMapLatency p+1 := by simp [c,bcuReorderCfg,Reorder.HW.Cfg.o2P]
    have hL : c.bl+c.fl=p.bramLatency := by simp [c,bcuReorderCfg]
    have hcut : marker+1+2^p.FFTSize+c.o2P+(c.bl+c.fl)≤t := by
      rw [hPd,hL]
      rw [hdelay] at hm
      omega
    have hc := reorderSyncOut_history c (marker+1) c.o2P (c.bl+c.fl) T t
      hlate hena hcut ht
    have heq : marker+1+2^p.FFTSize+c.o2P+(c.bl+c.fl)=
        marker+1+2^p.FFTSize+bcuReorderValidDelay p false := by
      rw [hPd,hL,hdelay]
      omega
    rw [heq] at hc
    simpa only [Reorder.HW.Cfg.o2SyncOut,syncImpulse] using hc
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  let childIns : Array BcuStream := #[bcurAt (bcurBarrel0 p ins T) T 0,
    bcurAt (bcurEnableConst p ins T) T 0,bcurAt (bcurBarrel0 p ins T) T 1]
  have h := bcuReorder_sem_sync_hw p false (by omega : 0<p.FFTSize) 64 childIns T rst1
    (fun _=>true) (by simpa [childIns] using hsync) (by simpa [childIns] using hen) t ht
  have hsmall : ¬p.FFTSize≤2 := by omega
  simpa [ha,childIns,c,hsmall,hmarker] using h

/-- The actual first-reorder output control as a Boolean function, including
all earlier startup samples. Its definition uses the real selected HW path. -/
def bcurReorder0Sync (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (rst : ℕ → Bool) : ℕ → Bool :=
  (bcuReorderCfg p hn false {w:=1,bool:=true} (delayed 1 false rst)
    (fun _=>true) (fun _=>0)).o2SyncOut

/-- The original nested first-reorder runner emits this Boolean sync on every
finite-prefix cycle, with its one-bit Boolean tag and arbitrary early values. -/
theorem bcurReorder0_sync_value (p : BiplexCplxUnscramblerP)
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T t : ℕ) (rst : ℕ → Bool)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (ht : t≤T) :
    (bcurAt (bcurReorder p ins T false) T 0)[t]?.getD none=
      some (syncTV (bcurReorder0Sync p (by omega) rst t)) := by
  let rst1 := delayed 1 false rst
  have hsync : ∀ s≤T,
      (bcurAt (bcurBarrel0 p ins T) T 0)[s]?.getD none=some (syncTV (rst1 s)) := by
    intro s hst
    have h := bcurBarrel0_sync p ins T {w:=1,bool:=true}
      (fun u => if rst u then 1 else 0) (by simpa [syncTV] using hs) s hst
    by_cases hdelay : 1 ≤ s <;> simpa [rst1,syncTV,delayed,hdelay] using h
  have hen : ∀ s≤T,
      (bcurAt (bcurEnableConst p ins T) T 0)[s]?.getD none=some (syncTV true) := by
    intro s hst
    simpa [he,syncTV] using bcurEnableConst_value p ins T s hst
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  let childIns : Array BcuStream := #[bcurAt (bcurBarrel0 p ins T) T 0,
    bcurAt (bcurEnableConst p ins T) T 0,bcurAt (bcurBarrel0 p ins T) T 1]
  have h := bcuReorder_sem_sync_hw p false (by omega : 0<p.FFTSize) 64 childIns T rst1
    (fun _=>true) (by simpa [childIns] using hsync) (by simpa [childIns] using hen) t ht
  have hsmall : ¬p.FFTSize≤2 := by omega
  simpa [ha,childIns,rst1,hsmall,bcurReorder0Sync] using h

/-- The all-cycle physical Boolean sync function becomes the genuine isolated
output marker after the full first-reorder sync path. -/
theorem bcurReorder0Sync_history (p : BiplexCplxUnscramblerP)
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T marker t : ℕ) (rst : ℕ → Bool)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s = syncImpulse marker s)
    (hm : marker+1+2^p.FFTSize+bcuReorderValidDelay p false≤t) (ht : t≤T) :
    bcurReorder0Sync p (by omega) rst t=
      syncImpulse (marker+1+2^p.FFTSize+bcuReorderValidDelay p false) t := by
  have hv := bcurReorder0_sync_value p hn ha he ins T t rst hs ht
  have hh := bcurReorder0_sync_history p hn ha he ins T marker t rst hs hr hm ht
  rw [hv] at hh
  have heq := Option.some.inj hh
  cases hleft : bcurReorder0Sync p (by omega) rst t <;>
    cases hright : syncImpulse (marker+1+2^p.FFTSize+bcuReorderValidDelay p false) t <;>
    simp_all [syncTV]

end Casper.Blocks
