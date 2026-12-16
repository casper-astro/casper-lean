/- Actual source-selected reorder markers for the complex unscrambler. -/
import CasperLean.Blocks.BiplexCplxUnscramblerHardware
import CasperLean.Blocks.ReorderRunSyncSemHW
import CasperLean.Blocks.ReorderImpulseSync

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Both actual source branches refine their HW sync marker. The sync path
does not depend on the data stream or on any data-memory initialization. -/
theorem bcuReorder_sem_sync_hw (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0<p.FFTSize) (fuel : ℕ) (ins : Array BcuStream) (T : ℕ)
    (rst en : ℕ → Bool)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some (syncTV (en s)))
    (t : ℕ) (ht : t ≤ T) :
    let c := bcuReorderCfg p hn second {w:=1,bool:=true} rst en (fun _ => 0)
    ((Netlist.sem fuel (reorder (bcuReorderParams p second)) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (if second=false ∧ p.FFTSize ≤ 2 then c.o1SyncOut t else c.o2SyncOut t)) := by
  let c := bcuReorderCfg p hn second {w:=1,bool:=true} rst en (fun _ => 0)
  have hLen := bcuMap_length p second hn
  have hN : 2 ≤ (bcuMap p second).length := by
    rw [hLen]
    exact le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hpow : 2^(Nat.log2 ((bcuMap p second).length-1)+1)=(bcuMap p second).length := by
    rw [bcuMap_address_width p second hn,hLen]
  dsimp only
  by_cases h : second=false ∧ p.FFTSize ≤ 2
  · rw [ite_eq_left h]
    have ho : computeOrder ((bcuMap p second).map Int.toNat)=some 1 := by
      rw [bcuMap_computeOrder p second hn,ite_eq_left h]
    exact reorderSyncO1_sync_hw c (bcuMap p second) hLen (bcuBramMap p)
      hN hpow ho rfl fuel ins T t hs he ht
  · rw [ite_eq_right h]
    have ho : computeOrder ((bcuMap p second).map Int.toNat)=some 2 := by
      rw [bcuMap_computeOrder p second hn,ite_eq_right h]
    exact reorderSyncO2_sync_hw c (bcuMap p second) hLen (bcuBramMap p)
      hN hpow ho rfl fuel ins T t hs he ht

/-- A continuously enabled actual child emits an isolated marker at the
selected source latency plus one complete frame after its input marker. -/
theorem bcuReorder_sem_sync_impulse (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0<p.FFTSize) (fuel : ℕ) (ins : Array BcuStream) (T t0 : ℕ)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some (syncTV (decide (s=t0))))
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some (syncTV true))
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (reorder (bcuReorderParams p second)) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (decide (t=t0+2^p.FFTSize+bcuReorderValidDelay p second))) := by
  rw [bcuReorder_sem_sync_hw p second hn fuel ins T (fun s => decide (s=t0))
    (fun _ => true) hs he t ht]
  let c := bcuReorderCfg p hn second {w:=1,bool:=true}
    (fun s => decide (s=t0)) (fun _ => true) (fun _ => 0)
  change some (syncTV (if second=false ∧ p.FFTSize ≤ 2 then c.o1SyncOut t else c.o2SyncOut t))=_
  by_cases h : second=false ∧ p.FFTSize ≤ 2
  · rw [ite_eq_left h,Reorder.HW.Cfg.o1SyncOut,
      reorderImpulse_syncOut c t0 c.o1P (c.bl+c.fl) (fun _ => rfl) (fun _ => rfl)]
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.o1P,bcuReorderValidDelay,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · rw [ite_eq_right h,Reorder.HW.Cfg.o2SyncOut,
      reorderImpulse_syncOut c t0 c.o2P (c.bl+c.fl) (fun _ => rfl) (fun _ => rfl)]
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.o2P,bcuReorderValidDelay,h,Nat.add_assoc]

private theorem bcuImpulse_word_delay (t0 t : ℕ) :
    delayed 1 0 (fun s => if s=t0 then 1 else 0) t=
      if t=t0+1 then 1 else 0 := by
  by_cases ht : 1 ≤ t
  · simp only [delayed,ht,↓reduceIte]
    split_ifs <;> omega
  · simp [delayed,ht,show t≠t0+1 by omega]

/-- The real first barrel and source Constant supply the actual child inputs;
both nested reorders have their exact isolated-marker timing. -/
theorem bcurReorder_sync_impulse (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0<p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T t0 : ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (decide (s=t0))))
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurReorder p ins T second) T 0)[t]?.getD none=
      some (syncTV (decide (t=t0+1+2^p.FFTSize+bcuReorderValidDelay p second))) := by
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  apply bcuReorder_sem_sync_impulse p second hn 64 _ T (t0+1) _ _ t ht
  · intro s hst
    have h := bcurBarrel0_sync p ins T {w:=1,bool:=true}
      (fun u => if u=t0 then 1 else 0)
      (by simpa [syncTV] using hs) s hst
    simpa [bcuImpulse_word_delay,syncTV] using h
  · intro s hst
    simpa [ha,he,syncTV] using bcurEnableConst_value p ins T s hst

/-- Physical unscrambler sync, including both barrel registers and the first
reorder's selected latency. No data-path or ideal-permutation premise is used. -/
theorem biplexCplxUnscrambler_sem_sync_impulse (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T t0 : ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (decide (s=t0))))
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[2]?.bind (·[t]?)).getD none=
      some (syncTV (decide (t=t0+2^p.FFTSize+bcuReorderValidDelay p false+2))) := by
  rw [biplexCplxUnscrambler_sem_nonzero p hn]
  have hr (s : ℕ) (hst : s ≤ T) :=
    bcurReorder_sync_impulse p false hn ha he ins T t0 hs s hst
  have h : (bcurAt (bcurBarrel1 p ins T) T 0)[t]?.getD none=
      some ⟨{w:=1,bool:=true},delayed 1 0
        (fun s => if s=t0+1+2^p.FFTSize+bcuReorderValidDelay p false then 1 else 0) t⟩ :=
    bcuBarrel_run_sync p ins T _ _ _ _ _ {w:=1,bool:=true} _
      (by simpa [syncTV] using hr) t ht
  rw [bcuImpulse_word_delay] at h
  rw [show t0+1+2^p.FFTSize+bcuReorderValidDelay p false+1=
    t0+2^p.FFTSize+bcuReorderValidDelay p false+2 by omega] at h
  simpa [bcurOutputs,bcurPort,runBlockStreams,bcurAt,ha,syncTV] using h

end Casper.Blocks
