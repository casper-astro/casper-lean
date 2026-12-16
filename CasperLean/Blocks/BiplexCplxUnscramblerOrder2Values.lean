/- Actual order-two children of the complex unscrambler, including startup. -/
import CasperLean.Blocks.BiplexCplxUnscramblerFrameData
import CasperLean.Blocks.ReorderRunOrder2DataHW

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The actual source-selected order-two graph has the canonical HW data
stream, preserving the real type-dependent RAM initializer. -/
theorem bcuReorderO2_sem_data_hw (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0<p.FFTSize) (ho : ¬(second=false ∧ p.FFTSize ≤ 2))
    (fuel : ℕ) (ins : Array BcuStream) (T : ℕ) (ty : Ty)
    (rst en : ℕ → Bool) (data : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some (syncTV (en s)))
    (hd : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,data s⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (reorder (bcuReorderParams p second)) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨ty,(bcuReorderCfg p hn second ty rst en data).o2Dout 0 t⟩ := by
  let c := bcuReorderCfg p hn second ty rst en data
  have hLen := bcuMap_length p second hn
  have hN : 2 ≤ (bcuMap p second).length := by
    rw [hLen]
    exact le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hpow : 2^(Nat.log2 ((bcuMap p second).length-1)+1)=(bcuMap p second).length := by
    rw [bcuMap_address_width p second hn,hLen]
  have horder : computeOrder ((bcuMap p second).map Int.toNat)=some 2 := by
    rw [bcuMap_computeOrder p second hn,ite_eq_right ho]
  have hmap : RdoMapMatches c (bcuMap p second) := by
    intro i
    exact bcuPermutation_source p hn second i
  exact reorderSyncO2_data_hw c (bcuMap p second) hLen hN hpow horder rfl hmap
    rfl rfl rfl (bcuMapLatency p) p.bramLatency 0 rfl rfl rfl (bcuBramMap p) fuel ins T t ty
    (fun _ => rfl) hs he hd ht

private theorem impulse_delay_word (t0 t : ℕ) :
    delayed 1 0 (fun u => if syncImpulse t0 u then 1 else 0) t=
      if syncImpulse (t0+1) t then 1 else 0 := by
  by_cases ht : 1 ≤ t
  · simp [delayed,ht,syncImpulse,show (t-1=t0) ↔ t=t0+1 by omega]
  · simp [delayed,ht,syncImpulse,show t≠t0+1 by omega]

/-- Actual parent input prefixes determine both first-barrel data and the
source child sync/enable. No child-output equality is assumed. -/
theorem bcurReorder_o2_data_hw (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0<p.FFTSize) (ho : ¬(second=false ∧ p.FFTSize ≤ 2))
    (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T t0 : ℕ) (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurReorder p ins T second) T 2)[t]?.getD none=
      some ⟨ty,bcuFrameReorder p hn second ty t0 x y t⟩ := by
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  apply bcuReorderO2_sem_data_hw p second hn ho 64 _ T ty
    (syncImpulse (t0+1)) (fun _ => true)
    (bcuBarrelBits p (syncImpulse t0) (fun _ => false) x y second) _ _ _ t ht
  · intro s hst
    have h := bcurBarrel0_sync p ins T {w:=1,bool:=true}
      (fun u => if syncImpulse t0 u then 1 else 0) hs s hst
    rw [impulse_delay_word] at h
    exact h
  · intro s hst
    simpa [ha,he,syncTV] using bcurEnableConst_value p ins T s hst
  · intro s hst
    exact bcurBarrel0_data p hn ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      (syncImpulse t0) (fun _ => false) x y hs (by simp [ha]) hx hy second s hst

end Casper.Blocks
