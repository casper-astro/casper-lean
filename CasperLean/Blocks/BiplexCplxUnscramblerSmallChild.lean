/- Actual order-one child data for the small complex unscrambler branch. -/
import CasperLean.Blocks.BiplexCplxUnscramblerFrameData
import CasperLean.Blocks.ReorderRunOrder1DataHW

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The small first map's generated order-one data port is its actual HW
stream, for any fixed data type and raw data bits. -/
theorem bcuReorderO1_sem_data_hw (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (hs : p.FFTSize≤2) (fuel : ℕ) (ins : Array BcuStream) (T t : ℕ)
    (ty : Ty) (rst en : ℕ → Bool) (data : ℕ → ℕ)
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some (syncTV (en s)))
    (hd : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,data s⟩) (ht : t≤T) :
    ((Netlist.sem fuel (reorder (bcuReorderParams p false)) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨ty,(bcuReorderCfg p hn false ty rst en data).o1Dout 0 t⟩ := by
  let c := bcuReorderCfg p hn false ty rst en data
  have hLen := bcuMap_length p false hn
  have hN : 2 ≤ (bcuMap p false).length := by
    rw [hLen]
    exact le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hpow : 2^(Nat.log2 ((bcuMap p false).length-1)+1)=(bcuMap p false).length := by
    rw [bcuMap_address_width p false hn,hLen]
  have horder : computeOrder ((bcuMap p false).map Int.toNat)=some 1 := by
    simp [bcuMap_computeOrder p false hn,hs]
  have h := reorderSyncO1_data_hw c (bcuMap p false) hLen hN hpow horder rfl rfl
    (bcuBramMap p) fuel ins T t ty
    (by simpa [c,bcuReorderCfg,Reorder.HW.Cfg.en,reorderBit,syncTV] using he)
    (by simpa [c,bcuReorderCfg,Reorder.HW.Cfg.din] using hd) ht
  exact h

/-- The actual parent first-reorder child refines the order-one HW data
stream, with its inputs supplied by the real first barrel and source Constant. -/
theorem bcurReorder_o1_data_hw (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (hsz : p.FFTSize≤2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T t0 : ℕ) (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (t : ℕ) (ht : t≤T) :
    (bcurAt (bcurReorder p ins T false) T 2)[t]?.getD none=
      some ⟨ty,(bcuReorderCfg p hn false ty (syncImpulse (t0+1)) (fun _ => true)
        (bcuBarrelBits p (syncImpulse t0) (fun _ => false) x y false)).o1Dout 0 t⟩ := by
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  apply bcuReorderO1_sem_data_hw p hn hsz 64 _ T t ty (syncImpulse (t0+1))
    (fun _ => true) (bcuBarrelBits p (syncImpulse t0) (fun _ => false) x y false) _ _ ht
  · intro s hst
    simpa [ha,he,syncTV] using bcurEnableConst_value p ins T s hst
  · intro s hst
    simpa using bcurBarrel0_data p hn ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      (syncImpulse t0) (fun _ => false) x y (by simpa [syncTV,syncImpulse] using hs)
      (by simp [ha]) hx hy false s hst

end Casper.Blocks
