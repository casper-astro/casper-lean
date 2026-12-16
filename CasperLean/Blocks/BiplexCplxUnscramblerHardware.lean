/- Source map permutations and the exact one-lane reorder HW configuration.
Default RAM words remain the real type-dependent initializer, including Float. -/
import CasperLean.Blocks.BiplexCplxUnscramblerReorderValues
import CasperLean.Blocks.ReorderImpulseFrame
import CasperLean.Blocks.ReorderRunOrder1DataHW

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.FFT

private def bcuAddress (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize) (second : Bool)
    (i : Fin (2^p.FFTSize)) : Fin (2^p.FFTSize) :=
  ⟨biplexReorderIndex (p.FFTSize-1) second i.val,by
    simpa [show p.FFTSize-1+1=p.FFTSize by omega] using
      biplexReorderIndex_lt (p.FFTSize-1) second i.val⟩

private theorem bcuAddress_involutive (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (second : Bool) : Function.Involutive (bcuAddress p hn second) := by
  intro i
  apply Fin.ext
  exact biplexReorderIndex_involutive (p.FFTSize-1) second i.val
    (by simp [show p.FFTSize-1+1=p.FFTSize by omega])

/-- The exact source map as a finite permutation, with inverse derived from involution. -/
def bcuPermutation (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize) (second : Bool) :
    Equiv.Perm (Fin (2^p.FFTSize)) :=
  ⟨bcuAddress p hn second,bcuAddress p hn second,
    bcuAddress_involutive p hn second,bcuAddress_involutive p hn second⟩

@[simp] theorem bcuPermutation_val (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (second : Bool) (i : Fin (2^p.FFTSize)) :
    (bcuPermutation p hn second i).val=biplexReorderIndex (p.FFTSize-1) second i.val := rfl

theorem bcuPermutation_mul_self (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (second : Bool) : bcuPermutation p hn second*bcuPermutation p hn second=1 := by
  ext i
  exact congrArg Fin.val (bcuAddress_involutive p hn second i)

/-- The HW permutation is exactly the original finite map list used by the ROM. -/
theorem bcuPermutation_source (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (second : Bool) (i : Fin (2^p.FFTSize)) :
    ((bcuMap p second).map Int.toNat).getD i.val 0=(bcuPermutation p hn second i).val := by
  simp [List.getD_eq_getElem?_getD,bcuMap_get p second i.val hn i.isLt]

/-- Source-selected HW settings. Unused in-place memories are identities;
the actual order-two data RAM retains its type-dependent default words. -/
def bcuReorderCfg (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize) (second : Bool)
    (ty : Ty) (rst en : ℕ → Bool) (data : ℕ → ℕ) : Reorder.HW.Cfg (2^p.FFTSize) 1 ℕ :=
  {v:=.stock,map:=bcuPermutation p hn second,ml:=bcuMapLatency p,bl:=p.bramLatency,
    fl:=0,rep:=0,nbits0:=true,z:=0,cr:=fun _ i => i,
    inp:=fun t => {sync:=rst t,en:=en t,din:=fun _ => data t},cm0:=id,
    ram0:=fun i => (spramDefaultInit (2^p.FFTSize) ty).getD i.val 0}

/-- The selected order-two HW map emits the preceding source frame in the
exact half-wise bit-reversal order, independently of its initial RAM contents. -/
theorem bcuReorderCfg_o2_frame (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (second : Bool) (ty : Ty) (t0 : ℕ) (data : ℕ → ℕ) (frame : ℕ)
    (j : Fin (2^p.FFTSize)) :
    let c := bcuReorderCfg p hn second ty (fun t => decide (t=t0)) (fun _ => true) data
    c.o2Dout 0 (t0+1+((frame+1)*2^p.FFTSize+j.val)+c.o2D)=
      data (t0+1+frame*2^p.FFTSize+biplexReorderIndex (p.FFTSize-1) second j.val) := by
  dsimp only
  have hN : 2 ≤ 2^p.FFTSize :=
    le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by omega) hn)
  have h := reorderImpulse_o2_frame
    (bcuReorderCfg p hn second ty (fun t => decide (t=t0)) (fun _ => true) data)
    hN (bcuPermutation p hn second) rfl (bcuPermutation_mul_self p hn second) rfl
    t0 (fun t _ => data t) rfl (fun _ _ => 0) frame j
  exact h.2 0

/-- For the actual identity-map source branch, the physical generated data
port equals the concrete preceding-frame input sample. No RAM oracle is assumed. -/
theorem bcuReorderO1_sem_frame (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (hs : p.FFTSize ≤ 2) (fuel : ℕ) (ins : Array BcuStream) (T : ℕ) (ty : Ty)
    (t0 : ℕ) (data : ℕ → ℕ)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},1⟩)
    (hd : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,data s⟩)
    (frame : ℕ) (j : Fin (2^p.FFTSize))
    (ht : t0+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p false ≤ T) :
    ((Netlist.sem fuel (reorder (bcuReorderParams p false)) ins T)[2]?.bind
      (·[t0+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p false]?)).getD none=
      some ⟨ty,data (t0+1+frame*2^p.FFTSize+j.val)⟩ := by
  let c := bcuReorderCfg p hn false ty (fun t => decide (t=t0)) (fun _ => true) data
  have hLen := bcuMap_length p false hn
  have hN : 2 ≤ (bcuMap p false).length := by
    rw [hLen]
    exact le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hpow : 2^(Nat.log2 ((bcuMap p false).length-1)+1)=(bcuMap p false).length := by
    rw [bcuMap_address_width p false hn,hLen]
  have horder : computeOrder ((bcuMap p false).map Int.toNat)=some 1 := by
    simp [bcuMap_computeOrder p false hn,hs]
  have hlat : c.o1D=bcuReorderValidDelay p false := by
    simp [c,bcuReorderCfg,Reorder.HW.Cfg.o1D,Reorder.HW.Cfg.o1P,bcuReorderValidDelay,hs]
    omega
  have hv := reorderSyncO1_data_hw c (bcuMap p false) hLen hN hpow horder rfl rfl
    (bcuBramMap p) fuel ins T
    (t0+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p false) ty
    (by simpa [c,bcuReorderCfg,Reorder.HW.Cfg.en,reorderBit] using he)
    (by simpa [c,bcuReorderCfg,Reorder.HW.Cfg.din] using hd) ht
  change ((Netlist.sem fuel (reorder (bcuReorderParams p false)) ins T)[2]?.bind
    (·[t0+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p false]?)).getD none=_ at hv
  rw [hv]
  have h := reorderImpulse_o1_frame c t0 (fun t _ => data t) rfl (fun _ _ => 0) frame j
  rw [hlat] at h
  rw [h.2 0]

end Casper.Blocks
