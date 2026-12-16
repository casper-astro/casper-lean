import CasperLean.Blocks.ReorderRunOrder1Write
import CasperLean.Blocks.CountLimitedEnabledProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

theorem reorderO1Ctr_count {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ) (t : ℕ) :
    (c.o1Ctr t).val = enabledCount c.o1We t % N := by
  induction t with
  | zero => simp [Reorder.HW.Cfg.o1Ctr,enabledCount]
  | succ t ih =>
    rw [Reorder.HW.Cfg.o1Ctr,enabledCount]
    cases he : c.o1We t
    · simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      exact ih
    · simp only [↓reduceIte]
      rw [Reorder.incr_val,ih]
      have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
      have hmod : (enabledCount c.o1We t + 1)%N =
          (enabledCount c.o1We t%N+1)%N := (Nat.mod_add_mod _ _ _).symm
      rw [hmod]
      by_cases hlt : enabledCount c.o1We t%N+1<N
      · simp [hlt,Nat.mod_eq_of_lt hlt]
      · have heq : enabledCount c.o1We t%N+1=N := by
          have hb := Nat.mod_lt (enabledCount c.o1We t) hN
          omega
        simp [heq]

theorem reorderO1HelperCounter_value {N : ℕ} [NeZero N]
    (c : Reorder.HW.Cfg N 1 ℕ) (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hrep : c.rep=0)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},reorderBit (c.en s)⟩) (ht : t≤T) :
    ((countLimitedSem (max 1 (Nat.log2 (map.length-1)+1)) (map.length-1) true
      #[reorderO1WriteStream c.ml ins T] T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=max 1 (Nat.log2 (map.length-1)+1)},(c.o1Ctr t).val⟩ := by
  let w := max 1 (Nat.log2 (map.length-1)+1)
  have hfit : map.length-1<2^w := by
    have hp : Nat.log2 (map.length-1)+1 ≤ w := Nat.le_max_right _ _
    have hle : 2^(Nat.log2 (map.length-1)+1) ≤ 2^w :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hp
    rw [hpow] at hle
    have hpos : 0 < map.length := by rw [← hpow]; positivity
    omega
  have he (s : ℕ) (hs : s≤T) :
      (#[reorderO1WriteStream c.ml ins T][0]?.bind (·[s]?)).getD none=
        some ⟨{w:=1,bool:=true},if c.o1We s then 1 else 0⟩ := by
    have hwe : c.o1We s=Reorder.HW.dly (c.ml+2) false c.en s := by
      rw [c.o1We_eq]
      simp [Reorder.HW.Cfg.o1P,hrep,show 2+c.ml=c.ml+2 by omega]
    simpa [reorderRunAt,reorderBit,hwe] using
      reorderO1WriteStream_value c.ml ins T c.en hx s hs
  have hv := countLimitedSem_enabled_value w (map.length-1) T t hfit
    #[reorderO1WriteStream c.ml ins T] c.o1We he ht
  have hmod : map.length-1+1=N := by
    have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
    omega
  rw [hmod] at hv
  rw [reorderO1Ctr_count c t]
  simpa [w] using hv

end Casper.Blocks
