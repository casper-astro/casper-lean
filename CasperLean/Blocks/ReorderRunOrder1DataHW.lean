import CasperLean.Blocks.ReorderRunOrder1MemoryCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def rdmWidth (N : ℕ) : ℕ := max 1 (Nat.log2 (N-1)+1)
private def rdmCount (N ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  (countLimitedSem (rdmWidth N) (N-1) true #[reorderO1WriteStream ml ins T] T)[0]?.getD
    (Array.replicate (T+1) none)
private def rdmInputs (N ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  #[rdmCount N ml ins T,reorderO1DataDelayStream ml ins T,reorderO1WriteStream ml ins T]

private theorem rdmCount_value {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hrep : c.rep=0)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},reorderBit (c.en s)⟩) (ht : t≤T) :
    spramInput (rdmInputs N c.ml ins T) 0 t=
      some ⟨{w:=rdmWidth N},(c.o1Ctr t).val⟩ := by
  have h := reorderO1HelperCounter_value c map hLen hpow hrep ins T t he ht
  simpa [spramInput_eq_sample,rdmInputs,rdmCount,rdmWidth,hLen,run_sample_default] using h

private theorem rdmData_value {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (hrep : c.rep=0) (hz : c.z=0)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty)
    (hd : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=
      some ⟨ty,c.din 0 s⟩) (ht : t≤T) :
    spramInput (rdmInputs N c.ml ins T) 1 t=some ⟨ty,c.o1Din 0 t⟩ := by
  have h := reorderO1_data_delay_value c.ml ins T ty (c.din 0) hd t ht
  have heq : c.o1Din 0 t=delayed (c.ml+2) 0 (c.din 0) t := by
    simp [Reorder.HW.Cfg.o1Din,Reorder.HW.Cfg.o1P,hrep,hz,
      Reorder.HW.dly,delayed,show 2+c.ml=c.ml+2 by omega]
  simpa [spramInput_eq_sample,rdmInputs,heq,reorderRunAt] using h

private theorem rdmWrite_value {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (hrep : c.rep=0) (ins : Array (Array (Option TV))) (T t : ℕ)
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},reorderBit (c.en s)⟩) (ht : t≤T) :
    spramInput (rdmInputs N c.ml ins T) 2 t=
      some ⟨{w:=1,bool:=true},reorderBit (c.o1We t)⟩ := by
  have hwe : c.o1We t=Reorder.HW.dly (c.ml+2) false c.en t := by
    rw [c.o1We_eq]
    simp [Reorder.HW.Cfg.o1P,hrep,show 2+c.ml=c.ml+2 by omega]
  have h := reorderO1WriteStream_value c.ml ins T c.en he t ht
  simpa [spramInput_eq_sample,rdmInputs,reorderRunAt,hwe] using h

theorem reorderSyncO1_data_hw {N : ℕ} [NeZero N]
    (c : Reorder.HW.Cfg N 1 ℕ) (map : List ℤ) (hLen : map.length=N)
    (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some 1)
    (hrep : c.rep=0) (hz : c.z=0)
    (bramMap : Bool) (fuel : ℕ) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ty : Ty)
    (he : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},reorderBit (c.en s)⟩)
    (hd : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=
      some ⟨ty,c.din 0 s⟩) (ht : t≤T) :
    (((Netlist.sem fuel (reorder (reorderSyncParams map c.ml c.bl c.fl bramMap)) ins T)[2]?).bind
      (·[t]?)).getD none = some ⟨ty,c.o1Dout 0 t⟩ := by
  rw [reorderSyncO1_sem_data_helper map c.ml c.bl c.fl bramMap hN hpow horder]
  have hr := spramSem_hw (N:=N) (rdmInputs N c.ml ins T) T (c.bl+c.fl) t ty
    {w:=rdmWidth N} {w:=1,bool:=true} c.o1Ctr (c.o1Din 0) c.o1We
    (fun s hs => rdmCount_value c map hLen hpow hrep ins T s he hs)
    (fun s hs => rdmData_value c hrep hz ins T s ty hd hs)
    (fun s hs => rdmWrite_value c hrep ins T s he hs) ht
  have hhelper : delayBramEnPlusSem map.length (c.bl+c.fl)
      #[reorderO1DataDelayStream c.ml ins T,reorderO1WriteStream c.ml ins T] T =
      spramSem N (c.bl+c.fl) false (rdmInputs N c.ml ins T) T := by
    simp [delayBramEnPlusSem,rdmInputs,rdmCount,rdmWidth,hLen]
    simp [countLimitedSem_eq]
  rw [hhelper,run_sample_default]
  simpa [Reorder.HW.Cfg.o1Dout,hz] using hr

end Casper.Blocks
