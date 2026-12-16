import CasperLean.Blocks.ReorderRunControlValues
import CasperLean.Blocks.BusReplicateRunProofs
import CasperLean.Blocks.BusExpandEqualBoolRunProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def rwcInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO1First T (runBlockStreams ins T (.inport 2) [])
private def rwcDelay (ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO1First T (runBlockStreams ins T (.delay (ml+2) true) [rwcInput ins T])
private def rwcRep (ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (Netlist.sem 64 (busReplicate ⟨1,0,false,false⟩) #[rwcDelay ml ins T] T)[0]?.getD
    (Array.replicate (T+1) none)
def reorderO1WriteStream (ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (Netlist.sem 64 (busExpand ⟨true,1,[1],[0],[2]⟩) #[rwcRep ml ins T] T)[0]?.getD
    (Array.replicate (T+1) none)

private theorem reorderO1WriteStream_eq (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    reorderRunAt (reorderO1First T ((reorderO1Table map ml bl fl ins T)[7]!)) t =
      reorderRunAt (reorderO1WriteStream ml ins T) t := by
  simp [reorderO1Table,reorderO1First,reorderRunAt,reorderO1WriteStream,rwcRep,rwcDelay,rwcInput,
    runPrim,reorderSyncO1Raw,runBlockStreams]

private theorem rwcInput_value (ins : Array (Array (Option TV))) (T s : ℕ) (hs : s≤T) :
    reorderRunAt (rwcInput ins T) s = (ins[1]?.bind (·[s]?)).getD none := by
  simp [reorderRunAt,rwcInput,reorderO1First,runBlockStreams,show s<T+1 by omega]

private theorem rwcDelay_value (ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (s : ℕ) (hs : s≤T) :
    reorderRunAt (rwcDelay ml ins T) s=some ⟨ty,delayed (ml+2) 0 x s⟩ := by
  by_cases h : ml + 2 ≤ s
  · simp [reorderRunAt,rwcDelay,rwcInput,reorderO1First,runBlockStreams,
      show s<T+1 by omega,show s-(ml+2)<T+1 by omega,
      hx s hs,hx (s-(ml+2)) (by omega),delayed,h]
  · simp [reorderRunAt,rwcDelay,rwcInput,reorderO1First,runBlockStreams,
      show s<T+1 by omega,hx s hs,delayed,h]

private theorem rwcRep_value (ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (s : ℕ) (hs : s≤T) :
    reorderRunAt (rwcRep ml ins T) s=
      some ⟨{w:=ty.w},delayed (ml+2) 0 x s⟩ := by
  have h := busReplicate_one_sem_value false 64 T s #[rwcDelay ml ins T]
    ⟨ty,delayed (ml+2) 0 x s⟩ hs (by simpa [reorderRunAt] using rwcDelay_value ml ins T ty x hx s hs)
  simpa [rwcRep,reorderRunAt,run_sample_default] using h

theorem reorderO1WriteStream_value (ml : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (en : ℕ → Bool)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},reorderBit (en s)⟩)
    (s : ℕ) (hs : s≤T) :
    reorderRunAt (reorderO1WriteStream ml ins T) s=
      some ⟨{w:=1,bool:=true},reorderBit (Reorder.HW.dly (ml+2) false en s)⟩ := by
  have hp := rwcRep_value ml ins T {w:=1,bool:=true} (fun u => reorderBit (en u)) hx s hs
  have hb : delayed (ml+2) 0 (fun u => reorderBit (en u)) s<2 := by
    by_cases h : ml + 2 ≤ s
    · simp [delayed,h,reorderBit]
      cases en (s-(ml+2)) <;> decide
    · simp [delayed,h]
  have h := busExpandEqualBool_sem_value 1 (by omega) 0 64 T s (by omega) hs
    #[rwcRep ml ins T] ⟨{w:=1},delayed (ml+2) 0 (fun u => reorderBit (en u)) s⟩
    rfl (by simpa [reorderRunAt] using hp)
  rw [show reorderRunAt (reorderO1WriteStream ml ins T) s =
      ((Netlist.sem 64 (busExpand ⟨true,1,[1],[0],[2]⟩) #[rwcRep ml ins T] T)[0]?.bind
        (·[s]?)).getD none by simp [reorderRunAt,reorderO1WriteStream,run_sample_default]]
  have hd : reorderBit (Reorder.HW.dly (ml+2) false en s)=
      delayed (ml+2) 0 (fun u => reorderBit (en u)) s := by
    by_cases he : ml + 2 ≤ s <;> simp [Reorder.HW.dly,delayed,reorderBit,he]
  simpa [hd,Nat.mod_eq_of_lt hb] using h

/-- The actual source write-enable node is the zero-filled delayed enable.
Its one-copy replicator erases metadata and the Boolean splitter restores it. -/
theorem reorderO1_we_value (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (en : ℕ → Bool)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},reorderBit (en s)⟩)
    (s : ℕ) (hs : s≤T) :
    reorderRunAt (reorderO1First T ((reorderO1Table map ml bl fl ins T)[7]!)) s=
      some ⟨{w:=1,bool:=true},reorderBit (Reorder.HW.dly (ml+2) false en s)⟩ := by
  rw [reorderO1WriteStream_eq]
  exact reorderO1WriteStream_value ml ins T en hx s hs

private def rwcDataInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO1First T (runBlockStreams ins T (.inport 3) [])

def reorderO1DataDelayStream (ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO1First T (runBlockStreams ins T (.delay (ml+2) true) [rwcDataInput ins T])

theorem reorderO1_data_helper (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    reorderRunAt ((reorderO1Outputs map ml bl fl ins T)[2]!) t =
      (((delayBramEnPlusSem map.length (bl+fl)
        #[reorderO1DataDelayStream ml ins T,reorderO1WriteStream ml ins T] T)[0]?.getD
        (Array.replicate (T+1) none))[t]?).getD none := by
  simp [reorderO1Outputs,reorderO1Table,reorderO1First,reorderRunAt,
    reorderO1DataDelayStream,rwcDataInput,reorderO1WriteStream,rwcRep,rwcDelay,rwcInput,
    runPrim,reorderSyncO1Raw,runBlockStreams]

theorem reorderO1_data_delay_value (ml : ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (s : ℕ) (hs : s≤T) :
    reorderRunAt (reorderO1DataDelayStream ml ins T) s=some ⟨ty,delayed (ml+2) 0 x s⟩ := by
  by_cases h : ml + 2 ≤ s
  · simp [reorderRunAt,reorderO1DataDelayStream,rwcDataInput,reorderO1First,runBlockStreams,
      show s<T+1 by omega,show s-(ml+2)<T+1 by omega,
      hx s hs,hx (s-(ml+2)) (by omega),delayed,h]
  · simp [reorderRunAt,reorderO1DataDelayStream,rwcDataInput,reorderO1First,runBlockStreams,
      show s<T+1 by omega,hx s hs,delayed,h]

/-- The successful source initializer binds its real data port to the static
enabled BRAM helper with the delayed physical data and Boolean write streams. -/
theorem reorderSyncO1_sem_data_helper (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some 1)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ) :
    (((Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap)) ins T)[2]?).bind
      (·[t]?)).getD none =
      (((delayBramEnPlusSem map.length (bl+fl)
        #[reorderO1DataDelayStream ml ins T,reorderO1WriteStream ml ins T] T)[0]?.getD
        (Array.replicate (T+1) none))[t]?).getD none := by
  rw [reorderSyncO1_sem map ml bl fl bramMap hN hpow horder]
  simpa [reorderRunAt,reorderO1Outputs] using reorderO1_data_helper map ml bl fl ins T t

end Casper.Blocks
