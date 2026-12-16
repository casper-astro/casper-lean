/- The original order-two write and data input paths, before the source RAM. -/
import CasperLean.Blocks.ReorderRunOrder2AddrChild
import CasperLean.Blocks.BusExpandEqualBoolRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

def rdoWe (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO2First T ((reorderO2Table map ml bl fl bramMap ins T)[7]!)
def rdoDin (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO2First T ((reorderO2Table map ml bl fl bramMap ins T)[15]!)

def rdoWeDelay (ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  rsoDelay ins T (ml+1) (rsoInput ins T 1)
def rdoWeRep (ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO2First T (Netlist.sem 64 (busReplicate ⟨1,0,false,false⟩)
    #[rdoWeDelay ml ins T] T)
def rdoWeExpand (ml : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO2First T (Netlist.sem 64 (busExpand ⟨true,1,[1],[0],[2]⟩)
    #[rdoWeRep ml ins T] T)

theorem rdoWe_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoWe map ml bl fl bramMap ins T=rdoWeExpand ml ins T := by
  simp [rdoWe,rdoWeExpand,rdoWeRep,rdoWeDelay,rsoDelay,rsoInput,
    reorderO2Table,reorderO2First,reorderO1First,runPrim,reorderSyncO2Raw,runBlockStreams]

theorem rdoDin_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoDin map ml bl fl bramMap ins T=
      rsoDelay ins T (ml+1) (rsoInput ins T 2) := by
  simp [rdoDin,rsoDelay,rsoInput,reorderO2Table,reorderO2First,reorderO1First,
    runPrim,reorderSyncO2Raw,runBlockStreams]

theorem rdoDin_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u≤T, (ins[2]?.bind (·[u]?)).getD none=some ⟨ty,x u⟩)
    (t : ℕ) (ht : t≤T) :
    (rdoDin map ml bl fl bramMap ins T)[t]?.getD none=
      some ⟨ty,delayed (ml+1) 0 x t⟩ := by
  rw [rdoDin_stream]
  apply rdoDelay_value ins T (ml+1) (rsoInput ins T 2) ty x
    (fun u hu => by rw [rsoInput_sample ins T 2 u hu]; exact hx u hu) t ht

theorem rdoWe_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (e : ℕ → Bool)
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    (rdoWe map ml bl fl bramMap ins T)[t]?.getD none=
      some (syncTV (Reorder.HW.dly (ml+1) false e t)) := by
  rw [rdoWe_stream]
  have hd (u : ℕ) (hu : u≤T) : (rdoWeDelay ml ins T)[u]?.getD none=
      some (syncTV (Reorder.HW.dly (ml+1) false e u)) := by
    apply rsoDelay_bool ins T (ml+1) (rsoInput ins T 1) e
    · intro v hv
      rw [rsoInput_sample ins T 1 v hv]
      exact he v hv
    · exact hu
  have hr (u : ℕ) (hu : u≤T) : (rdoWeRep ml ins T)[u]?.getD none=
      some ⟨{w:=1},if Reorder.HW.dly (ml+1) false e u then 1 else 0⟩ := by
    rw [rdoWeRep,reorderO2First,run_sample_default]
    have h := busReplicate_one_sem_value false 64 T u #[rdoWeDelay ml ins T]
      (syncTV (Reorder.HW.dly (ml+1) false e u)) hu
      (by simpa using hd u hu)
    simpa [syncTV] using h
  have hb : (if Reorder.HW.dly (ml+1) false e t then 1 else 0)<2 := by
    cases Reorder.HW.dly (ml+1) false e t <;> decide
  rw [rdoWeExpand,reorderO2First,run_sample_default]
  have h := busExpandEqualBool_sem_value 1 (by omega) 0 64 T t (by omega) ht
    #[rdoWeRep ml ins T]
    ⟨{w:=1},if Reorder.HW.dly (ml+1) false e t then 1 else 0⟩
    rfl (by simpa [run_sample_default] using hr t ht)
  simpa [field,Nat.mod_eq_of_lt hb,syncTV] using h

end Casper.Blocks
