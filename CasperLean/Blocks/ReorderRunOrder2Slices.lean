/- The actual order-two counter slices select the low address and buffer bank. -/
import CasperLean.Blocks.ReorderRunOrder2Counter

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

def rdoSlice2 (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO2First T ((reorderO2Table map ml bl fl bramMap ins T)[18]!)
def rdoSlice1 (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  reorderO2First T ((reorderO2Table map ml bl fl bramMap ins T)[24]!)

theorem rdoSlice2_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoSlice2 map ml bl fl bramMap ins T =
      reorderO2First T (runBlockStreams ins T
        (.sliceL (Nat.log2 (map.length-1)+1) 0 false)
        [rdoCounter map ml bl fl bramMap ins T]) := by
  simp [rdoSlice2,rdoCounter,reorderO2Table,reorderO2First,
    runPrim,reorderSyncO2Raw]

theorem rdoSlice1_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoSlice1 map ml bl fl bramMap ins T =
      reorderO2First T (runBlockStreams ins T (.sliceU 1 0 false)
        [rdoCounter map ml bl fl bramMap ins T]) := by
  simp [rdoSlice1,rdoCounter,reorderO2Table,reorderO2First,
    runPrim,reorderSyncO2Raw]

private theorem rdoSlice2_comb (w c : ℕ) :
    (Prim.sliceL w 0 false).evalComb [⟨{w:=w+1},c⟩] =
      some ⟨{w:=w},c%2^w⟩ := by
  simp [Prim.evalComb,Prim.sliceTy]

private theorem rdoSlice1_comb (w c : ℕ) :
    (Prim.sliceU 1 0 false).evalComb [⟨{w:=w+1},c⟩] =
      some ⟨{w:=1},c/2^w%2⟩ := by
  simp [Prim.evalComb,Prim.sliceTy]

theorem rdoSlice2_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    (rdoSlice2 map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},
        twiddleStageTwoPhase (Nat.log2 (map.length-1)+2) true s e t %
          2^(Nat.log2 (map.length-1)+1)⟩ := by
  rw [rdoSlice2_stream]
  change (((runBlockStreams ins T
    (.sliceL (Nat.log2 (map.length-1)+1) 0 false)
    [rdoCounter map ml bl fl bramMap ins T])[0]?.bind (·[t]?)).getD none) = _
  have h := run_unary_delayed ins T (.sliceL (Nat.log2 (map.length-1)+1) 0 false)
    (rdoCounter map ml bl fl bramMap ins T) rfl rfl (by intro n hn; cases hn)
    (fun u => ⟨{w:=Nat.log2 (map.length-1)+2},
      twiddleStageTwoPhase (Nat.log2 (map.length-1)+2) true s e u⟩)
    {w:=Nat.log2 (map.length-1)+1}
    (fun u => twiddleStageTwoPhase (Nat.log2 (map.length-1)+2) true s e u %
      2^(Nat.log2 (map.length-1)+1))
    (fun u hu => rdoCounter_value map ml bl fl bramMap ins T s e hs he u hu)
    (fun u hu => rdoSlice2_comb _ _) t ht
  simpa [Prim.latency,delayed] using h

theorem rdoSlice1_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (s e : ℕ → Bool)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    (rdoSlice1 map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=1},
        twiddleStageTwoPhase (Nat.log2 (map.length-1)+2) true s e t /
          2^(Nat.log2 (map.length-1)+1)%2⟩ := by
  rw [rdoSlice1_stream]
  change (((runBlockStreams ins T (.sliceU 1 0 false)
    [rdoCounter map ml bl fl bramMap ins T])[0]?.bind (·[t]?)).getD none) = _
  have h := run_unary_delayed ins T (.sliceU 1 0 false)
    (rdoCounter map ml bl fl bramMap ins T) rfl rfl (by intro n hn; cases hn)
    (fun u => ⟨{w:=Nat.log2 (map.length-1)+2},
      twiddleStageTwoPhase (Nat.log2 (map.length-1)+2) true s e u⟩)
    {w:=1}
    (fun u => twiddleStageTwoPhase (Nat.log2 (map.length-1)+2) true s e u /
      2^(Nat.log2 (map.length-1)+1)%2)
    (fun u hu => rdoCounter_value map ml bl fl bramMap ins T s e hs he u hu)
    (fun u hu => rdoSlice1_comb _ _) t ht
  simpa [Prim.latency,delayed] using h

end Casper.Blocks
