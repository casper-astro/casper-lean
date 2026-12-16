import CasperLean.Blocks.ReorderRunOrder1Proofs
import CasperLean.Blocks.ReorderRunOrder2Proofs
import CasperLean.Core.EvalLemmas
import CasperLean.Reorder.HW.Order1

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def reorderRunAt (s : Array (Option TV)) (t : ℕ) : Option TV := s[t]?.getD none
private def rcsDelay (ins : Array (Array (Option TV))) (T L : ℕ)
    (s : Array (Option TV)) : Array (Option TV) :=
  reorderO1First T (runBlockStreams ins T (.delay L true) [s])
private def rcsInput (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  reorderO1First T (runBlockStreams ins T (.inport k) [])

private theorem reorderO1_valid_chain (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    reorderRunAt ((reorderO1Outputs map ml bl fl ins T)[1]!) t =
      reorderRunAt (rcsDelay ins T (bl+fl) (rcsDelay ins T (ml+2) (rcsInput ins T 2))) t := by
  simp [reorderO1Outputs,reorderO1Table,reorderRunAt,rcsDelay,rcsInput,
    reorderO1First,runBlockStreams,runPrim,reorderSyncO1Raw]

private theorem reorderO2_valid_chain (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    reorderRunAt ((reorderO2Outputs map ml bl fl bramMap ins T)[1]!) t =
      reorderRunAt (rcsDelay ins T (bl+fl) (rcsDelay ins T (ml+1) (rcsInput ins T 2))) t := by
  simp [reorderO2Outputs,reorderO2Table,reorderRunAt,rcsDelay,rcsInput,
    reorderO2First,reorderO1First,runBlockStreams,runPrim,reorderSyncO2Raw]

private theorem rcsInput_value (ins : Array (Array (Option TV))) (T k s : ℕ)
    (hs : s≤T) : reorderRunAt (rcsInput ins T (k+1)) s =
      (ins[k]?.bind (·[s]?)).getD none := by
  simp [reorderRunAt,rcsInput,reorderO1First,runBlockStreams,show s<T+1 by omega]

private theorem rcsDelay_value (ins : Array (Array (Option TV))) (T L : ℕ)
    (src : Array (Option TV)) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, reorderRunAt src s = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    reorderRunAt (rcsDelay ins T L src) t = some ⟨ty,delayed L 0 x t⟩ := by
  have hx' (s : ℕ) (hs : s≤T) : src[s]?.getD none=some ⟨ty,x s⟩ := hx s hs
  by_cases hle : L≤t
  · simp [reorderRunAt,rcsDelay,reorderO1First,runBlockStreams,
      show t<T+1 by omega,hx' t ht,hx' (t-L) (by omega),delayed,hle]
  · simp [reorderRunAt,rcsDelay,reorderO1First,runBlockStreams,
      show t<T+1 by omega,hx' t ht,delayed,hle]

theorem reorderO1_valid_value (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    reorderRunAt ((reorderO1Outputs map ml bl fl ins T)[1]!) t =
      some ⟨ty,delayed (ml+2+bl+fl) 0 x t⟩ := by
  rw [reorderO1_valid_chain]
  have hi (s : ℕ) (hs : s≤T) : reorderRunAt (rcsInput ins T 2) s=some ⟨ty,x s⟩ := by
    rw [rcsInput_value ins T 1 s hs]; exact hx s hs
  have hd (s : ℕ) (hs : s≤T) :
      reorderRunAt (rcsDelay ins T (ml+2) (rcsInput ins T 2)) s =
        some ⟨ty,delayed (ml+2) 0 x s⟩ := rcsDelay_value ins T (ml+2) _ ty x hi s hs
  rw [rcsDelay_value ins T (bl+fl) _ ty _ hd t ht]
  have he : bl+fl+(ml+2)=ml+2+bl+fl := by omega
  simp only [delayed_delayed, he]

theorem reorderO2_valid_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    reorderRunAt ((reorderO2Outputs map ml bl fl bramMap ins T)[1]!) t =
      some ⟨ty,delayed (ml+1+bl+fl) 0 x t⟩ := by
  rw [reorderO2_valid_chain]
  have hi (s : ℕ) (hs : s≤T) : reorderRunAt (rcsInput ins T 2) s=some ⟨ty,x s⟩ := by
    rw [rcsInput_value ins T 1 s hs]; exact hx s hs
  have hd (s : ℕ) (hs : s≤T) :
      reorderRunAt (rcsDelay ins T (ml+1) (rcsInput ins T 2)) s =
        some ⟨ty,delayed (ml+1) 0 x s⟩ := rcsDelay_value ins T (ml+1) _ ty x hi s hs
  rw [rcsDelay_value ins T (bl+fl) _ ty _ hd t ht]
  have he : bl+fl+(ml+1)=ml+1+bl+fl := by omega
  simp only [delayed_delayed, he]

/-- The original order-one generated library reports the enable delayed through
its two physical register chains. This retains current-sample presence at startup. -/
theorem reorderSyncO1_sem_valid_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some 1)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    (((Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap)) ins T)[1]?).bind
      (·[t]?)).getD none = some ⟨ty,delayed (ml+2+bl+fl) 0 x t⟩ := by
  rw [reorderSyncO1_sem map ml bl fl bramMap hN hpow horder]
  simpa [reorderRunAt,reorderO1Outputs] using
    reorderO1_valid_value map ml bl fl ins T ty x hx t ht

/-- Exact order-two generated valid port, independent of map contents and RAM state. -/
theorem reorderSyncO2_sem_valid_value (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some 2)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    (((Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap)) ins T)[1]?).bind
      (·[t]?)).getD none = some ⟨ty,delayed (ml+1+bl+fl) 0 x t⟩ := by
  rw [reorderSyncO2_sem map ml bl fl bramMap hN hpow horder]
  simpa [reorderRunAt,reorderO2Outputs] using
    reorderO2_valid_value map ml bl fl bramMap ins T ty x hx t ht

/-- A Boolean enable is encoded as the single-bit value used by the generated graph. -/
def reorderBit (b : Bool) : ℕ := if b then 1 else 0

private theorem reorderBit_dly (L : ℕ) (x : ℕ → Bool) (t : ℕ) :
    reorderBit (Reorder.HW.dly L false x t) =
      delayed L 0 (fun s => reorderBit (x s)) t := by
  by_cases h : L≤t <;> simp [Reorder.HW.dly,delayed,reorderBit,h]

private theorem reorderBit_dly_dly (P Q : ℕ) (x : ℕ → Bool) (t : ℕ) :
    reorderBit (Reorder.HW.dly Q false (Reorder.HW.dly P false x) t) =
      delayed (P+Q) 0 (fun s => reorderBit (x s)) t := by
  rw [reorderBit_dly]
  have hf : (fun s => reorderBit (Reorder.HW.dly P false x s)) =
      delayed P 0 (fun s => reorderBit (x s)) := by
    funext s
    exact reorderBit_dly P x s
  rw [hf,delayed_delayed]
  congr 1
  omega

/-- The actual order-one valid port equals the HW model's valid bit for a
single-lane, zero-fanout-delay source configuration and present Boolean enable prefix. -/
theorem reorderSyncO1_valid_hw {N : ℕ} (c : Reorder.HW.Cfg N 1 ℕ)
    (hrep : c.rep=0) (map : List ℤ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some 1)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨ty,reorderBit (c.en s)⟩) (t : ℕ) (ht : t≤T) :
    (((Netlist.sem fuel (reorder (reorderSyncParams map c.ml c.bl c.fl bramMap)) ins T)[1]?).bind
      (·[t]?)).getD none = some ⟨ty,reorderBit (c.o1Valid t)⟩ := by
  rw [reorderSyncO1_sem_valid_value map c.ml c.bl c.fl bramMap hN hpow horder
    fuel ins T ty (fun s => reorderBit (c.en s)) hx t ht]
  congr 1
  simp only [Reorder.HW.Cfg.o1Valid,Reorder.HW.Cfg.o1P,hrep]
  rw [reorderBit_dly_dly]
  have he : 2+c.ml+0+(c.bl+c.fl)=c.ml+2+c.bl+c.fl := by omega
  simp only [he]

/-- The actual order-two valid port equals the HW model valid bit under the
same fixed present Boolean prefix. Its latency is ml+1+bl+fl. -/
theorem reorderSyncO2_valid_hw {N : ℕ} (c : Reorder.HW.Cfg N 1 ℕ)
    (hrep : c.rep=0) (map : List ℤ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some 2)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) (ty : Ty)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨ty,reorderBit (c.en s)⟩) (t : ℕ) (ht : t≤T) :
    (((Netlist.sem fuel (reorder (reorderSyncParams map c.ml c.bl c.fl bramMap)) ins T)[1]?).bind
      (·[t]?)).getD none = some ⟨ty,reorderBit (c.o2Valid t)⟩ := by
  rw [reorderSyncO2_sem_valid_value map c.ml c.bl c.fl bramMap hN hpow horder
    fuel ins T ty (fun s => reorderBit (c.en s)) hx t ht]
  congr 1
  simp only [Reorder.HW.Cfg.o2Valid,Reorder.HW.Cfg.o2P,hrep]
  rw [reorderBit_dly_dly]
  have he : c.ml+1+0+(c.bl+c.fl)=c.ml+1+c.bl+c.fl := by omega
  simp only [he]

end Casper.Blocks
