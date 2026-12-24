/- Synchronous ring memory with aligned registered address, data and write enable. -/
import CasperLean.Blocks.SpramProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- An aligned front register leaves the all-zero RAM untouched for `F` cycles.
After that, the actual memory is the ordinary `depth`-slot cyclic writer shifted
by `F`. The read-before-write ordering remains that of `spramAdvance`. -/
theorem spramState_sync_ring_delayed_memory (depth F T n : ℕ) (hd : 0<depth)
    (ins : Array (Array (Option TV))) (x : ℕ → ℕ)
    (addrTy dataTy weTy : Ty)
    (ha : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none =
      some ⟨addrTy,delayed F 0 (fun u => u%depth) s⟩)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨dataTy,delayed F 0 x s⟩)
    (hw : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none =
      some ⟨weTy,delayed F 0 (fun _ => 1) s⟩)
    (hn : n≤T+1) :
    (spramState depth false ins n).1=spramRingMemory depth depth x (n-F) := by
  induction n with
  | zero => simp [spramState,spramRingMemory]
  | succ s ih =>
    have hs : s≤T := by omega
    rw [spramState]
    simp only [spramAdvance,spramEnabled,spramInput_eq_sample,ha s hs,hx s hs,hw s hs,
      Bool.not_false,Bool.true_or,↓reduceIte]
    by_cases hF : F ≤ s
    · have hmod : (s-F)%depth<depth := Nat.mod_lt _ hd
      simp [delayed,hF,Nat.mod_eq_of_lt hmod,
        ih (by omega),spramRingMemory,show s+1-F=s-F+1 by omega]
    · have h0 : s-F=0 := by omega
      have h1 : s+1-F=0 := by omega
      simp [delayed,hF,h0,h1,ih (by omega),spramRingMemory]

/-- Read-before-write at the aligned cyclic address is delayed by the ring
length plus the front register. -/
theorem spramState_sync_ring_delayed_read (depth F T t : ℕ) (hd : 0<depth)
    (ins : Array (Array (Option TV))) (x : ℕ → ℕ)
    (addrTy dataTy weTy : Ty)
    (ha : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none =
      some ⟨addrTy,delayed F 0 (fun u => u%depth) s⟩)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨dataTy,delayed F 0 x s⟩)
    (hw : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none =
      some ⟨weTy,delayed F 0 (fun _ => 1) s⟩)
    (ht : t≤T) :
    (spramState depth false ins (t+1)).2 =
      some ⟨dataTy,delayed (depth+F) 0 x t⟩ := by
  have hty : spramInitialTy ins=dataTy := by
    simp [spramInitialTy,spramInput_eq_sample,hx 0 (by omega)]
  have hmem := spramState_sync_ring_delayed_memory depth F T t hd ins x
    addrTy dataTy weTy ha hx hw (by omega)
  rw [spramState]
  simp only [spramAdvance,spramEnabled,spramInput_eq_sample,ha t ht,hx t ht,hw t ht,
    Bool.not_false,Bool.true_or,↓reduceIte,hty]
  by_cases hF : F ≤ t
  · have hmod : (t-F)%depth<depth := Nat.mod_lt _ hd
    simp only [delayed,hF,↓reduceIte] at *
    rw [Nat.mod_eq_of_lt hmod,hmem]
    rw [spramRingMemory_read depth depth hd (by omega) x (t-F)]
    simp only [delayed]
    by_cases htotal : depth+F ≤ t
    · simp [htotal,show depth≤t-F by omega]
      congr 1
      omega
    · simp [htotal,show ¬depth≤t-F by omega]
  · have h0 : t-F=0 := by omega
    have hnot : ¬depth+F≤t := by omega
    simp [delayed,hF,h0,hnot,hmem,spramRingMemory,hd]

/-- Exact actual scalar RAM output with an aligned front register, a
read-before-write cyclic memory, and a registered read port. -/
theorem spramSem_sync_ring_delayed_value (depth F L T t : ℕ) (hd : 0<depth)
    (ins : Array (Array (Option TV))) (x : ℕ → ℕ)
    (addrTy dataTy weTy : Ty)
    (ha : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none =
      some ⟨addrTy,delayed F 0 (fun u => u%depth) s⟩)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨dataTy,delayed F 0 x s⟩)
    (hw : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none =
      some ⟨weTy,delayed F 0 (fun _ => 1) s⟩)
    (ht : t≤T) :
    ((spramSem depth L false ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨dataTy,delayed (depth+F+L) 0 x t⟩ := by
  rw [spramSem_no_en_trace_value depth L T t ins ht]
  have hty : spramInitialTy ins=dataTy := by
    simp [spramInitialTy,spramInput_eq_sample,hx 0 (by omega)]
  by_cases hL : t<L
  · simp [hL,hty,delayed,show ¬depth+F+L≤t by omega]
  · have htime : t-L≤T := by omega
    rw [ite_eq_right hL,
      spramState_sync_ring_delayed_read depth F T (t-L) hd ins x
        addrTy dataTy weTy ha hx hw htime]
    have heq : delayed (depth+F) 0 x (t-L) =
        delayed (depth+F+L) 0 x t := by
      simp only [delayed]
      by_cases htot : depth+F+L≤t
      · simp [htot,show depth+F≤t-L by omega]
        congr 1
        omega
      · simp [htot,show ¬depth+F≤t-L by omega]
    rw [heq]

end Casper.Blocks
