/- Enabled cyclic RAM, proved from its actual Array.set! state transition. -/
import CasperLean.Blocks.SpramProofs
import CasperLean.Blocks.DelayEnableLemmas

namespace Casper.Blocks
open Casper.HW

/-- Actual memory updates under a shared write/address enable. -/
def spramEnabledMemory (depth R : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) : ℕ → Array ℕ
  | 0 => Array.replicate depth 0
  | t+1 => if en t then
      (spramEnabledMemory depth R x en t).set! (enabledCount en t % R) (x t)
    else spramEnabledMemory depth R x en t

@[simp] theorem spramEnabledMemory_size (depth R : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) :
    (spramEnabledMemory depth R x en t).size = depth := by
  induction t with
  | zero => simp [spramEnabledMemory]
  | succ t ih => cases he : en t <;> simp [spramEnabledMemory,he,ih]

private theorem se_mod_ne (R c k : ℕ) (hR : 0 < R) (hk : 0 < k) (hkR : k < R) :
    (c+k)%R ≠ c%R := by
  have hb := Nat.mod_lt c hR
  rw [← Nat.mod_add_mod]
  by_cases hsmall : c%R+k < R
  · rw [Nat.mod_eq_of_lt hsmall]
    omega
  · have hle : R ≤ c%R+k := by omega
    rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt (by omega : c%R+k-R < R)]
    omega

/-- The current ring slot contains stage R of the enabled pipeline; following
slots contain successively newer stages. The invariant is over physical memory. -/
theorem spramEnabledMemory_slot (depth R : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (x : ℕ → ℕ) (en : ℕ → Bool) (t j : ℕ) (hj : j < R) :
    (spramEnabledMemory depth R x en t)[(enabledCount en t+j)%R]! =
      enabledPipeline (R-j) x en t := by
  induction t generalizing j with
  | zero =>
    simp [spramEnabledMemory,enabledCount,Nat.mod_eq_of_lt hj,show j < depth by omega,
      enabledPipeline_initial _ _ _ (by omega : 0 < R-j)]
  | succ t ih =>
    cases he : en t
    · rw [spramEnabledMemory,he]
      simp only [Bool.false_eq_true,↓reduceIte,enabledCount,he,Nat.add_zero]
      rw [enabledPipeline_hold _ _ _ (by omega : 0 < R-j) t he]
      exact ih j hj
    · rw [spramEnabledMemory,he]
      simp only [↓reduceIte,enabledCount,he]
      have hp : R-j = (R-j-1)+1 := by omega
      rw [hp,enabledPipeline_succ_time,he]
      simp only [↓reduceIte]
      by_cases hlast : j+1 = R
      · have heq : enabledCount en t+1+j = enabledCount en t+R := by omega
        rw [heq,Nat.add_mod_right,Array.getElem!_set!_self _ _ _
          (by rw [spramEnabledMemory_size]; exact lt_of_lt_of_le (Nat.mod_lt _ hR) hdepth)]
        simp [show R-j-1 = 0 by omega,enabledPipeline]
      · have hn : j+1 < R := by omega
        have heq : enabledCount en t+1+j = enabledCount en t+(j+1) := by omega
        rw [heq,Array.getElem!_set!_ne _ _ _ _ (Ne.symm (se_mod_ne R _ (j+1) hR (by omega) hn))]
        simpa [show R-j-1 = R-(j+1) by omega] using ih (j+1) hn

/-- The old word read at the enabled cyclic address is the R-stage value. -/
theorem spramEnabledMemory_read (depth R : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (x : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) :
    (spramEnabledMemory depth R x en t).getD (enabledCount en t%R) 0 =
      enabledPipeline R x en t := by
  simpa [Array.getElem!_eq_getD] using spramEnabledMemory_slot depth R hR hdepth x en t 0 hR

/-- Finite valid inputs for the actual enabled ring, with write enable and read
enable both driven by the same Boolean stream. Raw data is not masked. -/
structure SpramEnabledRingInputs (R T : ℕ) (ins : Array (Array (Option TV)))
    (ty : Ty) (x : ℕ → ℕ) (addrTy : Ty) (en : ℕ → Bool) : Prop where
  addr : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨addrTy,enabledCount en s%R⟩
  data : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩
  write : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none =
    some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩
  enable : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none =
    some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩

/-- The first component of the original RAM state is the enabled physical memory. -/
theorem spramState_enabled_ring_memory (depth R T : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (addrTy : Ty) (en : ℕ → Bool)
    (hin : SpramEnabledRingInputs R T ins ty x addrTy en) (t : ℕ) (ht : t ≤ T+1) :
    (spramState depth true ins t).1 = spramEnabledMemory depth R x en t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t ≤ T := by omega
    have hadr : enabledCount en t%R < depth := lt_of_lt_of_le (Nat.mod_lt _ hR) hdepth
    cases he : en t <;>
      simp [spramState,spramAdvance,spramEnabled,spramInput_eq_sample,hin.addr t ht',hin.data t ht',
        hin.write t ht',hin.enable t ht',he,Nat.mod_eq_of_lt hadr,
        ih (by omega),spramEnabledMemory]

/-- The held read is exactly one enabled register after the cyclic memory. -/
theorem spramState_enabled_ring_read (depth R T : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (addrTy : Ty) (en : ℕ → Bool)
    (hin : SpramEnabledRingInputs R T ins ty x addrTy en) (t : ℕ) (ht : t ≤ T+1) :
    (spramState depth true ins t).2 = some ⟨ty,enabledPipeline (R+1) x en t⟩ := by
  have hty : spramInitialTy ins = ty := by
    simp [spramInitialTy,spramInput_eq_sample,hin.data 0 (by omega)]
  induction t with
  | zero => simp [spramState,hty,enabledPipeline_initial]
  | succ t ih =>
    have ht' : t ≤ T := by omega
    have hadr : enabledCount en t%R < depth := lt_of_lt_of_le (Nat.mod_lt _ hR) hdepth
    have hmem := spramState_enabled_ring_memory depth R T hR hdepth ins ty x addrTy en hin t (by omega)
    cases he : en t <;>
      simp [spramState,spramAdvance,spramEnabled,spramInput_eq_sample,hin.addr t ht',hin.data t ht',
        hin.write t ht',hin.enable t ht',he,Nat.mod_eq_of_lt hadr,hty,
        ih (by omega),enabledPipeline_succ_time,hmem,spramEnabledMemory_read depth R hR hdepth]

/-- One-cycle actual RAM read latency, together with held enabled read-before-write,
implements R+1 enabled registers. Only the supplied finite prefix is assumed. -/
theorem spramSem_enabled_ring_value (depth R T t : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (addrTy : Ty) (en : ℕ → Bool)
    (hin : SpramEnabledRingInputs R T ins ty x addrTy en) (ht : t ≤ T) :
    ((spramSem depth 1 true ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,enabledPipeline (R+1) x en t⟩ := by
  rw [spramSem_lat1_trace_value depth T t true ins ht]
  · exact spramState_enabled_ring_read depth R T hR hdepth ins ty x addrTy en hin t (by omega)
  · intro s hs _
    simp only [spramInput_eq_sample, hin.addr s (by omega), hin.data s (by omega),
      hin.write s (by omega)]
    exact ⟨_, _, _, rfl, rfl, rfl⟩

end Casper.Blocks
