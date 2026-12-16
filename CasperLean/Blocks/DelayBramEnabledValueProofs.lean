/- Exact enabled-cycle values of the generated BRAM-backed delay. -/
import CasperLean.Blocks.DelayBramEnabledRunProofs
import CasperLean.Blocks.CountLimitedEnabledProofs
import CasperLean.Blocks.SpramEnabledProofs

namespace Casper.Blocks
open Casper.HW

/-- Cascading two register chains with the same enable adds their depths. -/
theorem enabledPipeline_append (a b : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) :
    enabledPipeline a (enabledPipeline b x en) en = enabledPipeline (a+b) x en := by
  induction a with
  | zero => simp [enabledPipeline]
  | succ a ih =>
    simpa [enabledPipeline, Nat.succ_add] using congrArg (fun y => enabledRegister y en) ih

private theorem dbev_sample_default (raw : Array (Array (Option TV))) (T t : ℕ) :
    ((raw[0]?).getD (Array.replicate (T+1) none))[t]?.getD none =
      (raw[0]?.bind (·[t]?)).getD none := by
  cases raw[0]? with
  | none => by_cases ht : t < T+1 <;> simp [ht]
  | some _ => rfl

theorem delayBramEnabledInputStream_value (ins : Array (Array (Option TV))) (T k t : ℕ)
    (ht : t ≤ T) :
    (delayBramEnabledInputStream ins T k)[t]?.getD none =
      (ins[k]?.bind (·[t]?)).getD none := by
  simp [delayBramEnabledInputStream, show t < T+1 by omega]

theorem delayBramEnabledCounterStream_value (D L T t : ℕ) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) (en : ℕ → Bool)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) (ht : t ≤ T) :
    (delayBramEnabledCounterStream D L ins T)[t]?.getD none =
      some ⟨{w:=delayBramBitwidth D},enabledCount en t % (D-L)⟩ := by
  rw [delayBramEnabledCounterStream, dbev_sample_default]
  have hR : D-L-1+1 = D-L := by omega
  simpa [hR] using countLimitedSem_enabled_value (delayBramBitwidth D) (D-L-1) T t
    (delayBramSync_limit_fits D L hD) #[delayBramEnabledInputStream ins T 1] en
    (by intro s hs; simpa [delayBramEnabledInputStream_value ins T 1 s hs] using he s hs) ht

/-- The actual circular storage and its held read port contribute D-L+1 enabled stages. -/
theorem delayBramEnabledRamStream_value (D L T t : ℕ) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) (ht : t ≤ T) :
    (delayBramEnabledRamStream D L ins T)[t]?.getD none =
      some ⟨ty,enabledPipeline (D-L+1) x en t⟩ := by
  rw [delayBramEnabledRamStream, dbev_sample_default]
  apply spramSem_enabled_ring_value (2^delayBramBitwidth D) (D-L) T t (by omega)
    (le_trans (Nat.sub_le D L) (delayBramBitwidth_fits D)) _ ty x
    {w:=delayBramBitwidth D} en _ ht
  constructor
  · intro s hs
    simpa using delayBramEnabledCounterStream_value D L T s hD ins en he hs
  · intro s hs
    simpa [delayBramEnabledInputStream_value ins T 0 s hs] using hx s hs
  · intro s hs
    simpa [delayBramEnabledInputStream_value ins T 1 s hs] using he s hs
  · intro s hs
    simpa [delayBramEnabledInputStream_value ins T 1 s hs] using he s hs

/-- Every emitted child register preserves the shared enable and adds one stage. -/
theorem delayBramEnabledStageStream_value (D L k T t : ℕ) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) (ht : t ≤ T) :
    (delayBramEnabledStageStream D L ins T k)[t]?.getD none =
      some ⟨ty,enabledPipeline k (enabledPipeline (D-L+1) x en) en t⟩ := by
  induction k generalizing t with
  | zero => simpa [delayBramEnabledStageStream, enabledPipeline] using
      delayBramEnabledRamStream_value D L T t hD ins ty x en hx he ht
  | succ k ih =>
    rw [delayBramEnabledStageStream, dbev_sample_default]
    apply delayEnSem_value _ T ty (enabledPipeline k (enabledPipeline (D-L+1) x en) en) en _ _ t ht
    · intro s hs
      simpa [delayEnInput_eq_sample] using ih s hs
    · intro s hs
      simp only [delayEnEnabled, delayEnInput_eq_sample]
      simp [delayBramEnabledInputStream_value ins T 1 s hs, he s hs]
      cases en s <;> rfl

/-- The exact generated chain totals D enabled registers, including startup and stalls. -/
theorem delayBramEnabledRunStream_value (D L T t : ℕ) (hL : 2 ≤ L) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) (ht : t ≤ T) :
    (delayBramEnabledRunStream D L ins T)[t]?.getD none = some ⟨ty,enabledPipeline D x en t⟩ := by
  have hsum : L-1+(D-L+1) = D := by omega
  simpa [delayBramEnabledRunStream, enabledPipeline_append, hsum] using
    delayBramEnabledStageStream_value D L (L-1) T t hD ins ty x en hx he ht

/-- Exact value from the original optimized runner of the generated drawing. -/
theorem delayBramEnabled_run_value (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) (ht : t ≤ T) :
    (((delayBramEnabledDrawing D L dsp).run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,enabledPipeline D x en t⟩ := by
  rw [delayBramEnabledDrawing_run D L dsp hL]
  exact delayBramEnabledRunStream_value D L T t hL hD ins ty x en hx he ht

/-- Exact nested-library value, with only finite input-prefix assumptions. -/
theorem delayBramEnabled_sem_value (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (hD : L+1 < D)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) (ht : t ≤ T) :
    ((Netlist.sem fuel (delayBram (delayBramEnabledParams D L dsp)) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨ty,enabledPipeline D x en t⟩ := by
  rw [delayBramEnabled_sem D L dsp hL hD]
  exact delayBramEnabledRunStream_value D L T t hL hD ins ty x en hx he ht

/-- The full output array is the enabled D-stage delay for a valid prefix. -/
theorem delayBramEnabled_sem_fixed (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (hD : L+1 < D)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) :
    Netlist.sem fuel (delayBram (delayBramEnabledParams D L dsp)) ins T =
      #[(Array.range (T+1)).map fun t => some ⟨ty,enabledPipeline D x en t⟩] := by
  rw [delayBramEnabled_sem D L dsp hL hD]
  apply Array.singleton_inj.mpr
  have hsize : (delayBramEnabledRunStream D L ins T).size = T+1 := by
    have hk : L-1 = (L-2)+1 := by omega
    simp [delayBramEnabledRunStream, hk, delayBramEnabledStageStream, delayEnSem_eq]
  apply Array.ext_getElem?
  intro t
  by_cases ht : t ≤ T
  · have ht' : t < (delayBramEnabledRunStream D L ins T).size := by omega
    have h := delayBramEnabledRunStream_value D L T t hL hD ins ty x en hx he ht
    rw [Array.getElem?_eq_getElem ht'] at h ⊢
    simpa [show t < T+1 by omega] using congrArg some h
  · simp [Array.getElem?_eq_none (by omega : (delayBramEnabledRunStream D L ins T).size ≤ t),
      show ¬ t < T+1 by omega]

/-- The generated physical output obeys the same enabled-delay specification. -/
theorem delayBramEnabled_out_value (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (hD : L+1 < D)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨ty,x s⟩)
    (he : ∀ s ≤ t, inp 2 s = some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) :
    (delayBramEnabledDrawing D L dsp).out inp fuel 1 t = some ⟨ty,enabledPipeline D x en t⟩ := by
  rw [delayBramEnabled_out D L dsp hL]
  apply delayBramEnabledRunStream_value D L t t hL hD _ ty x en _ _ (Nat.le_refl t)
  · intro s hs
    simpa [delayBramEnabledOutInputs, show s < t+1 by omega] using hx s hs
  · intro s hs
    simpa [delayBramEnabledOutInputs, show s < t+1 by omega] using he s hs

/-- Startup is measured by the number of enabled transitions, including arbitrary stalls. -/
theorem delayBramEnabled_sem_startup (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (hD : L+1 < D)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩)
    (ht : t ≤ T) (hstart : enabledCount en t < D) :
    ((Netlist.sem fuel (delayBram (delayBramEnabledParams D L dsp)) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨ty,0⟩ := by
  rw [delayBramEnabled_sem_value D L dsp hL hD fuel T t ins ty x en hx he ht,
    enabledPipeline_startup_count D x en t hstart]

/-- A low enable holds the physical output through the next clock transition. -/
theorem delayBramEnabled_sem_hold (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (hD : L+1 < D)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩)
    (ht : t+1 ≤ T) (hstop : en t = false) :
    ((Netlist.sem fuel (delayBram (delayBramEnabledParams D L dsp)) ins T)[0]?.bind
      (·[t+1]?)).getD none =
    ((Netlist.sem fuel (delayBram (delayBramEnabledParams D L dsp)) ins T)[0]?.bind
      (·[t]?)).getD none := by
  rw [delayBramEnabled_sem_value D L dsp hL hD fuel T (t+1) ins ty x en hx he ht,
    delayBramEnabled_sem_value D L dsp hL hD fuel T t ins ty x en hx he (by omega),
    enabledPipeline_hold D x en (by omega) t hstop]

end Casper.Blocks
