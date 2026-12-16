/- Exact optional SPRAM state trace and read-before-write cyclic-buffer law. -/
import CasperLean.Blocks.Delay
import CasperLean.Core.EvalLemmas

namespace Casper.Blocks
open Casper.HW

/-- The actual library's optional input lookup. -/
def spramInput (ins : Array (Array (Option TV))) (j t : ℕ) : Option TV :=
  (ins.getD j #[]).getD t none

theorem spramInput_eq_sample (ins : Array (Array (Option TV))) (j t : ℕ) :
    spramInput ins j t = (ins[j]?.bind (·[t]?)).getD none := by
  cases h : ins[j]? <;> simp [spramInput,Array.getD_eq_getD_getElem?,h]

/-- The output format is latched from the initial data sample, with the model's fallback. -/
def spramInitialTy (ins : Array (Array (Option TV))) : Ty :=
  match spramInput ins 1 0 with | some v => v.ty | none => {w:=1}

/-- Memory and most recent unpipelined read. The read occurs before the write;
missing inputs preserve memory and yield none, while a disabled complete input holds the read. -/
def spramAdvance (depth : ℕ) (en : Bool) (ins : Array (Array (Option TV))) (t : ℕ)
    (st : Array ℕ × Option TV) : Array ℕ × Option TV :=
  let enabled := !en || (match spramInput ins 3 t with
    | some v => v.bits != 0 | none => false)
  match spramInput ins 0 t, spramInput ins 1 t, spramInput ins 2 t with
  | some a, some d, some we =>
    let addr := a.bits % depth
    if enabled then
      (if we.bits != 0 then st.1.set! addr d.bits else st.1,
       some ⟨spramInitialTy ins,st.1.getD addr 0⟩)
    else st
  | _,_,_ => (st.1,none)

/-- State after n input cycles, with initially zero memory and held read. -/
def spramState (depth : ℕ) (en : Bool) (ins : Array (Array (Option TV))) :
    ℕ → Array ℕ × Option TV
  | 0 => (Array.replicate depth 0,some ⟨spramInitialTy ins,0⟩)
  | t+1 => spramAdvance depth en ins t (spramState depth en ins t)

private theorem spram_fold (depth : ℕ) (en : Bool)
    (ins : Array (Array (Option TV))) (n : ℕ) :
    (List.range n).foldl (fun st t =>
      let enabled := !en || (match spramInput ins 3 t with
        | some v => v.bits != 0 | none => false)
      match spramInput ins 0 t, spramInput ins 1 t, spramInput ins 2 t with
      | some a,some d,some we =>
        let addr := a.bits % depth
        let r := st.1.getD addr 0
        if enabled then
          (if we.bits != 0 then st.1.set! addr d.bits else st.1,
           st.2.push (some ⟨spramInitialTy ins,r⟩))
        else (st.1,st.2.push (st.2.getD (t-1) (some ⟨spramInitialTy ins,0⟩)))
      | _,_,_ => (st.1,st.2.push none))
      (Array.replicate depth 0,#[]) =
    ((spramState depth en ins n).1,
      (List.range n).toArray.map fun t => (spramState depth en ins (t+1)).2) := by
  induction n with
  | zero => simp [spramState]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil]
    have hprev : ((List.range n).toArray.map fun t => (spramState depth en ins (t+1)).2).getD
        (n-1) (some ⟨spramInitialTy ins,0⟩) = (spramState depth en ins n).2 := by
      cases n with
      | zero => simp [spramState]
      | succ n => simp [Array.getD_eq_getD_getElem?]
    have harr : (List.range (n+1)).toArray.map (fun t => (spramState depth en ins (t+1)).2) =
        ((List.range n).toArray.map fun t => (spramState depth en ins (t+1)).2).push
          (spramState depth en ins (n+1)).2 := by
      apply Array.toList_inj.mp
      simp [List.range_succ]
    rw [List.range_succ] at harr
    rw [harr]
    rw [hprev]
    rw [show spramState depth en ins (n+1) =
      spramAdvance depth en ins n (spramState depth en ins n) from rfl]
    unfold spramAdvance
    cases ha : spramInput ins 0 n <;> cases hd : spramInput ins 1 n <;>
      cases hw : spramInput ins 2 n
    all_goals simp only
    all_goals split_ifs <;> rfl

/-- The actual library fold is exactly the optional state trace followed by its
unconditional read-latency pipeline. This includes missing inputs and enable stalls. -/
theorem spramSem_trace (depth lat : ℕ) (en : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    spramSem depth lat en ins T =
      #[(Array.range (T+1)).map fun t =>
        if t < lat then some ⟨spramInitialTy ins,0⟩
        else (((List.range (T+1)).toArray.map fun s =>
          (spramState depth en ins (s+1)).2).getD (t-lat) none)] := by
  have hf := spram_fold depth en ins (T+1)
  have hh := congrArg (fun st : Array ℕ × Array (Option TV) =>
    #[(Array.range (T+1)).map fun t => if t < lat then some ⟨spramInitialTy ins,0⟩
      else st.2.getD (t-lat) none]) hf
  convert hh using 1
  unfold spramSem
  congr 4

/-- Pointwise exact state-trace interface on any finite prefix. -/
theorem spramSem_trace_value (depth lat T t : ℕ) (en : Bool)
    (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    ((spramSem depth lat en ins T)[0]?.bind (·[t]?)).getD none =
      if t < lat then some ⟨spramInitialTy ins,0⟩
      else (spramState depth en ins (t-lat+1)).2 := by
  rw [spramSem_trace]
  simp [show t < T+1 by omega,Array.getD_eq_getD_getElem?,show t-lat < T+1 by omega]

/-- Memory of an always-writing cyclic port, using the actual Array.set! update. -/
def spramRingMemory (depth R : ℕ) (x : ℕ → ℕ) : ℕ → Array ℕ
  | 0 => Array.replicate depth 0
  | t+1 => (spramRingMemory depth R x t).set! (t%R) (x t)

@[simp] theorem spramRingMemory_size (depth R : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    (spramRingMemory depth R x t).size = depth := by
  induction t with
  | zero => simp [spramRingMemory]
  | succ t ih => simp [spramRingMemory,ih]

private theorem spram_mod_ne (R t k : ℕ) (hR : 0 < R) (hk : 0 < k) (hkR : k < R) :
    (t+k)%R ≠ t%R := by
  have hb := Nat.mod_lt t hR
  rw [← Nat.mod_add_mod]
  by_cases hsmall : t%R+k < R
  · rw [Nat.mod_eq_of_lt hsmall]
    omega
  · have hle : R ≤ t%R+k := by omega
    rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt (by omega : t%R+k-R < R)]
    omega

/-- Before writing at t%R, every cyclic slot contains its preceding tour's word,
or its initial zero if that slot has not yet been written. -/
theorem spramRingMemory_slot (depth R : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (x : ℕ → ℕ) (t j : ℕ) (hj : j < R) :
    (spramRingMemory depth R x t)[(t+j)%R]! =
      if t+j < R then 0 else x (t+j-R) := by
  induction t generalizing j with
  | zero => simp [spramRingMemory,Nat.mod_eq_of_lt hj,hj,show j < depth by omega]
  | succ t ih =>
    rw [spramRingMemory]
    by_cases hlast : j+1 = R
    · have he : t+1+j = t+R := by omega
      rw [he,Nat.add_mod_right,Array.getElem!_set!_self _ _ _
        (by rw [spramRingMemory_size]; exact lt_of_lt_of_le (Nat.mod_lt t hR) hdepth)]
      simp [show ¬ t+R < R by omega]
    · have hnext : j+1 < R := by omega
      have he : t+1+j = t+(j+1) := by omega
      rw [he,Array.getElem!_set!_ne _ _ _ _ (Ne.symm (spram_mod_ne R t (j+1) hR (by omega) hnext))]
      exact ih (j+1) hnext

/-- Read-before-write at the cyclic address yields a delay of exactly R samples. -/
theorem spramRingMemory_read (depth R : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (x : ℕ → ℕ) (t : ℕ) :
    (spramRingMemory depth R x t).getD (t%R) 0 = delayed R 0 x t := by
  have h := spramRingMemory_slot depth R hR hdepth x t 0 hR
  by_cases ht : t < R
  · simpa [Array.getElem!_eq_getD,delayed,ht,Nat.not_le.mpr ht] using h
  · simpa [Array.getElem!_eq_getD,delayed,ht,Nat.le_of_not_gt ht] using h

/-- On a finite valid synchronous prefix, the actual RAM memory follows the
cyclic Array.set! recurrence. Data bits are stored without masking. -/
theorem spramState_sync_ring_memory (depth R T : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (addrTy : Ty) (we : ℕ → TV)
    (ha : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨addrTy,s%R⟩)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (hw : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some (we s))
    (hwe : ∀ s ≤ T, (we s).bits ≠ 0) (t : ℕ) (ht : t ≤ T+1) :
    (spramState depth false ins t).1 = spramRingMemory depth R x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t ≤ T := by omega
    have hadr : t%R < depth := lt_of_lt_of_le (Nat.mod_lt t hR) hdepth
    simp [spramState,spramAdvance,spramInput_eq_sample,ha t ht',hx t ht',hw t ht',
      hwe t ht',Nat.mod_eq_of_lt hadr,ih (by omega),spramRingMemory]

/-- The actual synchronous port reads the old word before replacing it. -/
theorem spramState_sync_ring_read (depth R T : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (addrTy : Ty) (we : ℕ → TV)
    (ha : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨addrTy,s%R⟩)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (hw : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some (we s))
    (hwe : ∀ s ≤ T, (we s).bits ≠ 0) (t : ℕ) (ht : t ≤ T) :
    (spramState depth false ins (t+1)).2 = some ⟨ty,delayed R 0 x t⟩ := by
  have hty : spramInitialTy ins = ty := by
    simp [spramInitialTy,spramInput_eq_sample,hx 0 (by omega)]
  have hadr : t%R < depth := lt_of_lt_of_le (Nat.mod_lt t hR) hdepth
  have hmem := spramState_sync_ring_memory depth R T hR hdepth ins ty x addrTy we
    ha hx hw hwe t (by omega)
  rw [spramState]
  simp only [spramAdvance,spramInput_eq_sample,ha t ht,hx t ht,hw t ht,
    Bool.not_false,Bool.true_or,↓reduceIte,Nat.mod_eq_of_lt hadr,hty]
  rw [hmem,spramRingMemory_read depth R hR hdepth x t]

/-- Actual synchronous ring-buffer semantics: R words of read-before-write
storage plus L cycles of output latency. Only the supplied finite prefix is assumed. -/
theorem spramSem_sync_ring_value (depth R L T t : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (addrTy : Ty) (we : ℕ → TV)
    (ha : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨addrTy,s%R⟩)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (hw : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some (we s))
    (hwe : ∀ s ≤ T, (we s).bits ≠ 0) (ht : t ≤ T) :
    ((spramSem depth L false ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (R+L) 0 x t⟩ := by
  rw [spramSem_trace_value depth L T t false ins ht]
  have hty : spramInitialTy ins = ty := by
    simp [spramInitialTy,spramInput_eq_sample,hx 0 (by omega)]
  by_cases htL : t < L
  · simp [htL,hty,delayed,show ¬ R+L ≤ t by omega]
  · rw [ite_eq_right htL,spramState_sync_ring_read depth R T hR hdepth ins ty x addrTy we
      ha hx hw hwe (t-L) (by omega)]
    have hd : delayed R 0 x (t-L) = delayed (R+L) 0 x t := by
      simp only [delayed]
      by_cases hsum : R+L ≤ t
      · rw [ite_eq_left hsum,ite_eq_left (by omega : R ≤ t-L)]
        congr 1
        omega
      · rw [ite_eq_right hsum,ite_eq_right (by omega : ¬ R ≤ t-L)]
    rw [hd]

/-- Complete finite output array of an always-writing synchronous cyclic RAM. -/
theorem spramSem_sync_ring (depth R L T : ℕ) (hR : 0 < R) (hdepth : R ≤ depth)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (addrTy : Ty) (we : ℕ → TV)
    (ha : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨addrTy,s%R⟩)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (hw : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some (we s))
    (hwe : ∀ s ≤ T, (we s).bits ≠ 0) :
    spramSem depth L false ins T =
      #[(Array.range (T+1)).map fun t => some ⟨ty,delayed (R+L) 0 x t⟩] := by
  rw [spramSem_trace]
  apply congrArg (fun a : Array (Option TV) => #[a])
  apply Array.map_congr_left
  intro t ht
  have ht' : t ≤ T := by simp at ht; omega
  have h := spramSem_sync_ring_value depth R L T t hR hdepth ins ty x addrTy we
    ha hx hw hwe ht'
  rw [spramSem_trace] at h
  simpa [show t < T+1 by omega] using h

end Casper.Blocks

