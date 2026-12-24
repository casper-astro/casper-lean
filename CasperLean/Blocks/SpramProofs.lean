/- Exact optional SPRAM state trace and read-before-write cyclic-buffer law. -/
import CasperLean.Blocks.BusDelayCompleteOptional
import CasperLean.Core.EvalLemmas

namespace Casper.Blocks
open Casper.HW

@[simp] theorem spramEnabled_no_en (ins : Array (Array (Option TV))) (t : ℕ) :
    spramEnabled false ins t = true := rfl

theorem spramInput_eq_sample (ins : Array (Array (Option TV))) (j t : ℕ) :
    spramInput ins j t = (ins[j]?.bind (·[t]?)).getD none := by
  cases h : ins[j]? <;> simp [spramInput,Array.getD_eq_getD_getElem?,h]

/-- State after n input cycles, with initially zero memory and held read. -/
def spramState (depth : ℕ) (en : Bool) (ins : Array (Array (Option TV))) :
    ℕ → Array ℕ × Option TV
  | 0 => (Array.replicate depth 0,some ⟨spramInitialTy ins,0⟩)
  | t+1 => spramAdvance depth en ins t (spramState depth en ins t)

/-- Queue index j is the (lat-j)th most recent admitted read, with typed zero fill. -/
private def spramQueue (lat : ℕ) (z : Option TV) (rd : ℕ → Option TV)
    (go : ℕ → Bool) (t : ℕ) :=
  (Array.range lat).map fun j => servicedOutput (lat-j) z rd go t

private theorem spramQueue_init (lat : ℕ) (z : Option TV) (rd : ℕ → Option TV)
    (go : ℕ → Bool) :
    spramQueue lat z rd go 0 = Array.replicate lat z := by
  apply Array.ext
  · simp [spramQueue]
  · intro j hj _
    simp only [spramQueue, Array.size_map, Array.size_range] at hj
    simp [spramQueue, servicedOutput, Nat.sub_ne_zero_of_lt hj, admittedHistory]

private theorem spramQueue_step (lat : ℕ) (z : Option TV) (rd : ℕ → Option TV)
    (go : ℕ → Bool) (t : ℕ) :
    spramShift lat (go t) (spramQueue lat z rd go t) (rd t) =
      spramQueue lat z rd go (t+1) := by
  cases lat with
  | zero => simp [spramShift, spramQueue]
  | succ L =>
    apply Array.ext
    · cases go t <;> simp [spramShift, spramQueue]
    · intro j h h'
      simp only [spramQueue, Array.size_map, Array.size_range] at h'
      have hl : L+1-j = (L-j)+1 := by omega
      simp only [spramQueue, Array.getElem_map, Array.getElem_range, hl,
        servicedOutput_succ_time]
      by_cases he : go t = true
      · simp [spramShift, he, Array.getElem_push]
        split
        · simp [show L+1-(1+j) = L-j by omega]
        · rename_i hn
          rw [show L-j = 0 by omega]
          rfl
      · simp [spramShift, he, hl]

/-- Unregistered observations retain the legacy latency-zero boundary. Only admitted
ones enter the queue, so an absent read on a stalled edge cannot poison a register. -/
def spramRead (depth : ℕ) (en : Bool) (ins : Array (Array (Option TV))) (t : ℕ) :=
  (spramState depth en ins (t+1)).2

private theorem spram_fold (depth lat : ℕ) (en : Bool)
    (ins : Array (Array (Option TV))) (n : ℕ) :
    let z : Option TV := some ⟨spramInitialTy ins, 0⟩
    let rd := spramRead depth en ins
    let go := spramEnabled en ins
    (List.range n).foldl (spramStep depth lat en ins)
        ((Array.replicate depth 0, z), Array.replicate lat z, #[]) =
      (spramState depth en ins n, spramQueue lat z rd go n,
        (Array.range n).map (servicedOutput lat z rd go)) := by
  dsimp only
  induction n with
  | zero => simp [spramState, spramQueue_init]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    have head (z : Option TV) (rd : ℕ → Option TV) (go : ℕ → Bool) :
        (if lat = 0 then rd n else (spramQueue lat z rd go n).getD 0 none) =
          servicedOutput lat z rd go n := by
      cases lat with
      | zero => rfl
      | succ L => simp [spramQueue, Array.getD_eq_getD_getElem?]
    rw [Array.range_succ, Array.map_append, Array.map_singleton, Array.append_singleton,
      ← head, ← spramQueue_step]
    rfl

/-- All optional outputs in admitted-edge time. For positive latency the history
excludes the current edge, including when it resumes a stalled pipeline. -/
theorem spramSem_trace (depth lat : ℕ) (en : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    spramSem depth lat en ins T =
      #[(Array.range (T+1)).map (servicedOutput lat (some ⟨spramInitialTy ins,0⟩)
        (spramRead depth en ins) (spramEnabled en ins))] := by
  simp only [spramSem, spram_fold]

theorem spramSem_trace_value (depth lat T t : ℕ) (en : Bool)
    (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    ((spramSem depth lat en ins T)[0]?.bind (·[t]?)).getD none =
      servicedOutput lat (some ⟨spramInitialTy ins,0⟩)
        (spramRead depth en ins) (spramEnabled en ins) t := by
  rw [spramSem_trace]
  simp [show t < T+1 by omega]

/-- A disabled edge freezes every positive latency, regardless of input presence. -/
theorem spramSem_stall (depth L T t : ℕ) (ins : Array (Array (Option TV)))
    (ht : t+1 ≤ T) (he : spramEnabled true ins t = false) :
    ((spramSem depth (L+1) true ins T)[0]?.bind (·[t+1]?)).getD none =
      ((spramSem depth (L+1) true ins T)[0]?.bind (·[t]?)).getD none := by
  rw [spramSem_trace_value _ _ _ _ _ _ ht, spramSem_trace_value _ _ _ _ _ _ (by omega),
    servicedOutput_succ_time, he]
  rfl

private theorem spram_no_en (depth lat t : ℕ) (ins : Array (Array (Option TV))) :
    servicedOutput lat (some ⟨spramInitialTy ins,0⟩)
        (spramRead depth false ins) (spramEnabled false ins) t =
      if t < lat then some ⟨spramInitialTy ins,0⟩
      else (spramState depth false ins (t-lat+1)).2 := by
  induction t generalizing lat with
  | zero => cases lat <;> rfl
  | succ t ih =>
    cases lat with
    | zero => rfl
    | succ lat =>
      rw [servicedOutput_succ_time, ite_eq_left (by rfl), ih]
      simp

/-- With no enable the original wall-clock trace holds for all optional inputs. -/
theorem spramSem_no_en_trace (depth lat : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    spramSem depth lat false ins T =
      #[(Array.range (T+1)).map fun t =>
        if t < lat then some ⟨spramInitialTy ins,0⟩
        else (spramState depth false ins (t-lat+1)).2] := by
  rw [spramSem_trace]
  exact congrArg (fun f => #[(Array.range (T+1)).map f])
    (funext fun t => spram_no_en depth lat t ins)

theorem spramSem_no_en_trace_value (depth lat T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    ((spramSem depth lat false ins T)[0]?.bind (·[t]?)).getD none =
      if t < lat then some ⟨spramInitialTy ins,0⟩
      else (spramState depth false ins (t-lat+1)).2 := by
  rw [spramSem_trace_value _ _ _ _ _ _ ht, spram_no_en]

/-- At latency one the queue agrees with the held read on complete stalled edges.
Enabled edges can admit an absent read. -/
theorem spramSem_lat1_trace_value (depth T t : ℕ) (en : Bool)
    (ins : Array (Array (Option TV))) (ht : t ≤ T)
    (hc : ∀ s < t, spramEnabled en ins s = false →
      ∃ a d w, spramInput ins 0 s = some a ∧ spramInput ins 1 s = some d ∧
        spramInput ins 2 s = some w) :
    ((spramSem depth 1 en ins T)[0]?.bind (·[t]?)).getD none =
      (spramState depth en ins t).2 := by
  rw [spramSem_trace_value _ _ _ _ _ _ ht]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [servicedOutput_succ_time]
    cases he : spramEnabled en ins t
    · obtain ⟨a,d,w,ha,hd,hw⟩ := hc t (by omega) he
      simp only [Bool.false_eq_true, ↓reduceIte, spramState, spramAdvance, ha, hd, hw, he]
      exact ih (by omega) (fun s hs => hc s (by omega))
    · rfl

/-- Reduced VMC se2/sd2 and se3/sd3 witness. Write 90, read it, then stall with a
conflicting write of 99. Both the in-flight 90 and the stored 90 must survive. -/
theorem spramSem_stall_witness :
    let v := fun n => some (⟨{w := 8}, n⟩ : TV)
    let ins := #[#[v 0, v 0, v 0, v 1, v 0, v 1, v 1, v 1],
                 #[v 90, v 0, v 99, v 0, v 0, v 0, v 0, v 0],
                 #[v 1, v 0, v 1, v 0, v 0, v 0, v 0, v 0],
                 #[v 1, v 1, v 0, v 1, v 1, v 1, v 1, v 1]]
    spramSem 2 2 true ins 7 = #[#[v 0, v 0, v 0, v 0, v 90, v 0, v 90, v 0]] ∧
    spramSem 2 3 true ins 7 = #[#[v 0, v 0, v 0, v 0, v 0, v 90, v 0, v 90]] := by
  decide +kernel

/-- Missing controls stall the queue. Only the enabled incomplete read admits none. -/
theorem spramSem_optional_witness :
    let v := fun n => some (⟨{w := 8}, n⟩ : TV)
    let ins := #[#[none, none, v 0, none], #[v 0, none, v 0, none],
                 #[none, none, v 0, none], #[none, v 1, v 1, v 0]]
    spramSem 2 1 true ins 4 = #[#[v 0, v 0, none, v 0, v 0]] := by
  decide +kernel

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
    simp [spramState,spramAdvance,spramEnabled,spramInput_eq_sample,ha t ht',hx t ht',hw t ht',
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
  simp only [spramAdvance,spramEnabled,spramInput_eq_sample,ha t ht,hx t ht,hw t ht,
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
  rw [spramSem_no_en_trace_value depth L T t ins ht]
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

