/- Exact optional read-before-write state for the source initialized SPRAM helper. -/
import CasperLean.Blocks.ReorderRunOrder2Write
import CasperLean.Blocks.SpramProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The source `spramInitSem` step, preserving its data-type-dependent initializer. -/
def rdoInitStep (depth : ℕ) (ins : Array (Array (Option TV))) (t : ℕ)
    (st : Array ℕ × Array (Option TV)) : Array ℕ × Array (Option TV) :=
  match spramInput ins 0 t, spramInput ins 1 t, spramInput ins 2 t with
  | some a, some d, some we =>
      let addr := a.bits % depth
      let r := st.1.getD addr 0
      let mem' := if we.bits != 0 then st.1.set! addr d.bits else st.1
      (mem',st.2.push (some ⟨spramInitialTy ins,r⟩))
  | _,_,_ => (st.1,st.2.push none)

/-- Memory after `t` source cycles and the full prefix of unregistered reads. -/
def rdoInitState (depth : ℕ) (init : Ty → List ℕ)
    (ins : Array (Array (Option TV))) : ℕ → Array ℕ × Array (Option TV)
  | 0 => ((Array.range depth).map fun k => (init (spramInitialTy ins)).getD k 0,#[])
  | t+1 => rdoInitStep depth ins t (rdoInitState depth init ins t)

theorem rdoInitState_reads_size (depth : ℕ) (init : Ty → List ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) :
    (rdoInitState depth init ins t).2.size=t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rdoInitState]
    unfold rdoInitStep
    cases spramInput ins 0 t <;> cases spramInput ins 1 t <;>
      cases spramInput ins 2 t <;> simp [ih]

theorem rdoInitState_fold (depth : ℕ) (init : Ty → List ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) :
    (List.range t).foldl (fun st u => rdoInitStep depth ins u st)
      ((Array.range depth).map fun k => (init (spramInitialTy ins)).getD k 0,#[]) =
      rdoInitState depth init ins t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ,List.foldl_append,ih]
    rfl

theorem rdoInitState_read_stable (depth : ℕ) (init : Ty → List ℕ)
    (ins : Array (Array (Option TV))) (n j : ℕ) (hj : j<n) :
    (rdoInitState depth init ins n).2[j]? =
      (rdoInitState depth init ins (j+1)).2[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j<n
    · have hs : (rdoInitState depth init ins (n+1)).2[j]? =
          (rdoInitState depth init ins n).2[j]? := by
        change (rdoInitStep depth ins n (rdoInitState depth init ins n)).2[j]? = _
        unfold rdoInitStep
        cases spramInput ins 0 n <;> cases spramInput ins 1 n <;>
          cases spramInput ins 2 n <;>
          simp [Array.getElem?_push,rdoInitState_reads_size,h,show j≠n by omega]
      rw [hs]
      exact ih h
    · have he : j=n := by omega
      subst j
      rfl

/-- The real initializer's output stream is the exact recursive memory trace. -/
theorem rdoInitSem_sample (depth L T t : ℕ) (init : Ty → List ℕ)
    (ins : Array (Array (Option TV))) (ht : t≤T) :
    ((spramInitSem depth L init ins T)[0]?.bind (·[t]?)).getD none =
      if t<L then some ⟨spramInitialTy ins,0⟩
      else (rdoInitState depth init ins (t-L+1)).2[t-L]?.getD none := by
  have hfold := rdoInitState_fold depth init ins (T+1)
  simp [spramInitSem,show t<T+1 by omega]
  by_cases hl : t<L
  · simp [hl,spramInitialTy,spramInput] <;> rfl
  · simp only [hl,↓reduceIte]
    rw [← rdoInitState_read_stable depth init ins (T+1) (t-L) (by omega)]
    convert congrArg (fun st : Array ℕ × Array (Option TV) => st.2[t-L]?.getD none) hfold using 1 <;>
      simp [rdoInitStep,spramInput,spramInitialTy] <;> rfl

end Casper.Blocks
