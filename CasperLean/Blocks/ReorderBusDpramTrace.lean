/- Horizon-independent trace and finite-prefix laws for the original dual-port helper. -/
import CasperLean.Blocks.ReorderBusDpramTraceCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def rbdTraceStep (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (st : Array ℕ × Array (Option TV) × Array (Option TV))
    (t : ℕ) : Array ℕ × Array (Option TV) × Array (Option TV) :=
  (reorderDpramStep init ty fan ins t st.1,
   st.2.1.push (reorderDpramReadAFrom init ty fan ins t st.1),
   st.2.2.push (reorderDpramReadBFrom init ty ins t st.1))

private theorem rbdTraceFold (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (n : ℕ) :
    (List.range n).foldl (rbdTraceStep init ty fan ins) (init.toArray,#[],#[]) =
      (reorderDpramMemory init ty fan ins n,
       (Array.range n).map (reorderDpramReadA init ty fan ins),
       (Array.range n).map (reorderDpramReadB init ty fan ins)) := by
  induction n with
  | zero => simp [reorderDpramMemory]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    simp [rbdTraceStep,reorderDpramMemory,reorderDpramReadA,reorderDpramReadB,Array.range_succ]

private def rbdHDelay (fan : ℕ) (ins : Array (Array (Option TV))) (T j : ℕ) :
    Array (Option TV) :=
  (Array.range (T+1)).map fun t =>
    if t<fan then (reorderDpramInput ins j 0).map fun v => {v with bits := 0}
    else reorderDpramInput ins j (t-fan)

private theorem rbdHDelay_sample (fan : ℕ) (ins : Array (Array (Option TV)))
    (T j t : ℕ) (ht : t≤T) :
    (rbdHDelay fan ins T j).getD t none = reorderDpramDelay fan ins j t := by
  simp [rbdHDelay,reorderDpramDelay,show t<T+1 by omega,Array.getD_eq_getD_getElem?]

private def rbdHStep (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (st : Array ℕ × Array (Option TV) × Array (Option TV))
    (t : ℕ) : Array ℕ × Array (Option TV) × Array (Option TV) :=
  let (mem,ra,rb) := st
  let rdB := (reorderDpramInput ins 3 t).map fun b => (⟨ty,mem.getD (b.bits % init.length) 0⟩ : TV)
  match (rbdHDelay fan ins T 0).getD t none, reorderDpramInput ins 1 t,
      (rbdHDelay fan ins T 2).getD t none with
  | some a, some d, some w =>
      let rdA : TV := ⟨ty,mem.getD (a.bits % init.length) 0⟩
      let mem' := if w.bits != 0 then mem.set! (a.bits % init.length) (d.bits % 2^ty.w) else mem
      (mem',ra.push (some rdA),rb.push rdB)
  | _,_,_ => (mem,ra.push none,rb.push rdB)

private theorem rbdHStep_eq (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t≤T)
    (st : Array ℕ × Array (Option TV) × Array (Option TV)) :
    rbdHStep init ty fan ins T st t = rbdTraceStep init ty fan ins st t := by
  cases st with
  | mk mem rs =>
    cases rs with
    | mk ra rb =>
      simp only [rbdHStep,rbdTraceStep,rbdHDelay_sample fan ins T 0 t ht,
        rbdHDelay_sample fan ins T 2 t ht]
      unfold reorderDpramStep reorderDpramReadAFrom reorderDpramReadBFrom
      cases reorderDpramDelay fan ins 0 t <;>
        cases reorderDpramInput ins 1 t <;>
        cases reorderDpramDelay fan ins 2 t <;> rfl

private theorem rbdHFold (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (T n : ℕ) (hn : n≤T+1) :
    (List.range n).foldl (rbdHStep init ty fan ins T) (init.toArray,#[],#[]) =
    (List.range n).foldl (rbdTraceStep init ty fan ins) (init.toArray,#[],#[]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_append,ih (by omega)]
    simp only [List.foldl_cons,List.foldl_nil]
    exact rbdHStep_eq init ty fan ins T n (by omega) _

/-- Full, exact two-port semantics of the source helper for arbitrary optional
streams, raw words, changing types and possibly empty initialization. -/
theorem busDpramSem_trace (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    busDpramSem init ty bram fan ins T =
      #[(Array.range (T+1)).map (reorderDpramOutput init ty bram fan ins 0),
        (Array.range (T+1)).map (reorderDpramOutput init ty bram fan ins 1)] := by
  let st := (List.range (T+1)).foldl (rbdHStep init ty fan ins T) (init.toArray,#[],#[])
  change #[((Array.range (T+1)).map fun t => if t<bram then some ⟨ty,0⟩ else st.2.1.getD (t-bram) none),
    ((Array.range (T+1)).map fun t => if t<bram then some ⟨ty,0⟩ else st.2.2.getD (t-bram) none)] = _
  dsimp only [st]
  rw [rbdHFold init ty fan ins T (T+1) (by omega),rbdTraceFold]
  have hout (q : ℕ) (r : ℕ → Option TV)
      (hr : ∀ t, reorderDpramOutput init ty bram fan ins q t =
        if t<bram then some ⟨ty,0⟩ else r (t-bram)) :
      ((Array.range (T+1)).map fun t => if t<bram then some ⟨ty,0⟩ else
        ((Array.range (T+1)).map r).getD (t-bram) none) =
      (Array.range (T+1)).map (reorderDpramOutput init ty bram fan ins q) := by
    apply Array.map_congr_left
    intro t ht
    have htime : t<T+1 := by simpa using ht
    rw [hr]
    by_cases hl : t<bram
    · simp [hl]
    · simp [hl,show t-bram<T+1 by omega,Array.getD_eq_getD_getElem?]
  rw [hout 0 (reorderDpramReadA init ty fan ins) (by intro t; simp [reorderDpramOutput]),
    hout 1 (reorderDpramReadB init ty fan ins) (by intro t; simp [reorderDpramOutput])]

/-- A sampled source output is the corresponding horizon-free trace. -/
theorem busDpramSem_sample (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins : Array (Array (Option TV))) (T q t : ℕ) (hq : q<2) (ht : t≤T) :
    ((busDpramSem init ty bram fan ins T)[q]?.bind (·[t]?)).getD none =
      reorderDpramOutput init ty bram fan ins q t := by
  rw [busDpramSem_trace]
  interval_cases q <;> simp [show t<T+1 by omega]

/-- Before the front write-enable register fills, no write occurs even if its
cycle-zero input is absent or carries arbitrary metadata and raw bits. -/
theorem reorderDpramStep_fan_startup (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) (ht : t<fan) (mem : Array ℕ) :
    reorderDpramStep init ty fan ins t mem = mem := by
  simp only [reorderDpramStep,reorderDpramDelay,ht,↓reduceIte]
  cases reorderDpramInput ins 0 0 <;> cases reorderDpramInput ins 1 t <;>
    cases reorderDpramInput ins 2 0 <;> simp

/-- Initial memory is preserved up to and including the front-register fill. -/
theorem reorderDpramMemory_fan_startup (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) (ht : t≤fan) :
    reorderDpramMemory init ty fan ins t = init.toArray := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [reorderDpramMemory,reorderDpramStep_fan_startup init ty fan ins t (by omega),
      ih (by omega)]

/-- Front-register samples depend only on the corresponding finite input prefix. -/
theorem reorderDpramDelay_prefix (fan : ℕ) (ins other : Array (Array (Option TV)))
    (T j t : ℕ) (ht : t≤T)
    (H : ∀ s≤T, reorderDpramInput ins j s = reorderDpramInput other j s) :
    reorderDpramDelay fan ins j t = reorderDpramDelay fan other j t := by
  unfold reorderDpramDelay
  by_cases h : t<fan
  · simp [h,H 0 (by omega)]
  · simp [h,H (t-fan) (by omega)]

/-- The source memory state depends only on physical inputs through the last
completed cycle. This also covers empty RAM and arbitrary changing types. -/
theorem reorderDpramMemory_prefix (init : List ℕ) (ty : Ty) (fan : ℕ)
    (ins other : Array (Array (Option TV))) (T : ℕ)
    (H : ∀ j<4, ∀ s≤T, reorderDpramInput ins j s = reorderDpramInput other j s)
    (t : ℕ) (ht : t≤T+1) :
    reorderDpramMemory init ty fan ins t = reorderDpramMemory init ty fan other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [reorderDpramMemory,reorderDpramMemory,ih (by omega)]
    unfold reorderDpramStep
    rw [reorderDpramDelay_prefix fan ins other T 0 t (by omega) (H 0 (by omega)),
      H 1 (by omega) t (by omega),
      reorderDpramDelay_prefix fan ins other T 2 t (by omega) (H 2 (by omega))]

/-- Both registered physical output samples are stable under finite input-prefix
replacement, independently of samples after the horizon. -/
theorem reorderDpramOutput_prefix (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins other : Array (Array (Option TV))) (T : ℕ)
    (H : ∀ j<4, ∀ s≤T, reorderDpramInput ins j s = reorderDpramInput other j s)
    (q t : ℕ) (ht : t≤T) :
    reorderDpramOutput init ty bram fan ins q t =
      reorderDpramOutput init ty bram fan other q t := by
  unfold reorderDpramOutput
  by_cases hb : t<bram
  · simp [hb]
  · simp only [hb,↓reduceIte]
    have hm := reorderDpramMemory_prefix init ty fan ins other T H (t-bram) (by omega)
    have ha := reorderDpramDelay_prefix fan ins other T 0 (t-bram) (by omega) (H 0 (by omega))
    have hw := reorderDpramDelay_prefix fan ins other T 2 (t-bram) (by omega) (H 2 (by omega))
    by_cases hq : q=0
    · simp only [hq,↓reduceIte,reorderDpramReadA,reorderDpramReadAFrom,hm,ha,hw,
        H 1 (by omega) (t-bram) (by omega)]
    · simp only [hq,↓reduceIte,reorderDpramReadB,reorderDpramReadBFrom,hm,
        H 3 (by omega) (t-bram) (by omega)]

/-- Complete finite-horizon arrays agree when the four input prefixes agree. -/
theorem busDpramSem_prefix (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins other : Array (Array (Option TV))) (T : ℕ)
    (H : ∀ j<4, ∀ s≤T, reorderDpramInput ins j s = reorderDpramInput other j s) :
    busDpramSem init ty bram fan ins T = busDpramSem init ty bram fan other T := by
  rw [busDpramSem_trace,busDpramSem_trace]
  have heq (q : ℕ) : (Array.range (T+1)).map (reorderDpramOutput init ty bram fan ins q) =
      (Array.range (T+1)).map (reorderDpramOutput init ty bram fan other q) := by
    apply Array.map_congr_left
    intro t ht
    apply reorderDpramOutput_prefix init ty bram fan ins other T H q t
    simpa using ht
  rw [heq 0,heq 1]

/-- The same sampled output is obtained even when the two semantic calls use
different horizons, provided each contains the observed cycle. -/
theorem busDpramSem_sample_prefix (init : List ℕ) (ty : Ty) (bram fan : ℕ)
    (ins other : Array (Array (Option TV))) (T T' q t : ℕ) (hq : q<2) (ht : t≤T)
    (ht' : t≤T')
    (H : ∀ j<4, ∀ s≤t, reorderDpramInput ins j s = reorderDpramInput other j s) :
    ((busDpramSem init ty bram fan ins T)[q]?.bind (·[t]?)).getD none =
      ((busDpramSem init ty bram fan other T')[q]?.bind (·[t]?)).getD none := by
  rw [busDpramSem_sample init ty bram fan ins T q t hq ht,
    busDpramSem_sample init ty bram fan other T' q t hq ht']
  exact reorderDpramOutput_prefix init ty bram fan ins other t H q t (by omega)

end Casper.Blocks
