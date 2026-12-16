/- Read-only execution of the existing dual-port RAM stream semantics. -/
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RegisteredCombLemmas

namespace Casper.HW.Netlist
open Casper.Fixed

def dpramReadSample (ins : Array (Array (Option TV))) (k t : ℕ) : Option TV :=
  (ins.getD k #[]).getD t none

theorem dpramReadSample_eq (ins : Array (Array (Option TV))) (k t : ℕ) :
    dpramReadSample ins k t = (ins[k]?.bind (·[t]?)).getD none := by
  cases h : ins[k]? <;> simp [dpramReadSample,Array.getD_eq_getD_getElem?,h]

/-- Both addresses are valid and every required write input is present with
write enable low. Address and unused data metadata may vary each cycle. -/
structure DpramReadOnlyPrefix (depth : ℕ) (bramPorts : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (a b : ℕ → ℕ) : Prop where
  addrA : ∀ t≤T, ∃ v, dpramReadSample ins 0 t=some v ∧ v.ty.bp=0 ∧ v.bits=a t
  addrB : ∀ t≤T, ∃ v, dpramReadSample ins 3 t=some v ∧ v.ty.bp=0 ∧ v.bits=b t
  boundA : ∀ t≤T, a t<depth
  boundB : ∀ t≤T, b t<depth
  dataA : ∀ t≤T, ∃ v, dpramReadSample ins 1 t=some v
  writeA : ∀ t≤T, ∃ v, dpramReadSample ins 2 t=some v ∧ v.bits%2=0
  dataB : bramPorts=true → ∀ t≤T, ∃ v, dpramReadSample ins 4 t=some v
  writeB : bramPorts=true → ∀ t≤T, ∃ v, dpramReadSample ins 5 t=some v ∧ v.bits%2=0

private abbrev DpramReadState := Array ℕ × Array (Option TV) × Array (Option TV)

/-- The source's step, extracted without changing its validation or collision logic. -/
private def dpramSourceStep (depth : ℕ) (ty : Ty) (bramPorts : Bool)
    (ins : Array (Array (Option TV))) (st : DpramReadState) (t : ℕ) : DpramReadState :=
  let get (j : ℕ) := dpramReadSample ins j t
  let (mem, ra, rb) := st
  let port (mem : Array ℕ) (ja jd jw : ℕ) (hasW : Bool) : Option (Array ℕ × TV) := do
    let a ← get ja
    if a.ty.bp ≠ 0 ∨ a.bits ≥ depth then none
    let mem' ← if hasW then do
        let d ← get jd
        let we ← get jw
        pure (if we.bits % 2 = 1 then mem.set! a.bits (d.bits % 2 ^ ty.w) else mem)
      else pure mem
    pure (mem', ⟨ty, mem'.getD a.bits 0⟩)
  let wr (ja jw : ℕ) (hasW : Bool) : Option ℕ := do
    if ¬ hasW then none
    let we ← get jw
    if we.bits % 2 = 1 then (get ja).map (·.bits) else none
  let addr (ja : ℕ) : Option ℕ := (get ja).map (·.bits)
  let collB := bramPorts ∧ (wr 0 2 true).isSome ∧ wr 0 2 true = addr 3
  let collA := bramPorts ∧ (wr 3 5 bramPorts).isSome ∧ wr 3 5 bramPorts = addr 0
  match port mem 0 1 2 true with
  | none => (mem, ra.push none, rb.push none)
  | some (mem1, va) =>
    let va := if collA then none else some va
    match port mem1 3 4 5 bramPorts with
    | none => (mem1, ra.push va, rb.push none)
    | some (mem2, vb) => (mem2, ra.push va, rb.push (if collB then none else some vb))

private theorem dpramSourceStep_readOnly (depth : ℕ) (ty : Ty) (bramPorts : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (a b : ℕ → ℕ)
    (H : DpramReadOnlyPrefix depth bramPorts ins T a b)
    (mem : Array ℕ) (ra rb : Array (Option TV)) (t : ℕ) (ht : t≤T) :
    dpramSourceStep depth ty bramPorts ins (mem,ra,rb) t =
      (mem,ra.push (some ⟨ty,mem.getD (a t) 0⟩),rb.push (some ⟨ty,mem.getD (b t) 0⟩)) := by
  obtain ⟨va,hva,hba,hvaBits⟩ := H.addrA t ht
  obtain ⟨vb,hvb,hbb,hvbBits⟩ := H.addrB t ht
  obtain ⟨da,hda⟩ := H.dataA t ht
  obtain ⟨wa,hwa,hwaBits⟩ := H.writeA t ht
  have ha : ¬depth≤a t := Nat.not_le_of_gt (H.boundA t ht)
  have hb : ¬depth≤b t := Nat.not_le_of_gt (H.boundB t ht)
  cases hm : bramPorts
  · simp [dpramSourceStep,hva,hvb,hba,hbb,hvaBits,hvbBits,ha,hb,hda,hwa,hwaBits]
  · obtain ⟨db,hdb⟩ := H.dataB hm t ht
    obtain ⟨wb,hwb,hwbBits⟩ := H.writeB hm t ht
    simp [dpramSourceStep,hva,hvb,hba,hbb,hvaBits,hvbBits,ha,hb,hda,hwa,hwaBits,hdb,hwb,hwbBits]

private theorem dpramSourceFold_readOnly (depth : ℕ) (ty : Ty) (bramPorts : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (a b : ℕ → ℕ)
    (H : DpramReadOnlyPrefix depth bramPorts ins T a b) (mem : Array ℕ)
    (n : ℕ) (hn : n≤T+1) :
    (List.range n).foldl (dpramSourceStep depth ty bramPorts ins) (mem,#[],#[]) =
      (mem,(Array.range n).map (fun t => some (⟨ty,mem.getD (a t) 0⟩ : TV)),
        (Array.range n).map (fun t => some (⟨ty,mem.getD (b t) 0⟩ : TV))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih (by omega)]
    rw [dpramSourceStep_readOnly depth ty bramPorts ins T a b H mem _ _ n (by omega)]
    simp [Array.range_succ]

/-- Full two-port read-only streams of the original `dpramSem`, for either port layout.
The initialized contents remain exact raw words; no Float/numerical oracle is introduced. -/
theorem dpramSem_readOnly (depth lat : ℕ) (ty : Ty) (init : Array ℕ) (bramPorts : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (a b : ℕ → ℕ)
    (H : DpramReadOnlyPrefix depth bramPorts ins T a b) :
    dpramSem depth lat ty init bramPorts ins T =
      #[(Array.range (T+1)).map (fun t => some (⟨ty,delayed lat 0 (fun u => init.getD (a u) 0) t⟩ : TV)),
        (Array.range (T+1)).map (fun t => some (⟨ty,delayed lat 0 (fun u => init.getD (b u) 0) t⟩ : TV))] := by
  let mem := (Array.range depth).map fun i => init.getD i 0
  let reg (r : Array (Option TV)) := (Array.range (T+1)).map fun t =>
    if t<lat then some (⟨ty,0⟩ : TV) else r.getD (t-lat) none
  change (let st := (List.range (T+1)).foldl (dpramSourceStep depth ty bramPorts ins) (mem,#[],#[])
    #[reg st.2.1,reg st.2.2]) = _
  rw [dpramSourceFold_readOnly depth ty bramPorts ins T a b H mem (T+1) (by omega)]
  have hr (x : ℕ → ℕ) (hx : ∀ t≤T, x t<depth) :
      reg ((Array.range (T+1)).map (fun t => some (⟨ty,mem.getD (x t) 0⟩ : TV))) =
        (Array.range (T+1)).map (fun t => some (⟨ty,delayed lat 0 (fun u => init.getD (x u) 0) t⟩ : TV)) := by
    apply Array.ext
    · simp [reg]
    · intro t ht ht'
      have htime : t<T+1 := by simpa [reg] using ht
      by_cases hlat : lat≤t
      · have haddr := hx (t-lat) (by omega)
        simp [reg,mem,delayed,hlat,show ¬t<lat by omega,
          show t-lat<T+1 by omega,haddr,Array.getD_eq_getD_getElem?]
      · simp [reg,delayed,hlat,show t<lat by omega]
  simp only [hr a H.boundA,hr b H.boundB]

/-- A finite-prefix sample from either actual memory output, including zero register fill. -/
theorem dpramSem_readOnly_value (depth lat : ℕ) (ty : Ty) (init : Array ℕ) (bramPorts : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (a b : ℕ → ℕ)
    (H : DpramReadOnlyPrefix depth bramPorts ins T a b) (q t : ℕ) (hq : q<2) (ht : t≤T) :
    ((dpramSem depth lat ty init bramPorts ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed lat 0 (fun u => init.getD ((if q=0 then a else b) u) 0) t⟩ := by
  rw [dpramSem_readOnly depth lat ty init bramPorts ins T a b H]
  interval_cases q <;> simp [show t<T+1 by omega]

end Casper.HW.Netlist
