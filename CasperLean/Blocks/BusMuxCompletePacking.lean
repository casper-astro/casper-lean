import CasperLean.Blocks.BusCreateComplete
namespace Casper.Blocks
open Casper.HW

/-- Independent optional packing: every input is required at this same clock,
with unsigned zero-binary-point output and MSB-first raw field concatenation. -/
def busPackOptional (samples : List (Option TV)) : Option TV := do
  let vs ← samples.mapM id
  pure ⟨{w:=(vs.map (·.ty.w)).sum},Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩

private theorem muxPack_sequence_map (xs : List (Option TV)) :
    (xs.map (fun v => v.map bcUnsigned)).mapM id =
      (xs.mapM id).map (fun vs => vs.map bcUnsigned) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [List.mapM_cons,ih]
    cases xs.mapM id <;> rfl

private theorem muxPack_sequence_length (xs : List (Option TV)) (vs : List TV)
    (h : xs.mapM id = some vs) : vs.length=xs.length := by
  induction xs generalizing vs with
  | nil => simp at h; cases h; rfl
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons] at h
    | some x =>
      cases hm : xs.mapM id with
      | none => simp [List.mapM_cons,hm] at h
      | some tail =>
        simp [List.mapM_cons,hm] at h
        cases h
        simpa using congrArg Nat.succ (ih tail hm)

private theorem muxPack_concat (N : ℕ) (vs : List TV) (hN : 2≤N) (hlen : vs.length=N) :
    (Prim.concat N).evalComb (vs.map bcUnsigned) =
      some ⟨{w:=(vs.map (·.ty.w)).sum},Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩ := by
  simp [Prim.evalComb,Prim.concatOk,bcUnsigned,List.map_map,Function.comp_def,hlen,hN]
  simpa [List.foldl_map,bcUnsigned] using
    bc_foldl_concat (vs.map fun v => (v.bits,v.ty.w)) 0

private def muxPackInput (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[q]?.bind (·[t]?)).getD none
private def muxPackUnsigned (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => do
    (Prim.reinterpret .unsigned 0).evalComb (← [(muxPackInput ins T q)[t]?.getD none].mapM id)
private def muxPackMany (N : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => do
    (Prim.concat N).evalComb (← ((List.range N).map fun q =>
      (muxPackUnsigned ins T q)[t]?.getD none).mapM id)

/-- Actual bus_create child for all optional samples, arbitrary widths and tags.
No present-output premise or fixed physical input-width assumption is needed. -/
theorem busCreate_optional_sample (N : ℕ) (hN : 0<N) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t≤T) :
    ((Netlist.sem fuel (busCreate N) ins T)[0]?.bind (·[t]?)).getD none =
      busPackOptional ((List.range N).map fun q => (ins[q]?.bind (·[t]?)).getD none) := by
  rw [busCreate_sem N hN fuel T ins]
  have ht' : t<T+1 := by omega
  by_cases h1 : N=1
  · subst N
    change (muxPackUnsigned ins T 0)[t]?.getD none = _
    simp [muxPackUnsigned,muxPackInput,ht',Prim.evalComb,busPackOptional]
    cases (ins[0]?.bind (·[t]?)).getD none <;> simp [Prim.evalComb,Casper.concat]
  · simp only [busCreateRunStreams,h1,↓reduceIte]
    change (muxPackMany N ins T)[t]?.getD none = _
    simp only [muxPackMany,Array.getElem?_map,List.getElem?_toArray,
      List.getElem?_range ht',Option.map_some,Option.getD_some]
    have hunsigned : (List.range N).map (fun q => (muxPackUnsigned ins T q)[t]?.getD none) =
        ((List.range N).map fun q => (ins[q]?.bind (·[t]?)).getD none).map
          (fun v => v.map bcUnsigned) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro q _
      simp [muxPackUnsigned,muxPackInput,ht',Prim.evalComb,bcUnsigned]
      cases (ins[q]?.bind (·[t]?)).getD none <;> rfl
    rw [hunsigned,muxPack_sequence_map]
    unfold busPackOptional
    cases hm : (((List.range N).map fun q => (ins[q]?.bind (·[t]?)).getD none).mapM id) with
    | none => rfl
    | some vs =>
      simp only [Option.map_some,Option.bind_some,Option.pure_def]
      exact muxPack_concat N vs (by omega)
        (by simpa using muxPack_sequence_length _ vs hm)

def busOptionalFits : Option TV → Prop
  | none => True
  | some v => v.bits < 2^v.ty.w

private theorem muxPack_sequence_fits (xs : List (Option TV)) (vs : List TV)
    (h : xs.mapM id = some vs) (hx : ∀ x∈xs,busOptionalFits x) :
    ∀ v∈vs,v.bits<2^v.ty.w := by
  induction xs generalizing vs with
  | nil => simp at h; cases h; simp
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons] at h
    | some x =>
      cases hm : xs.mapM id with
      | none => simp [List.mapM_cons,hm] at h
      | some tail =>
        simp [List.mapM_cons,hm] at h
        cases h
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hx (some v) (by simp)
        · exact ih tail hm (by intro a ha; apply hx a; simp [ha]) v hv

theorem busPackOptional_fits (xs : List (Option TV)) (hx : ∀ x∈xs,busOptionalFits x) :
    busOptionalFits (busPackOptional xs) := by
  unfold busPackOptional
  cases hs : xs.mapM id with
  | none => trivial
  | some vs =>
    have hv := muxPack_sequence_fits xs vs hs hx
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,busOptionalFits]
    have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
      intro p hp
      obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hp
      exact hv v hv'
    simpa [List.map_map,Function.comp_def] using Casper.concat_lt _ hf

theorem busPackOptional_canonical (xs : List (Option TV)) :
    match busPackOptional xs with
    | none => True
    | some v => v.ty.arith=.unsigned ∧ v.ty.bp=0 ∧ v.ty.bool=false := by
  unfold busPackOptional
  cases xs.mapM id <;> simp

end Casper.Blocks
