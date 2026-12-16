import CasperLean.Blocks.BusRelationalCompleteRun
namespace Casper.Blocks
open Casper.HW

def RelationalBoolean (x : Option TV) : Prop :=
  match x with
  | none => True
  | some v => v.ty={w:=1,bool:=true} ∧ v.bits<2 ∧ v.val=(v.bits:ℤ)

private theorem relationalServicedPredicate {α : Type} (P : α→Prop)
    (L : ℕ) (initial : α) (data : ℕ→α) (en : ℕ→Bool)
    (hi : P initial) (hx : ∀s,P (data s)) (t : ℕ) :
    P (servicedOutput L initial data en t) := by
  induction t generalizing L with
  | zero => cases L <;> simp [servicedOutput,admittedHistory,hi,hx]
  | succ t ih =>
    cases L with
    | zero => exact hx (t+1)
    | succ L =>
      rw [servicedOutput_succ_time]
      cases en t <;> simp [ih]

/-- Every optional numeric comparison is canonical Boolean0/1. -/
theorem busRelational_compare_boolean (r : BusRelation) (x y : Option TV) :
    RelationalBoolean (busRelationalCompareSample r x y) := by
  have hb (a b : TV) : r.bit a b≤1 := by have h:=r.bit_lt a b;omega
  cases x <;> cases y <;>
    simp [busRelationalCompareSample,RelationalBoolean,hb,TV.val,Casper.Fixed.ofBits]

/-- All six modes, all histories, both CE choices and every latency preserve the
canonical comparison width/type/binary point and raw bit/numeric bound. -/
theorem busRelational_lane_boolean (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q t : ℕ) : RelationalBoolean (busRelationalLaneSample r p ins q t) := by
  unfold busRelationalLaneSample
  cases he : p.en
  · exact busRelational_disabled_boolean r.relation p.latency t _ _
  · apply relationalServicedPredicate RelationalBoolean
    · exact ⟨rfl,by decide,by simp [TV.val,Casper.Fixed.ofBits]⟩
    · intro s;exact busRelational_compare_boolean r.relation _ _

private theorem relationalSequence (xs : List (Option TV))
    (hx : ∀x∈xs,RelationalBoolean x) (vs : List TV) (hs : xs.mapM id=some vs) :
    BusCreateInputs vs ∧ vs.length=xs.length ∧ ∀v∈vs,v.ty={w:=1,bool:=true} := by
  induction xs generalizing vs with
  | nil => simp at hs;subst vs;simp [BusCreateInputs]
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons] at hs
    | some v =>
      cases ht : xs.mapM id with
      | none => simp [List.mapM_cons,ht] at hs
      | some tail =>
        simp [List.mapM_cons,ht] at hs;subst vs
        have hv := hx (some v) (by simp)
        have hh := ih (by intro x hx';exact hx x (by simp [hx'])) tail ht
        refine ⟨?_,by simp [hh.2.1],?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨by rw [hv.1];decide,by simpa [hv.1] using hv.2.1⟩
          · exact hh.1 z hz
        · intro z hz;rcases List.mem_cons.mp hz with rfl | hz
          · exact hv.1
          · exact hh.2.2 z hz

/-- Independent packed-word contract for all optional histories. If any lane is
absent the public sample is absent. Otherwise every ordered comparison word is
recovered, the exact output width is N and numeric decoding is unsigned BP0. -/
theorem busRelational_data_word (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (t : ℕ) :
    let samples := (List.range r.components).map fun q=>busRelationalLaneSample r p ins q t
    match samples.mapM id with
    | none => busRelationalDataSample r p ins t=none
    | some vs => ∃ y,busRelationalDataSample r p ins t=some y ∧ BusCreateWord vs y ∧
        y.ty={w:=r.components} ∧ y.bits<2^r.components ∧ y.val=(y.bits:ℤ) ∧
        ∀v∈vs,v.ty={w:=1,bool:=true} := by
  let samples := (List.range r.components).map fun q=>busRelationalLaneSample r p ins q t
  have hall : ∀x∈samples,RelationalBoolean x := by
    intro x hx;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hx
    exact busRelational_lane_boolean r p ins q t
  change match samples.mapM id with
    | none => busPackOptional samples=none
    | some vs => ∃ y,busPackOptional samples=some y ∧ BusCreateWord vs y ∧
        y.ty={w:=r.components} ∧ y.bits<2^r.components ∧ y.val=(y.bits:ℤ) ∧
        ∀v∈vs,v.ty={w:=1,bool:=true}
  cases hs : samples.mapM id with
  | none => simp [busPackOptional,hs]
  | some vs =>
    have hvs := relationalSequence samples hall vs hs
    have hw : (vs.map (·.ty.w)).sum=r.components := by
      have hm : vs.map (·.ty.w)=List.replicate vs.length 1 := by
        apply List.ext_getElem
        · simp
        · intro i hi hi'
          simp only [List.getElem_map,List.getElem_replicate]
          have hi0 : i<vs.length := by simpa using hi
          rw [hvs.2.2 (vs[i]'hi0) (List.getElem_mem hi0)]
      rw [hm];simpa [samples] using hvs.2.1
    have hp := busCreate_word_pack vs hvs.1
    refine ⟨_,by simp [busPackOptional,hs],hp,?_,?_,hp.2.2.2,hvs.2.2⟩
    · simpa [hw] using hp.1
    · simpa [hw] using hp.2.1

/-- Exact fine-binary-point comparison covers arbitrary signedness/BP formats,
including negative binary points; the primitive's dispatch is not the spec. -/
theorem busRelational_numeric (r : BusRelation) (x y : TV) :
    busRelationalCompareSample r (some x) (some y)=some ⟨{w:=1,bool:=true},
      if r.test (x.val*2^(max x.ty.bp y.ty.bp-x.ty.bp).toNat)
        (y.val*2^(max x.ty.bp y.ty.bp-y.ty.bp).toNat) then 1 else 0⟩ :=
  busRelational_compare_numeric r x y
end Casper.Blocks
