import CasperLean.Blocks.BusRelationalCompleteWord
namespace Casper.Blocks
open Casper.HW

/-- Legal input widths can exceed the summed source divisions. Every retained
mixed arithmetic/Boolean field then exists with exact metadata and bit identity. -/
theorem busRelational_operand_present (ls : List BusExpandCheckedLane)
    (hk : ∀l∈ls,l.val.kind≠.ignored) (q : ℕ) (hq : q<ls.length) (v : TV)
    (hw : (busExpandMixedWidths (ls.map Subtype.val)).sum≤v.ty.w) :
    ∃ y,busRelationalOperand ls q (some v)=some y ∧
      BusExpandFieldWord (busExpandMixedLane (ls.map Subtype.val) q)
        (busExpandMixedOffset (ls.map Subtype.val) q) v y := by
  have hq' : q<(ls.map Subtype.val).length := by simpa using hq
  have hf := (busExpand_offset_width_le (ls.map Subtype.val) q hq').trans hw
  have hn := hk ls[q] (List.getElem_mem _)
  have hkept : (busExpandMixedLane (ls.map Subtype.val) q).kind.kept=true := by
    simp only [busExpandMixedLane,List.getElem?_map,List.getElem?_eq_getElem hq,Option.map_some,Option.getD_some]
    cases h : ls[q].val.kind <;> simp_all [BusExpandMixedKind.kept]
  exact busExpand_field_present _ _ v hkept hf

private theorem relationalServicedPresent (L : ℕ) (initial : TV) (data : ℕ→Option TV)
    (en : ℕ→Bool) (t : ℕ) (hx : ∀s≤t,∃v,data s=some v) :
    ∃v,servicedOutput L (some initial) data en t=some v := by
  induction t generalizing L with
  | zero => cases L with
    | zero => exact hx 0 (by omega)
    | succ L => exact ⟨initial,rfl⟩
  | succ t ih =>
    cases L with
    | zero => exact hx (t+1) (by omega)
    | succ L =>
      rw [servicedOutput_succ_time]
      cases he : en t
      · exact ih (L+1) (by intro s hs;exact hx s (by omega))
      · exact ih L (by intro s hs;exact hx s (by omega))

/-- Input-only progress: arbitrary legal present source words, all six modes,
every latency, and arbitrary/missing CE history produce a present lane. -/
theorem busRelational_lane_progress (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q t : ℕ)
    (ha : ∀s≤t,∃v,busRelationalRaw ins 0 s=some v ∧
      (busExpandMixedWidths (r.a.map Subtype.val)).sum≤v.ty.w)
    (hb : ∀s≤t,∃v,busRelationalRaw ins 1 s=some v ∧
      (busExpandMixedWidths (r.b.map Subtype.val)).sum≤v.ty.w) :
    ∃y,busRelationalLaneSample r p ins q t=some y := by
  have hA (s : ℕ) (hs : s≤t) : ∃x,busRelationalOperandA r ins q s=some x := by
    obtain ⟨v,hv,hw⟩:=ha s hs
    obtain ⟨x,hx,_⟩:=busRelational_operand_present r.a r.aKept (q%r.a.length)
      (Nat.mod_lt _ r.aNonempty) v hw
    exact ⟨x,by simpa [busRelationalOperandA,hv] using hx⟩
  have hB (s : ℕ) (hs : s≤t) : ∃y,busRelationalOperandB r ins q s=some y := by
    obtain ⟨v,hv,hw⟩:=hb s hs
    obtain ⟨y,hy,_⟩:=busRelational_operand_present r.b r.bKept (q%r.b.length)
      (Nat.mod_lt _ r.bNonempty) v hw
    exact ⟨y,by simpa [busRelationalOperandB,hv] using hy⟩
  unfold busRelationalLaneSample
  cases he : p.en
  · simp only [Bool.false_eq_true,ite_false]
    obtain ⟨a,ha⟩:=hA t (by omega)
    obtain ⟨b,hb⟩:=hB t (by omega)
    by_cases hL : p.latency=0
    · exact ⟨⟨{w:=1,bool:=true},r.relation.bit a b⟩,by
        simp [busRelationalDisabledSample,busRelationalCompareSample,ha,hb,hL]⟩
    · by_cases hPast : p.latency≤t
      · obtain ⟨x,hx⟩:=hA (t-p.latency) (by omega)
        obtain ⟨y,hy⟩:=hB (t-p.latency) (by omega)
        exact ⟨⟨{w:=1,bool:=true},r.relation.bit x y⟩,by
          simp [busRelationalDisabledSample,busRelationalCompareSample,ha,hb,hL,hPast,hx,hy]⟩
      · exact ⟨⟨{w:=1,bool:=true},0⟩,by
          simp [busRelationalDisabledSample,busRelationalCompareSample,ha,hb,hL,hPast]⟩
  · simp only [ite_true]
    apply relationalServicedPresent
    intro s hs
    obtain ⟨x,hx⟩:=hA s hs
    obtain ⟨y,hy⟩:=hB s hs
    exact ⟨⟨{w:=1,bool:=true},r.relation.bit x y⟩,by simp [busRelationalCompareSample,hx,hy]⟩

private theorem relationalSequencePresent (xs : List (Option TV))
    (hx : ∀x∈xs,∃v,x=some v) : ∃vs,xs.mapM id=some vs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨v,rfl⟩:=hx x (by simp)
    obtain ⟨vs,hvs⟩:=ih (by intro x hx';exact hx x (by simp [hx']))
    exact ⟨v::vs,by simp [List.mapM_cons,hvs]⟩

/-- Every configured public packing is productive under input presence/width
premises alone. CE may be missing, held low, or arbitrarily toggled. -/
theorem busRelational_data_progress (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (t : ℕ)
    (ha : ∀s≤t,∃v,busRelationalRaw ins 0 s=some v ∧
      (busExpandMixedWidths (r.a.map Subtype.val)).sum≤v.ty.w)
    (hb : ∀s≤t,∃v,busRelationalRaw ins 1 s=some v ∧
      (busExpandMixedWidths (r.b.map Subtype.val)).sum≤v.ty.w) :
    ∃y,busRelationalDataSample r p ins t=some y := by
  obtain ⟨vs,hvs⟩:=relationalSequencePresent
    ((List.range r.components).map fun q=>busRelationalLaneSample r p ins q t) (by
      intro x hx;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hx
      exact busRelational_lane_progress r p ins q t ha hb)
  exact ⟨⟨{w:=(vs.map (·.ty.w)).sum},Casper.concat (vs.map fun v=>(v.bits,v.ty.w))⟩,
    by simp [busRelationalDataSample,busPackOptional,hvs]⟩

/-- Every checked source configuration admits bounded positive-width physical
inputs and a present public sample at EVERY arbitrary selected clock. -/
theorem busRelational_admissible_productive (r : BusRelationalChecked) (p : BusRelationalP)
    (T t : ℕ) (ht : t≤T) :
    ∃a b y : TV,0<a.ty.w ∧ a.bits<2^a.ty.w ∧ 0<b.ty.w ∧ b.bits<2^b.ty.w ∧
      busRelationalDataSample r p
        #[(List.range (T+1)).toArray.map (fun _=>some a),
          (List.range (T+1)).toArray.map (fun _=>some b)] t=some y := by
  let a : TV := ⟨{w:=max 1 (busExpandMixedWidths (r.a.map Subtype.val)).sum},0⟩
  let b : TV := ⟨{w:=max 1 (busExpandMixedWidths (r.b.map Subtype.val)).sum},0⟩
  obtain ⟨y,hy⟩:=busRelational_data_progress r p
    #[(List.range (T+1)).toArray.map (fun _=>some a),(List.range (T+1)).toArray.map (fun _=>some b)] t
    (by intro s hs;refine ⟨a,?_,Nat.le_max_right _ _⟩;simp [busRelationalRaw,show s<T+1 by omega])
    (by intro s hs;refine ⟨b,?_,Nat.le_max_right _ _⟩;simp [busRelationalRaw,show s<T+1 by omega])
  exact ⟨a,b,y,by simp [a],by simp [a],by simp [b],by simp [b],hy⟩
end Casper.Blocks
