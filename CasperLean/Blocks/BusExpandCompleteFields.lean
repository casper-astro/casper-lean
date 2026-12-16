import CasperLean.Blocks.BusExpandMixedEmptyProofs

namespace Casper.Blocks
open Casper.HW

/-- Independent source division function. Offset counts all original widths,
including discarded divisions. Input width need not equal the summed fields. -/
def busExpandFieldSample (l : BusExpandMixedLane) (offset : ℕ) (input : Option TV) : Option TV :=
  if !l.kind.kept then none else do
    let v ← input
    if offset+l.width ≤ v.ty.w then
      pure ⟨l.ty,v.bits / 2^(v.ty.w-offset-l.width) % 2^l.width⟩
    else none

theorem busExpand_cycle_independent (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q<lanes.length) (hv : ∀ l∈lanes, l.Valid) (input : Option TV) :
    busExpandMixedCycle lanes q input =
      busExpandFieldSample (busExpandMixedLane lanes q) (busExpandMixedOffset lanes q) input := by
  have hl : (busExpandMixedLane lanes q).Valid := by
    apply hv
    simp [busExpandMixedLane,List.getElem?_eq_getElem hq]
  unfold busExpandMixedCycle busExpandFieldSample
  by_cases hk : (busExpandMixedLane lanes q).kind.kept
  · simp only [hk,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    cases input with
    | none => rfl
    | some v =>
      by_cases hw : busExpandMixedOffset lanes q+(busExpandMixedLane lanes q).width≤v.ty.w
      · have hz : 0≤(v.ty.w:ℤ)-(busExpandMixedOffset lanes q:ℤ)-(busExpandMixedLane lanes q).width := by omega
        have hn : ((v.ty.w:ℤ)-(busExpandMixedOffset lanes q:ℤ)-(busExpandMixedLane lanes q).width).toNat =
            v.ty.w-busExpandMixedOffset lanes q-(busExpandMixedLane lanes q).width := by omega
        have hneg : -(busExpandMixedOffset lanes q:ℤ)≤0 := by omega
        have hbo : ¬decide ((busExpandMixedLane lanes q).kind=.boolean) ∨ (busExpandMixedLane lanes q).width=1 := by
          by_cases hb : (busExpandMixedLane lanes q).kind=.boolean
          · exact Or.inr (hl.2.2 hb).1
          · simp [hb]
        have hc : ((busExpandMixedLane lanes q).width:ℤ)+(busExpandMixedOffset lanes q:ℤ)≤v.ty.w := by omega
        have hn' : ((v.ty.w:ℤ)+ -(busExpandMixedOffset lanes q:ℤ)).toNat =
            v.ty.w-busExpandMixedOffset lanes q := by omega
        by_cases hb : (busExpandMixedLane lanes q).kind=.boolean
        · have hw1 := (hl.2.2 hb).1
          have hc1 : (1:ℤ)+(busExpandMixedOffset lanes q:ℤ)≤v.ty.w := by omega
          have ho : busExpandMixedOffset lanes q<v.ty.w := by omega
          simp [hw,Prim.evalComb,hneg,hz,hn,hn',hbo,hc,hc1,ho,BusExpandMixedLane.ty,Prim.sliceTy,hb,hw1]
        · simp [hw,Prim.evalComb,hneg,hz,hn,hn',hbo,hc,BusExpandMixedLane.ty,Prim.sliceTy,hb]

      · have hz : ¬0≤(v.ty.w:ℤ)-(busExpandMixedOffset lanes q:ℤ)-(busExpandMixedLane lanes q).width := by omega
        have hc : ¬((busExpandMixedLane lanes q).width:ℤ)+(busExpandMixedOffset lanes q:ℤ)≤v.ty.w := by omega
        simp [hw,Prim.evalComb,hz,hc]
  · simp [hk]

def busExpandIndependentStreams (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  ((List.range lanes.length).filter (fun q => (busExpandMixedLane lanes q).kind.kept)).toArray.map fun q =>
    (List.range (T+1)).toArray.map fun t =>
      busExpandFieldSample (busExpandMixedLane lanes q) (busExpandMixedOffset lanes q)
        ((ins[0]?.bind (·[t]?)).getD none)

theorem busExpand_streams_independent (lanes : List BusExpandMixedLane)
    (hv : ∀ l∈lanes, l.Valid) (ins : Array (Array (Option TV))) (T : ℕ) :
    busExpandMixedStreams lanes ins T=busExpandIndependentStreams lanes ins T := by
  unfold busExpandMixedStreams busExpandIndependentStreams
  apply Array.map_congr_left
  intro q hq
  have hq' : q<lanes.length := by simpa using (List.mem_filter.mp (List.mem_toArray.mp hq)).1
  apply Array.map_congr_left
  intro t ht
  exact busExpand_cycle_independent lanes q hq' hv _

/-- General child law for the EXISTING canonical generator, including wider and
short data/control buses, every input metadata tag, missing data and zero fields.
No equality between input width and total mask width is assumed. -/
theorem busExpand_mixed_sem_independent (lanes : List BusExpandMixedLane)
    (hv : ∀ l∈lanes, l.Valid) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busExpand (busExpandMixedParams lanes)) ins T =
      busExpandIndependentStreams lanes ins T :=
  (busExpandMixed_sem_all lanes hv fuel T ins).trans
    (busExpand_streams_independent lanes hv ins T)

/-- Independent complete public word relation for one retained source division. -/
def BusExpandFieldWord (l : BusExpandMixedLane) (offset : ℕ) (input output : TV) : Prop :=
  output.ty=l.ty ∧ output.bits=input.bits/2^(input.ty.w-offset-l.width)%2^l.width ∧
  output.bits<2^l.width ∧
  (∀ j<l.width, output.bits.testBit j=input.bits.testBit (input.ty.w-offset-l.width+j)) ∧
  output.val=(if l.kind=.signed then
    (if 2^(l.width-1)≤output.bits ∧ 0<l.width then (output.bits:ℤ)-2^l.width else output.bits)
    else output.bits)

theorem busExpand_field_word (l : BusExpandMixedLane) (offset : ℕ) (v : TV) :
    BusExpandFieldWord l offset v ⟨l.ty,v.bits/2^(v.ty.w-offset-l.width)%2^l.width⟩ := by
  refine ⟨rfl,rfl,Nat.mod_lt _ (by positivity),?_,?_⟩
  · intro j hj
    simp [Nat.testBit_mod_two_pow,hj,Nat.testBit_div_two_pow,Nat.add_comm]
  · cases hk : l.kind <;> simp [BusExpandMixedLane.ty,TV.val,Casper.Fixed.ofBits,hk]

theorem busExpand_field_unique (l : BusExpandMixedLane) (offset : ℕ) (v x y : TV)
    (hx : BusExpandFieldWord l offset v x) (hy : BusExpandFieldWord l offset v y) : x=y := by
  have hty : x.ty=y.ty := hx.1.trans hy.1.symm
  have hbits : x.bits=y.bits := hx.2.1.trans hy.2.1.symm
  cases x;cases y;simp_all

/-- Offsets count discarded fields as well and never overrun the total width. -/
theorem busExpand_offset_width_le (lanes : List BusExpandMixedLane) (q : ℕ)
    (hq : q<lanes.length) :
    busExpandMixedOffset lanes q+(busExpandMixedLane lanes q).width≤(busExpandMixedWidths lanes).sum := by
  let ws := busExpandMixedWidths lanes
  have hq' : q<ws.length := by simpa [ws,busExpandMixedWidths] using hq
  have hsum := congrArg List.sum (List.take_append_drop (q+1) ws)
  rw [List.sum_append,List.sum_take_succ ws q hq'] at hsum
  have hw : ws[q]'hq'=(busExpandMixedLane lanes q).width := by
    simp [ws,busExpandMixedWidths,busExpandMixedLane,List.getElem?_eq_getElem hq]
  rw [hw] at hsum
  change (ws.take q).sum+(busExpandMixedLane lanes q).width≤ws.sum
  omega

/-- All admissible mask vectors have an explicit bounded positive-width data
word adequate for every division, independently of field metadata/discards. -/
theorem busExpand_admissible_word (lanes : List BusExpandMixedLane) :
    ∃ v : TV, 0<v.ty.w ∧ v.bits<2^v.ty.w ∧
      ∀ q<lanes.length, busExpandMixedOffset lanes q+(busExpandMixedLane lanes q).width≤v.ty.w := by
  refine ⟨⟨{w:=max 1 (busExpandMixedWidths lanes).sum},0⟩,by simp,by simp,?_⟩
  intro q hq
  exact (busExpand_offset_width_le lanes q hq).trans (Nat.le_max_right _ _)

/-- Every retained division yields a present correctly typed nonempty trace on
this legal bounded history at every arbitrary clock, including0. -/
theorem busExpand_independent_productive (lanes : List BusExpandMixedLane)
    (q : ℕ) (hq : q<lanes.length) (hk : (busExpandMixedLane lanes q).kind.kept=true)
    (T t : ℕ) (ht : t≤T) :
    ∃ (v : TV) (stream : Array (Option TV)) (y : TV),
      0<v.ty.w ∧ v.bits<2^v.ty.w ∧
      stream∈busExpandIndependentStreams lanes
        #[(List.range (T+1)).toArray.map (fun _ => some v)] T ∧
      stream[t]?.getD none=some y ∧ BusExpandFieldWord (busExpandMixedLane lanes q)
        (busExpandMixedOffset lanes q) v y := by
  let v : TV := ⟨{w:=max 1 (busExpandMixedWidths lanes).sum},0⟩
  let l := busExpandMixedLane lanes q
  let offset := busExpandMixedOffset lanes q
  let stream := (List.range (T+1)).toArray.map fun s => busExpandFieldSample l offset
    ((#[(List.range (T+1)).toArray.map (fun _ => some v)][0]?.bind (·[s]?)).getD none)
  have hw : offset+l.width≤v.ty.w :=
    (busExpand_offset_width_le lanes q hq).trans (Nat.le_max_right _ _)
  refine ⟨v,stream,⟨l.ty,0⟩,by simp [v],by simp [v],?_,?_,?_⟩
  · unfold busExpandIndependentStreams
    exact Array.mem_map.mpr ⟨q,by simp [hq,hk],rfl⟩
  · simp [stream,busExpandFieldSample,l,offset,show t<T+1 by omega,hk,hw,v]
  · simpa [v] using busExpand_field_word l offset v

/-- Exact count/order and one slot per cycle, including entirely absent input. -/
theorem busExpand_independent_shape (lanes : List BusExpandMixedLane)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busExpandIndependentStreams lanes ins T).size=(busExpandMixedRetained lanes).length ∧
    ∀ stream∈busExpandIndependentStreams lanes ins T, stream.size=T+1 := by
  constructor
  · simp [busExpandIndependentStreams,busExpandMixedRetained]
  · intro stream hs
    unfold busExpandIndependentStreams at hs
    obtain ⟨q,hq,rfl⟩ := Array.mem_map.mp hs
    simp

/-- The declared numeric/Boolean metadata is canonical at every public output;
source Boolean validation guarantees width1 and BP0 rather than a hidden mode. -/
theorem busExpand_field_metadata (l : BusExpandMixedLane) (hl : l.Valid)
    (offset : ℕ) (v output : TV) (h : BusExpandFieldWord l offset v output) :
    output.ty.w=l.width ∧ output.ty.bp=l.bp ∧
      output.ty.bool=decide (l.kind=.boolean) ∧
      output.ty.arith=(if l.kind=.signed then .signed else .unsigned) ∧
      output.bits<2^output.ty.w := by
  have hw : l.ty.w=l.width := by
    cases hk : l.kind <;> simp [BusExpandMixedLane.ty,hk]
    exact (hl.2.2 hk).1.symm
  have hbp : l.ty.bp=l.bp := by
    cases hk : l.kind <;> simp [BusExpandMixedLane.ty,hk]
    exact (hl.2.2 hk).2.symm
  refine ⟨by rw [h.1];exact hw,by rw [h.1];exact hbp,?_,?_,?_⟩
  · rw [h.1]
    cases hk : l.kind <;> simp [BusExpandMixedLane.ty,hk]
  · rw [h.1]
    cases hk : l.kind <;> simp [BusExpandMixedLane.ty,hk]
  · rw [h.1,hw]
    exact h.2.2.1

/-- Present source field iff the queried original interval fits; no equal-total-
width or input-type premise is hidden in this direct complete field contract. -/
theorem busExpand_field_present (l : BusExpandMixedLane) (offset : ℕ) (v : TV)
    (hk : l.kind.kept=true) (hw : offset+l.width≤v.ty.w) :
    ∃ y, busExpandFieldSample l offset (some v)=some y ∧ BusExpandFieldWord l offset v y := by
  exact ⟨_,by simp [busExpandFieldSample,hk,hw],busExpand_field_word l offset v⟩

/-- Every sample depends only on the current input, even across different
horizons and clock indices. Missing/short/type-changing histories are included. -/
theorem busExpand_independent_same_cycle (lanes : List BusExpandMixedLane)
    (T U t u : ℕ) (ins other : Array (Array (Option TV))) (ht : t≤T) (hu : u≤U)
    (hx : (ins[0]?.bind (·[t]?)).getD none=(other[0]?.bind (·[u]?)).getD none) :
    (busExpandIndependentStreams lanes ins T).map (fun stream => stream[t]?.getD none)=
      (busExpandIndependentStreams lanes other U).map (fun stream => stream[u]?.getD none) := by
  unfold busExpandIndependentStreams
  simp only [Array.map_map]
  apply Array.map_congr_left
  intro q hq
  simp [show t<T+1 by omega,show u<U+1 by omega,hx]

/-- Actual original generator witness on a WIDER input, unequal signed fields
and a negative BP. Uses the universal independent child law, not a simulated run. -/
theorem busExpand_nonidentity :
    let lanes : List BusExpandMixedLane := [⟨1,0,.unsigned⟩,⟨2,(-1),.signed⟩]
    Netlist.sem 0 (busExpand (busExpandMixedParams lanes)) #[#[some ⟨{w:=4},8⟩]] 0 =
      #[#[some ⟨{w:=1},1⟩],#[some ⟨{w:=2,arith:=.signed,bp:=(-1)},0⟩]] := by
  dsimp only
  rw [busExpand_mixed_sem_independent _ (by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl <;> simp [BusExpandMixedLane.Valid])]
  simp [busExpandIndependentStreams,busExpandFieldSample,busExpandMixedLane,
    busExpandMixedOffset,busExpandMixedWidths,BusExpandMixedKind.kept,BusExpandMixedLane.ty,
    List.range_succ]

end Casper.Blocks
