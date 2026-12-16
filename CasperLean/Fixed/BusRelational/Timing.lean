import CasperLean.Fixed.BusRelational.Execution

namespace Casper.Fixed.BusRelational
open Casper.HW Casper.Blocks
open BusDelay (Inputs)

def comparison (c : Config) (h : Legal c) (ins : Inputs) (i t : Nat) :=
  busRelationalCompareSample c.op (busRelationalOperandA (spec c h) ins i t)
    (busRelationalOperandB (spec c h) ins i t)

theorem zero_latency (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (i t : Nat)
    (hi : i < c.n) (hz : c.delay = 0) :
    routed (install c v) ins i t = comparison c h ins i t := by
  rw [lane_history _ _ h _ _ _ hi]
  exact busRelational_latency_zero _ _ _ _ _ hz

theorem hold (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (i t : Nat)
    (hi : i < c.n) (he : c.enable = true) (hl : 0 < c.delay)
    (hs : busRelationalEnableEvent ins i t = false) :
    routed (install c v) ins i (t+1) = routed (install c v) ins i t := by
  rw [lane_history _ _ h _ _ _ hi,lane_history _ _ h _ _ _ hi]
  exact busRelational_enabled_hold _ _ _ _ _ he hl hs

theorem startup (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (i t : Nat)
    (hi : i < c.n) :
    (c.enable = true → enabledCount (busRelationalEnableEvent ins i) t < c.delay →
      routed (install c v) ins i t = some ⟨{w:=1,bool:=true},0⟩) ∧
    (c.enable = false → t < c.delay → ∀ x y,
      busRelationalOperandA (spec c h) ins i t = some x →
      busRelationalOperandB (spec c h) ins i t = some y →
      routed (install c v) ins i t = some ⟨{w:=1,bool:=true},0⟩) := by
  rw [lane_history _ _ h _ _ _ hi]
  exact ⟨busRelational_enabled_startup (spec c h) (params c) ins i t,busRelational_disabled_startup (spec c h) (params c) ins i t⟩

theorem service (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (i n t : Nat)
    (hi : i < c.n) (he : c.enable = true) (hl : 0 < c.delay)
    (hn : n < t) (admit : busRelationalEnableEvent ins i n = true)
    (hc : enabledCount (busRelationalEnableEvent ins i) t =
      enabledCount (busRelationalEnableEvent ins i) (n+1) + (c.delay-1)) :
    routed (install c v) ins i t = comparison c h ins i n := by
  rw [lane_history _ _ h _ _ _ hi]
  exact busRelational_enabled_delivery _ _ _ _ n _ he hl hn admit hc

theorem eventual (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (i n t : Nat)
    (hi : i < c.n) (he : c.enable = true) (hl : 0 < c.delay)
    (hn : n < t) (admit : busRelationalEnableEvent ins i n = true)
    (hc : enabledCount (busRelationalEnableEvent ins i) (n+1) + (c.delay-1) ≤
      enabledCount (busRelationalEnableEvent ins i) t) :
    ∃ u, n < u ∧ u ≤ t ∧ routed (install c v) ins i u = comparison c h ins i n := by
  obtain ⟨u,hu,ht,count⟩ := enabledCount_reaches _ _ _ t hn hc
  exact ⟨u,hu,ht,service c v h ins i n u hi he hl hu admit count⟩

def Wide (c : Config) (ins : Inputs) (t : Nat) : Prop :=
  (∃ x, BusCreate.sample ins 0 t = some x ∧ BusExpand.total c.a ≤ x.ty.w) ∧
  (∃ y, BusCreate.sample ins 1 t = some y ∧ BusExpand.total c.b ≤ y.ty.w)

theorem spec_width (ls : List BusExpand.Lane) (h : Proper ls) :
    (busExpandMixedWidths ((lanes ls h).map Subtype.val)).sum = BusExpand.total ls := by
  rw [(lane_list _ _).1,busExpandMixedWidths,List.map_map]
  rfl

theorem progress (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (t : Nat)
    (hw : ∀ s ≤ t, Wide c ins s) : ∃ y, data (install c v) ins t = some y := by
  rw [data_history _ _ h]
  apply busRelational_data_progress
  · intro s hs
    simpa only [spec,spec_width,BusCreate.sample,busRelationalRaw] using (hw s hs).1
  · intro s hs
    simpa only [spec,spec_width,BusCreate.sample,busRelationalRaw] using (hw s hs).2

theorem public_delivery (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (t : Nat)
    (n : Nat → Nat)
    (ha : c.enable = false → c.delay ≤ t ∧ Wide c ins t ∧ ∀ i < c.n, n i = t-c.delay)
    (hb : c.enable = true → 0 < c.delay ∧ ∀ i < c.n, n i < t ∧
      busRelationalEnableEvent ins i (n i) = true ∧
      enabledCount (busRelationalEnableEvent ins i) t =
      enabledCount (busRelationalEnableEvent ins i) (n i+1) + (c.delay-1)) :
    data (install c v) ins t =
      busPackOptional ((List.range c.n).map fun i => comparison c h ins i (n i)) := by
  rw [data_history _ _ h,busRelationalDataSample,(component_count c h).1]
  apply congrArg busPackOptional
  apply List.map_congr_left
  intro i hi
  have hq := List.mem_range.mp hi
  by_cases he : c.enable = true
  · obtain ⟨hl,hs⟩ := hb he
    obtain ⟨hn,had,hc⟩ := hs i hq
    rw [← lane_history _ v _ _ _ _ hq,service _ _ _ _ _ _ _ hq he hl hn had hc]
  · have hf : c.enable = false := by simpa using he
    obtain ⟨hl,hw,hn⟩ := ha hf
    rw [hn i hq]
    apply busRelational_disabled_delivery (spec c h) (params c) ins i t hf hl
    · simpa only [spec,spec_width,BusCreate.sample,busRelationalRaw] using hw.1
    · simpa only [spec,spec_width,BusCreate.sample,busRelationalRaw] using hw.2

theorem packed_word (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (t : Nat) :
    let xs := (List.range c.n).map fun i => busRelationalLaneSample (spec c h) (params c) ins i t
    match xs.mapM id with
    | none => data (install c v) ins t = none
    | some vs => ∃ y, data (install c v) ins t = some y ∧ BusCreateWord vs y ∧
        y.ty = {w:=c.n} ∧ y.bits < 2^c.n ∧ y.val = (y.bits : Int) ∧
        ∀ z ∈ vs, z.ty = {w:=1,bool:=true} := by
  rw [data_history _ _ h]
  have hw := busRelational_data_word (spec c h) (params c) ins t
  rw [(component_count c h).1] at hw
  exact hw

end Casper.Fixed.BusRelational
