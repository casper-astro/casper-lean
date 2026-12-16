/- Successful source bank selection and cleaned drawing in the translated-zero domain. -/
import CasperLean.Blocks.BusSinglePortRamZeroStructure

namespace Casper.Blocks
open Casper.HW

structure BusSpramZeroValid (p : BusSinglePortRamZeroP) : Prop where
  nonempty : p.lanes≠[]
  widths : ∀ x∈p.lanes, 0<x.1
  depth : 2≤p.depth
  fanout : 0<p.maxFanout
  capacity : busSpramZeroBits p≤7344

theorem busSpramZeroValid_bits (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p) :
    0<busSpramZeroBits p := by
  cases he : p.lanes with
  | nil => exact False.elim (h.nonempty he)
  | cons x xs =>
    have hx := h.widths x (by simp [he])
    simp only [busSpramZeroBits,he,List.map_cons,List.sum_cons]
    omega

theorem busSpramZeroValid_first (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p) :
    (p.lanes.headD (0,0)).1≠0 := by
  cases he : p.lanes with
  | nil => exact False.elim (h.nonempty he)
  | cons x xs =>
    have hx := h.widths x (by simp [he])
    simpa [he] using Nat.ne_of_gt hx

theorem busSpramZeroValid_any (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p) :
    p.lanes.any (fun x => x.1=0)=false := by
  apply List.any_eq_false.mpr
  intro x hx
  simpa using Nat.ne_of_gt (h.widths x hx)

theorem busSpramZeroCount_pos (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p)
    (word : ℕ) (hw : busSpramWordSize? p.depth (busSpramZeroBits p) p.optimization=some word) :
    0<busSpramZeroCount p word :=
  busSpramBankCount_positive _ _ (busSpramZeroValid_bits p h)
    (busSpramWordSize_positive _ _ _ _ hw)

theorem busSpramZeroReplications_pos (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p)
    (word : ℕ) (hw : busSpramWordSize? p.depth (busSpramZeroBits p) p.optimization=some word) :
    0<busSpramZeroReplications p word :=
  busSpramBankCount_positive _ _ (busSpramZeroCount_pos p h word hw) h.fanout

theorem busSpramZeroControlPort_bound (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p)
    (word : ℕ) (hw : busSpramWordSize? p.depth (busSpramZeroBits p) p.optimization=some word)
    (i : ℕ) :
    0<busSpramZeroControlPort p word i ∧
      busSpramZeroControlPort p word i≤busSpramZeroReplications p word := by
  have hm := Nat.mod_lt i (busSpramZeroReplications_pos p h word hw)
  unfold busSpramZeroControlPort
  omega

/-- Actual generation succeeds with every bank and every conditional control intact. -/
theorem busSinglePortRamZero_generate (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p)
    (word : ℕ) (hw : busSpramWordSize? p.depth (busSpramZeroBits p) p.optimization=some word) :
    busSinglePortRamZero p=.ok (busSpramZeroRaw p word) := by
  have hd : ¬p.depth<2 := by have := h.depth; omega
  have hf : p.maxFanout≠0 := Nat.ne_of_gt h.fanout
  have hz : (p.lanes.head?.getD (0,0)).1≠0 := by simpa using busSpramZeroValid_first p h
  simp [busSinglePortRamZero,h.nonempty,hz,
    busSpramZeroValid_any p h,hd,hf,hw,
    busSpramZeroRaw_clean p word (busSpramZeroCount_pos p h word hw),pure,Except.pure]

/-- A legal positive width always selects an actual source bank layout. -/
theorem busSinglePortRamZero_success (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p) :
    ∃ word, busSpramWordSize? p.depth (busSpramZeroBits p) p.optimization=some word ∧
      busSinglePortRamZero p=.ok (busSpramZeroRaw p word) := by
  obtain ⟨word,hw⟩ := busSpramWordSize_exists p.depth (busSpramZeroBits p) p.optimization h.capacity
  exact ⟨word,hw,busSinglePortRamZero_generate p h word hw⟩

/-- Preserve the source's first-width-zero early return, even with other nonzero widths. -/
theorem busSinglePortRamZero_empty (p : BusSinglePortRamZeroP) (hn : p.lanes≠[])
    (hz : (p.lanes.headD (0,0)).1=0) :
    busSinglePortRamZero p=.ok (Netlist.mk [] [] busSpramZeroName) := by
  have hz' : (p.lanes.head?.getD (0,0)).1=0 := by simpa using hz
  simp [busSinglePortRamZero,hn,hz',pure,Except.pure]

end Casper.Blocks
