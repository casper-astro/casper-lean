/- Width fit and physical fields of the banked RAM output. -/
import CasperLean.Blocks.BusSinglePortRamZeroOutputValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Each actual data-split field fits its bank's width, even when raw source
data bits are unrestricted. -/
theorem busSpramZeroBankData_fit (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i s : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) :
    (busSpramZeroBankData p word ins T i s h hi).bits <
      2^(busSpramZeroBankData p word ins T i s h hi).ty.w := by
  let lanes := busSpramZeroDataLanes p word
  have hf := Casper.field_lt (busExpandWidths lanes)
    (delayed (if p.dinRegister then p.fanLatency else 0) 0 h.data s) i
  have hw := busSpramWordSize_positive _ _ _ _ h.selectedWord
  have hlen : lanes.length=busSpramZeroCount p word := by
    simp [lanes,busSpramZeroDataLanes,busSpramZeroCount,
      busSpramBankWidths_length (busSpramZeroBits p) word hw]
  have hi' : i<lanes.length := by omega
  simpa [busSpramZeroBankData,lanes,BusExpandLane.ty,busExpandWidths,
    List.getD,List.getElem?_eq_getElem hi'] using hf

private theorem bsz_set_fit (a : Array ℕ) (i v bound : ℕ)
    (ha : ∀ j : ℕ, (a[j]?.getD 0)<bound) (hv : v<bound) :
    ∀ j : ℕ, ((a.set! i v)[j]?.getD 0)<bound := by
  intro j
  have hb : 0<bound := by
    have hh := ha a.size
    simpa using hh
  simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all

/-- Both memory and held read always fit this bank's physical data width. -/
theorem busSpramZeroBankState_fit (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i n : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) :
    (∀ j : ℕ, ((busSpramZeroBankValueState p word ins T i h hi n).1[j]?.getD 0) <
      2^(busSpramZeroBankData p word ins T i 0 h hi).ty.w) ∧
    (busSpramZeroBankValueState p word ins T i h hi n).2 <
      2^(busSpramZeroBankData p word ins T i 0 h hi).ty.w := by
  induction n with
  | zero =>
    constructor
    · intro j
      have hp : 0<2^(busSpramZeroBankData p word ins T i 0 h hi).ty.w := by positivity
      by_cases hj : j<p.depth <;>
        simp [busSpramZeroBankValueState,hj,hp]
    · simp [busSpramZeroBankValueState]
  | succ n ih =>
    have hdata := busSpramZeroBankData_fit p word ins T i n h hi
    have hsame : (busSpramZeroBankData p word ins T i n h hi).ty.w =
      (busSpramZeroBankData p word ins T i 0 h hi).ty.w := rfl
    rw [hsame] at hdata
    simp only [busSpramZeroBankValueState]
    by_cases he : (!p.async || (busSpramZeroBankEn p word ins T i n h).bits != 0)=true
    · simp only [he,↓reduceIte]
      constructor
      · by_cases hw : (busSpramZeroBankWe p word ins T i n h).bits != 0
        · simpa [hw] using bsz_set_fit _ _ _ _ ih.1 hdata
        · simpa [hw] using ih.1
      · simpa [Array.getD_eq_getD_getElem?] using ih.1
          ((busSpramZeroBankAddr p word ins T i n h).bits % p.depth)
    · simp [he,ih]

theorem busSpramZeroBankRead_fit (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) :
    busSpramZeroBankRead p word ins T i t h hi <
      2^(busSpramZeroBankData p word ins T i 0 h hi).ty.w := by
  unfold busSpramZeroBankRead
  apply servicedOutput_preserves
    (fun n => n < 2^(busSpramZeroBankData p word ins T i 0 h hi).ty.w)
  · exact Nat.two_pow_pos _
  · exact fun s _ => (busSpramZeroBankState_fit p word ins T i (s+1) h hi).2

theorem busSpramZeroBankWord_fit (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t i : ℕ) (h : BusSpramZeroTypedPrefix p word ins T)
    (hi : i<busSpramZeroCount p word) :
    (busSpramZeroBankWord p word ins T t h i).bits <
      2^(busSpramZeroBankWord p word ins T t h i).ty.w := by
  simpa [busSpramZeroBankWord,hi] using
    busSpramZeroBankRead_fit p word ins T i t h hi

theorem busSpramZeroBankWords_widths (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T t : ℕ) (h : BusSpramZeroTypedPrefix p word ins T) :
    (List.range (busSpramZeroCount p word)).map (fun i =>
      (busSpramZeroBankWord p word ins T t h i).ty.w) =
      busSpramBankWidths (busSpramZeroBits p) word := by
  let ws := busSpramBankWidths (busSpramZeroBits p) word
  let N := busSpramZeroCount p word
  have hw := busSpramWordSize_positive _ _ _ _ h.selectedWord
  have hlen : ws.length=N := by
    simpa [ws,N,busSpramZeroCount] using
      busSpramBankWidths_length (busSpramZeroBits p) word hw
  apply List.ext_getElem
  · simp [hlen,N,ws]
  · intro i hi hj
    have hiN : i<N := by simpa [N] using hi
    simp [List.getElem_map,List.getElem_range,
      busSpramZeroBankWord_width p word ins T t i h (by simpa [N] using hiN)]

/-- Reading field `i` of the actual packed RAM data recovers bank `i`'s
read-before-write state value. The proof uses fit of every written bank word. -/
theorem busSinglePortRamZero_sem_data_field (p : BusSinglePortRamZeroP)
    (word : ℕ) (ins : Array BszStream) (T t fuel i : ℕ)
    (h : BusSpramZeroTypedPrefix p word ins T) (ht : t≤T)
    (hi : i<busSpramZeroCount p word) :
    (((Netlist.sem fuel (busSinglePortRamZero p) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => Casper.field (busSpramBankWidths (busSpramZeroBits p) word) v.bits i) =
      some (busSpramZeroBankRead p word ins T i t h hi) := by
  rw [busSinglePortRamZero_sem_data_bits p word ins T t fuel h ht]
  simp only [Option.map_some]
  let words := (List.range (busSpramZeroCount p word)).map fun j =>
    ((busSpramZeroBankWord p word ins T t h j).bits,
      (busSpramZeroBankWord p word ins T t h j).ty.w)
  have hfits : Casper.Fits words := by
    intro pair hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact busSpramZeroBankWord_fit p word ins T t j h (List.mem_range.mp hj)
  have hwi : words.map Prod.snd=busSpramBankWidths (busSpramZeroBits p) word := by
    simpa [words,List.map_map,Function.comp_def] using
      busSpramZeroBankWords_widths p word ins T t h
  have hii : i<words.length := by simp [words,hi]
  have hf := Casper.field_concat words hfits i hii
  rw [hwi] at hf
  simpa [words,busSpramZeroBankWord,hi] using hf

end Casper.Blocks
