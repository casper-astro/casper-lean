/- Bank planning from bus_single_port_ram_init.m at
0b8150e7eac330f9a32a30974579a92c6bc01218. -/
import CasperLean.Blocks.Delay

namespace Casper.Blocks

/-- Source architecture estimate, including the Area/Speed distinction. -/
def busSpramInitialWordSize (depth : ℕ) (optimization : String) : ℕ :=
  if optimization="Area" then
    if 2^11≤depth then 9 else if 2^10≤depth then 18 else 36
  else
    if 2^14≤depth then 1 else if 2^13≤depth then 2 else if 2^12≤depth then 4
    else if 2^11≤depth then 9 else if 2^10≤depth then 18 else 36

/-- Number of columns produced by the source initialization translator. -/
def busSpramBankCount (bits wordSize : ℕ) : ℕ := (bits+wordSize-1)/wordSize

/-- The source's successive width choices when its drawing would exceed the height limit. -/
def busSpramWordCandidates (depth : ℕ) (optimization : String) : List ℕ :=
  [1,2,4,9,18,36].filter (fun w => busSpramInitialWordSize depth optimization≤w)

/-- First width accepted by the original 40-pixel-per-bank / 8192-pixel limit.
For positive total width, `none` represents the nonterminating source loop once
width 36 is still too narrow. The source's empty-width early return is separate. -/
def busSpramWordSize? (depth bits : ℕ) (optimization : String) : Option ℕ :=
  (busSpramWordCandidates depth optimization).find? fun w =>
    busSpramBankCount bits w*40≤8192

/-- The leading bank holds the remainder; all following banks have full width.
This is the original MSB-first `debus_din` outputWidth vector. -/
def busSpramBankWidths (bits wordSize : ℕ) : List ℕ :=
  (if bits%wordSize=0 then [] else [bits%wordSize]) ++ List.replicate (bits/wordSize) wordSize

theorem busSpramInitialWordSize_mem (depth : ℕ) (optimization : String) :
    busSpramInitialWordSize depth optimization ∈ [1,2,4,9,18,36] := by
  unfold busSpramInitialWordSize
  split_ifs <;> simp

theorem busSpramWordSize_mem (depth bits : ℕ) (optimization : String) (w : ℕ)
    (h : busSpramWordSize? depth bits optimization=some w) : w ∈ [1,2,4,9,18,36] := by
  have hm := List.mem_of_find?_eq_some h
  exact (List.mem_filter.mp hm).1

theorem busSpramWordSize_positive (depth bits : ℕ) (optimization : String) (w : ℕ)
    (h : busSpramWordSize? depth bits optimization=some w) : 0<w := by
  have hm := busSpramWordSize_mem depth bits optimization w h
  simp at hm
  omega

theorem busSpramWordSize_ge_initial (depth bits : ℕ) (optimization : String) (w : ℕ)
    (h : busSpramWordSize? depth bits optimization=some w) :
    busSpramInitialWordSize depth optimization≤w := by
  have hm := List.mem_of_find?_eq_some h
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem busSpramWordSize_capacity (depth bits : ℕ) (optimization : String) (w : ℕ)
    (h : busSpramWordSize? depth bits optimization=some w) :
    busSpramBankCount bits w*40≤8192 := by
  have hh := List.find?_some (p := fun v => decide (busSpramBankCount bits v*40≤8192)) h
  exact of_decide_eq_true hh

/-- The largest source word width suffices exactly through 204 full 36-bit banks. -/
theorem busSpramWordSize_exists (depth bits : ℕ) (optimization : String)
    (hb : bits≤7344) : ∃ w, busSpramWordSize? depth bits optimization=some w := by
  have hi := busSpramInitialWordSize_mem depth optimization
  simp at hi
  have hm : 36 ∈ busSpramWordCandidates depth optimization := by
    simp only [busSpramWordCandidates,List.mem_filter,List.mem_cons,List.not_mem_nil,
      or_false,decide_eq_true_eq]
    exact ⟨by simp,by omega⟩
  have hc : busSpramBankCount bits 36*40≤8192 := by
    unfold busSpramBankCount
    omega
  have hs : (busSpramWordSize? depth bits optimization).isSome :=
    List.find?_isSome.mpr ⟨36,hm,by simpa using hc⟩
  cases h : busSpramWordSize? depth bits optimization with
  | none => simp [h] at hs
  | some w => exact ⟨w,rfl⟩

theorem busSpramWordSize_total_width_bound (depth bits : ℕ) (optimization : String) (w : ℕ)
    (h : busSpramWordSize? depth bits optimization=some w) : bits≤7344 := by
  have hw := busSpramWordSize_positive depth bits optimization w h
  have hm := busSpramWordSize_mem depth bits optimization w h
  simp at hm
  have hc := busSpramWordSize_capacity depth bits optimization w h
  have hd : (bits+w-1)/w<205 := by unfold busSpramBankCount at hc; omega
  have hh := (Nat.div_lt_iff_lt_mul hw).mp hd
  have : w≤36 := by omega
  omega

/-- Expose the source layout loop's unsupported width instead of inventing a fallback. -/
theorem busSpramWordSize_none_iff (depth bits : ℕ) (optimization : String) :
    busSpramWordSize? depth bits optimization=none ↔ 7344<bits := by
  constructor
  · intro hn
    by_contra hb
    obtain ⟨w,hw⟩ := busSpramWordSize_exists depth bits optimization (by omega)
    simp [hn] at hw
  · intro hb
    cases h : busSpramWordSize? depth bits optimization with
    | none => rfl
    | some w =>
      have := busSpramWordSize_total_width_bound depth bits optimization w h
      omega

/-- Bank partitioning preserves every data bit, including a short leading bank. -/
theorem busSpramBankWidths_sum (bits w : ℕ) : (busSpramBankWidths bits w).sum=bits := by
  have h := Nat.mod_add_div bits w
  by_cases hz : bits%w=0
  · simpa [busSpramBankWidths,hz,Nat.mul_comm] using h
  · simpa [busSpramBankWidths,hz,Nat.mul_comm] using h

theorem busSpramBankWidths_positive (bits w : ℕ) (hw : 0<w) :
    ∀ v∈busSpramBankWidths bits w, 0<v := by
  intro v hv
  by_cases hz : bits%w=0
  · simp [busSpramBankWidths,hz] at hv
    omega
  · simp [busSpramBankWidths,hz] at hv
    rcases hv with rfl | ⟨_,rfl⟩ <;> omega

/-- The splitter emits exactly as many fields as the source memory-bank loop. -/
theorem busSpramBankWidths_length (bits w : ℕ) (hw : 0<w) :
    (busSpramBankWidths bits w).length=busSpramBankCount bits w := by
  have hm := Nat.mod_lt bits hw
  have hd := Nat.mod_add_div bits w
  rw [Nat.mul_comm w] at hd
  by_cases hz : bits%w=0
  · simp only [busSpramBankWidths,hz,↓reduceIte,List.nil_append,List.length_replicate]
    unfold busSpramBankCount
    symm
    apply (Nat.div_eq_iff hw).2
    constructor <;> omega
  · simp only [busSpramBankWidths,hz,↓reduceIte,List.length_append,List.length_singleton,
      List.length_replicate]
    unfold busSpramBankCount
    symm
    apply (Nat.div_eq_iff hw).2
    simp only [Nat.add_mul,Nat.one_mul]
    constructor <;> omega

theorem busSpramBankCount_positive (bits w : ℕ) (hb : 0<bits) (hw : 0<w) :
    0<busSpramBankCount bits w := by
  unfold busSpramBankCount
  exact Nat.div_pos (by omega) hw

end Casper.Blocks
