/- Bit-budget and destination bounds for the real resolved-integer packing step. -/
import CasperLean.Blocks.BusSinglePortRamPackSource

namespace Casper.Blocks

def busSpramPackUsed {rows : ℕ} (width : ℕ) (s : BusSpramPackState rows) : ℕ :=
  s.wordCount*width+s.bits+s.rawBits

structure BusSpramPackInvariant {rows : ℕ} (width count : ℕ) (s : BusSpramPackState rows) : Prop where
  bits_lt : s.bits<width
  columns_size : s.columns.size=count
  writes_lt : ∀ i∈s.writes, i<count

/-- A full-word store is inside the original allocated column array. -/
theorem busSpramPackFull_bound {rows : ℕ} (width count total : ℕ)
    (s : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s)
    (hb : busSpramPackUsed width s ≤ total) (hc : total ≤ count*width)
    (hfull : width  ≤  s.bits+s.rawBits) :
    s.wordCount<count ∧ busSpramPackDest s<count := by
  have hw : 0<width := by have := hs.bits_lt; omega
  have hb' : (s.wordCount+1)*width ≤ count*width := by
    unfold busSpramPackUsed at hb
    nlinarith
  have hn : s.wordCount+1 ≤ count := by nlinarith
  constructor
  · omega
  · unfold busSpramPackDest; rw [hs.columns_size]; omega

/-- Every successful full-word branch preserves total processed bit budget,
records an in-bounds write and strictly reduces raw_bits. Numeric mask values
have no role in these control and shape properties. -/
theorem busSpramPackFull_spec {rows : ℕ} (width count total : ℕ)
    (mask : BusSpramPackMask) (s out : BusSpramPackState rows)
    (hs : BusSpramPackInvariant width count s)
    (hb : busSpramPackUsed width s ≤ total) (hc : total ≤ count*width)
    (hfull : width  ≤  s.bits+s.rawBits)
    (h : busSpramPackFull width mask s=.ok out) :
    BusSpramPackInvariant width count out ∧
      busSpramPackUsed width out=busSpramPackUsed width s ∧ out.rawBits<s.rawBits := by
  have hw : 0<width := by have := hs.bits_lt; omega
  have hbits := hs.bits_lt
  have hdest := (busSpramPackFull_bound width count total s hs hb hc hfull).2
  have hsafe : width-s.bits ≤ s.rawBits := by omega
  have hpos : 0<width-s.bits := by omega
  have hused : (s.wordCount+1)*width+(s.rawBits-(width-s.bits))=
      s.wordCount*width+s.bits+s.rawBits := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  unfold busSpramPackFull at h
  cases hm : mask (width-s.bits) with
  | error e => simp [hm,bind,Except.bind] at h
  | ok m =>
    simp only [hm,bind,Except.bind] at h
    split at h
    · rename_i hextra
      cases hm' : mask (s.rawBits-(width-s.bits)) with
      | error e => simp [hm'] at h
      | ok m' =>
        simp only [hm',pure,Except.pure,Except.ok.injEq] at h
        subst out
        refine ⟨⟨hw,?_,?_⟩,?_,by dsimp; omega⟩
        · simpa using hs.columns_size
        · simpa using And.intro hdest hs.writes_lt
        · simpa [busSpramPackUsed] using hused
    · simp only [pure,Except.pure,Except.ok.injEq] at h
      subst out
      refine ⟨⟨hw,?_,?_⟩,?_,by dsimp; omega⟩
      · simpa using hs.columns_size
      · simpa using And.intro hdest hs.writes_lt
      · simpa [busSpramPackUsed] using hused

/-- The second, partial-word branch preserves the same budget and allocation. -/
theorem busSpramPackPartial_spec {rows : ℕ} (width count : ℕ)
    (s : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s) :
    BusSpramPackInvariant width count (busSpramPackPartial width s) ∧
      busSpramPackUsed width (busSpramPackPartial width s)=busSpramPackUsed width s ∧
      (busSpramPackPartial width s).rawBits ≤ s.rawBits := by
  unfold busSpramPackPartial
  split
  · rename_i h
    exact ⟨⟨h.2,hs.columns_size,hs.writes_lt⟩,by simp [busSpramPackUsed,Nat.add_assoc],by simp⟩
  · exact ⟨hs,rfl,le_refl _⟩

/-- A whole source iteration makes progress, even when its two `if` branches
both run. Successful iterations preserve every allocation/write invariant. -/
theorem busSpramPackAdvance_spec {rows : ℕ} (width count total : ℕ)
    (mask : BusSpramPackMask) (s out : BusSpramPackState rows)
    (hs : BusSpramPackInvariant width count s)
    (hb : busSpramPackUsed width s ≤ total) (hc : total ≤ count*width)
    (hr : 0<s.rawBits) (h : busSpramPackAdvance width mask s=.ok out) :
    BusSpramPackInvariant width count out ∧
      busSpramPackUsed width out=busSpramPackUsed width s ∧ out.rawBits<s.rawBits := by
  unfold busSpramPackAdvance at h
  by_cases hfull : width  ≤  s.bits+s.rawBits
  · simp only [hfull,↓reduceIte] at h
    cases hf : busSpramPackFull width mask s with
    | error e => simp [hf,bind,Except.bind] at h
    | ok u =>
      simp only [hf,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
      subst out
      obtain ⟨hu,he,hr'⟩ := busSpramPackFull_spec width count total mask s u hs hb hc hfull hf
      obtain ⟨hp,hep,hrp⟩ := busSpramPackPartial_spec width count u hu
      exact ⟨hp,hep.trans he,lt_of_le_of_lt hrp hr'⟩
  · simp only [hfull,↓reduceIte,pure,Except.pure,bind,Except.bind,Except.ok.injEq] at h
    subst out
    have hp : 0<s.rawBits ∧ s.bits+s.rawBits<width := ⟨hr,by omega⟩
    obtain ⟨hi,he,_⟩ := busSpramPackPartial_spec width count s hs
    exact ⟨hi,he,by simp [busSpramPackPartial,hp]⟩

end Casper.Blocks
