/- The source packing while terminates and retains every write/allocation bound. -/
import CasperLean.Blocks.BusSinglePortRamPackStep

namespace Casper.Blocks

theorem busSpramPackWhile_unfold {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (s : BusSpramPackState rows) :
    busSpramPackWhile width mask s = (do
      match ← busSpramPackBody width mask () s with
      | .done out => pure out
      | .yield out => busSpramPackWhile width mask out) := by
  unfold busSpramPackWhile
  change Lean.Loop.forIn {} s (busSpramPackBody width mask)=_
  rw [Lean.Loop.forIn_eq_of_monadTail]
  apply bind_congr
  intro step
  cases step <;> rfl

/-- Actual while-loop execution either propagates a mask error or reaches
raw_bits=0, with its processed-bit budget and allocation unchanged. -/
theorem busSpramPackWhile_terminates {rows : ℕ} (width count total : ℕ)
    (mask : BusSpramPackMask) (s : BusSpramPackState rows)
    (hs : BusSpramPackInvariant width count s)
    (hb : busSpramPackUsed width s ≤ total) (hc : total ≤ count*width) :
    ∃ result, busSpramPackWhile width mask s=result ∧
      ∀ out, result=.ok out → BusSpramPackInvariant width count out ∧
        busSpramPackUsed width out=busSpramPackUsed width s ∧ out.rawBits=0 := by
  by_cases hz : s.rawBits=0
  · refine ⟨.ok s,?_,?_⟩
    · rw [busSpramPackWhile_unfold]
      simp [busSpramPackBody,hz]
      rfl
    · intro out h
      cases Except.ok.inj h
      exact ⟨hs,rfl,hz⟩
  · cases ha : busSpramPackAdvance width mask s with
    | error e =>
      refine ⟨.error e,?_,?_⟩
      · rw [busSpramPackWhile_unfold]
        simp [busSpramPackBody,hz,ha,bind,Except.bind]
      · intro out h; cases h
    | ok u =>
      obtain ⟨hu,he,hr⟩ := busSpramPackAdvance_spec width count total mask s u hs hb hc
        (by omega) ha
      obtain ⟨result,hresult,hspec⟩ := busSpramPackWhile_terminates width count total mask u hu
        (by rw [he]; exact hb) hc
      refine ⟨result,?_,?_⟩
      · rw [busSpramPackWhile_unfold]
        simp only [busSpramPackBody,hz,↓reduceIte,ha,bind,Except.bind,pure,Except.pure]
        exact hresult
      · intro out hout
        obtain ⟨ho,heo,hro⟩ := hspec out hout
        exact ⟨ho,heo.trans he,hro⟩
termination_by s.rawBits

/-- Every successful actual inner loop preserves the allocation, all write
bounds and exact bit count. No desired packing function replaces that loop. -/
theorem busSpramPackWhile_spec {rows : ℕ} (width count total : ℕ)
    (mask : BusSpramPackMask) (s out : BusSpramPackState rows)
    (hs : BusSpramPackInvariant width count s)
    (hb : busSpramPackUsed width s ≤ total) (hc : total ≤ count*width)
    (h : busSpramPackWhile width mask s=.ok out) :
    BusSpramPackInvariant width count out ∧
      busSpramPackUsed width out=busSpramPackUsed width s ∧ out.rawBits=0 := by
  obtain ⟨result,he,hprop⟩ := busSpramPackWhile_terminates width count total mask s hs hb hc
  exact hprop out (he.symm.trans h)

/-- The outer loop processes its entire ordered column list without changing
allocated rows/columns; its last processed column leaves no raw bits. -/
theorem busSpramPackColumns_spec {rows : ℕ} (width count total : ℕ)
    (mask : BusSpramPackMask) (inputs : List (ℕ × BusSpramPackColumn rows))
    (s out : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s)
    (hr : s.rawBits=0)
    (hb : busSpramPackUsed width s+(inputs.map Prod.fst).sum ≤ total)
    (hc : total ≤ count*width) (h : busSpramPackColumns width mask inputs s=.ok out) :
    BusSpramPackInvariant width count out ∧ out.rawBits=0 ∧
      busSpramPackUsed width out=busSpramPackUsed width s+(inputs.map Prod.fst).sum := by
  induction inputs generalizing s with
  | nil =>
    simp [busSpramPackColumns] at h
    cases h
    exact ⟨hs,hr,by simp⟩
  | cons input inputs ih =>
    let u : BusSpramPackState rows := {s with raw:=input.2,rawBits:=input.1}
    have hu : BusSpramPackInvariant width count u := ⟨hs.bits_lt,hs.columns_size,hs.writes_lt⟩
    have hused : busSpramPackUsed width u=busSpramPackUsed width s+input.1 := by
      simp [busSpramPackUsed,u,hr]
    have hb' : busSpramPackUsed width u+(inputs.map Prod.fst).sum ≤ total := by
      simpa [List.map_cons,List.sum_cons,hused,Nat.add_assoc] using hb
    change (do let v ← busSpramPackWhile width mask u
               busSpramPackColumns width mask inputs v)=.ok out at h
    cases he : busSpramPackWhile width mask u with
    | error e => simp [he,bind,Except.bind] at h
    | ok v =>
      simp only [he,bind,Except.bind] at h
      obtain ⟨hv,hev,hrv⟩ := busSpramPackWhile_spec width count total mask u v hu (by omega) hc he
      obtain ⟨ho,hro,heo⟩ := ih v hv hrv (by rw [hev]; exact hb') h
      refine ⟨ho,hro,?_⟩
      rw [heo,hev,hused]
      simp [Nat.add_assoc]

/-- Final partial-word store is also inside the original allocation. -/
theorem busSpramPackFlush_spec {rows : ℕ} (width count total : ℕ)
    (s : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s)
    (hb : busSpramPackUsed width s ≤ total) (hc : total ≤ count*width) :
    BusSpramPackInvariant width count (busSpramPackFlush s) := by
  unfold busSpramPackFlush
  split
  · rename_i hn
    have hw : 0<width := by have := hs.bits_lt; omega
    have hcount : s.wordCount<count := by
      have hp : 0<s.bits := by omega
      unfold busSpramPackUsed at hb
      nlinarith
    have hdest : busSpramPackDest s<count := by
      unfold busSpramPackDest
      rw [hs.columns_size]
      omega
    refine ⟨hs.bits_lt,?_,?_⟩
    · simpa using hs.columns_size
    · simpa using And.intro hdest hs.writes_lt
  · exact hs

end Casper.Blocks
