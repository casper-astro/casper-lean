/- Successful numerical mask resolution makes the actual source integer packing
loops succeed. This proves execution, rather than assuming a successful final
packing result. Numerical Float conversion remains an explicit boundary. -/
import CasperLean.Blocks.BusSinglePortRamPackTranslator

namespace Casper.Blocks

private theorem full_success {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (hm : ∀ n, ∃ value, mask n=.ok value) (s : BusSpramPackState rows) :
    ∃ out, busSpramPackFull width mask s=.ok out := by
  obtain ⟨m,hm0⟩ := hm (width-s.bits)
  obtain ⟨m',hm1⟩ := hm (s.rawBits-(width-s.bits))
  unfold busSpramPackFull
  simp only [hm0,bind,Except.bind]
  split
  · simp only [hm1,pure,Except.pure]
    exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

private theorem advance_success {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (hm : ∀ n, ∃ value, mask n=.ok value) (s : BusSpramPackState rows) :
    ∃ out, busSpramPackAdvance width mask s=.ok out := by
  unfold busSpramPackAdvance
  split
  · obtain ⟨out,hout⟩ := full_success width mask hm s
    simp only [hout,bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- Successful mask calls force the actual raw-bit while loop to reach success;
its decreasing raw-bit count supplies termination, independently of word values. -/
theorem busSpramPackWhile_success {rows : ℕ} (width count total : ℕ)
    (mask : BusSpramPackMask) (hm : ∀ n, ∃ value, mask n=.ok value)
    (s : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s)
    (hb : busSpramPackUsed width s ≤ total) (hc : total ≤ count*width) :
    ∃ out, busSpramPackWhile width mask s=.ok out := by
  by_cases hz : s.rawBits=0
  · refine ⟨s,?_⟩
    rw [busSpramPackWhile_unfold]
    simp [busSpramPackBody,hz]
    rfl
  · obtain ⟨u,hu⟩ := advance_success width mask hm s
    obtain ⟨hsu,heu,hru⟩ := busSpramPackAdvance_spec width count total mask s u hs hb hc
      (by omega) hu
    obtain ⟨out,hout⟩ := busSpramPackWhile_success width count total mask hm u hsu
      (by rw [heu]; exact hb) hc
    refine ⟨out,?_⟩
    rw [busSpramPackWhile_unfold]
    simpa only [busSpramPackBody,hz,↓reduceIte,hu,bind,Except.bind,pure,Except.pure] using hout
termination_by s.rawBits

/-- Successful masks suffice for every original column, including partial words
retained across columns; no success hypothesis on the fold is needed. -/
theorem busSpramPackColumns_success {rows : ℕ} (width count total : ℕ)
    (mask : BusSpramPackMask) (hm : ∀ n, ∃ value, mask n=.ok value)
    (inputs : List (ℕ × BusSpramPackColumn rows))
    (s : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s)
    (hr : s.rawBits=0)
    (hb : busSpramPackUsed width s+(inputs.map Prod.fst).sum ≤ total)
    (hc : total ≤ count*width) :
    ∃ out, busSpramPackColumns width mask inputs s=.ok out := by
  induction inputs generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons input inputs ih =>
    let u : BusSpramPackState rows := {s with raw:=input.2,rawBits:=input.1}
    have hu : BusSpramPackInvariant width count u := ⟨hs.bits_lt,hs.columns_size,hs.writes_lt⟩
    have hused : busSpramPackUsed width u=busSpramPackUsed width s+input.1 := by
      simp [busSpramPackUsed,u,hr]
    have hb' : busSpramPackUsed width u+(inputs.map Prod.fst).sum ≤ total := by
      simpa [List.map_cons,List.sum_cons,hused,Nat.add_assoc] using hb
    obtain ⟨v,hv⟩ := busSpramPackWhile_success width count total mask hm u hu (by omega) hc
    obtain ⟨hsv,hev,hrv⟩ := busSpramPackWhile_spec width count total mask u v hu (by omega) hc hv
    obtain ⟨out,hout⟩ := ih v hsv hrv (by rw [hev]; exact hb')
    refine ⟨out,?_⟩
    change (do let v ← busSpramPackWhile width mask u
               busSpramPackColumns width mask inputs v)=.ok out
    simpa only [hv,bind,Except.bind] using hout

/-- Positive bank width and successful numeric masks suffice for complete
source packing, for arbitrary resolved uint64 columns and row count. -/
theorem busSpramPack_success {rows : ℕ} (width : ℕ) (hw : 0<width)
    (mask : BusSpramPackMask) (hm : ∀ n, ∃ value, mask n=.ok value)
    (inputs : List (ℕ × BusSpramPackColumn rows)) :
    ∃ out, busSpramPack width mask inputs=.ok out := by
  let total := (inputs.map Prod.fst).sum
  let count := busSpramBankCount total width
  let s : BusSpramPackState rows := ⟨0,0,fun _=>0,fun _=>0,0,Array.replicate count (fun _=>0),[]⟩
  have hs : BusSpramPackInvariant width count s := ⟨hw,by simp [s],by simp [s]⟩
  obtain ⟨out,hout⟩ := busSpramPackColumns_success width count total mask hm inputs.reverse s hs rfl
    (by simp [busSpramPackUsed,s,total]) (busSpramPack_capacity total width hw)
  refine ⟨busSpramPackFlush out,?_⟩
  change (do let out ← busSpramPackColumns width mask inputs.reverse s
             pure (busSpramPackFlush out))=.ok _
  simp only [hout,bind,Except.bind,pure,Except.pure]

/-- The resolved source translator succeeds whenever its original checks and
both numerical callback stages succeed. Its dimensions/status follow from the
packing theorem, not additional hypotheses. -/
theorem busSpramPackTranslator_succeeds (rows : ℕ) (widths : List ℕ) (binPoints : List ℤ)
    (hd : widths.length=binPoints.length)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (hv : ∃ values, toUnsigned ()=.ok values)
    (mask : BusSpramPackMask) (hm : ∀ n, ∃ value, mask n=.ok value)
    (resolve : BusSpramPackResolve) (width : ℕ) (hw : 0<width) (hw64 : width ≤ 64) :
    ∃ reply, busSpramPackTranslator rows widths binPoints toUnsigned mask resolve width=.ok reply ∧
      reply.status=0 ∧ reply.output.rows=rows ∧
      reply.output.columns=busSpramBankCount widths.sum width := by
  obtain ⟨values,hvalues⟩ := hv
  obtain ⟨out,hout⟩ := busSpramPack_success width hw mask hm (busSpramPackInputs rows widths values)
  have he := busSpramPackTranslator_value rows widths binPoints toUnsigned mask resolve width
    hd hw64 values hvalues out hout
  exact ⟨_,he,busSpramPackTranslator_success rows widths binPoints toUnsigned mask resolve width hw _ he⟩

end Casper.Blocks
