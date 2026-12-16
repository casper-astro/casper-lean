/- Packing/layout success needs numeric masks only at reachable exponents.
The original callback and its failures outside this finite range are retained. -/
import CasperLean.Blocks.BusSinglePortRamPackLayoutSuccess

namespace Casper.Blocks

private theorem full_success {rows : ℕ} (width bound : ℕ) (hw : width ≤ bound)
    (mask : BusSpramPackMask) (hm : ∀ n, n ≤ bound → ∃ value, mask n = .ok value)
    (s : BusSpramPackState rows) (hr : s.rawBits ≤ bound) :
    ∃ out, busSpramPackFull width mask s = .ok out := by
  obtain ⟨m, hm0⟩ := hm (width-s.bits) (by omega)
  obtain ⟨m', hm1⟩ := hm (s.rawBits-(width-s.bits)) (by omega)
  unfold busSpramPackFull
  simp only [hm0, bind, Except.bind]
  split
  · simp only [hm1, pure, Except.pure]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem advance_success {rows : ℕ} (width bound : ℕ) (hw : width ≤ bound)
    (mask : BusSpramPackMask) (hm : ∀ n, n ≤ bound → ∃ value, mask n = .ok value)
    (s : BusSpramPackState rows) (hr : s.rawBits ≤ bound) :
    ∃ out, busSpramPackAdvance width mask s = .ok out := by
  unfold busSpramPackAdvance
  split
  · obtain ⟨out, hout⟩ := full_success width bound hw mask hm s hr
    simp only [hout, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem while_success {rows : ℕ} (width count total bound : ℕ)
    (hw : width ≤ bound) (mask : BusSpramPackMask)
    (hm : ∀ n, n ≤ bound → ∃ value, mask n = .ok value)
    (s : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s)
    (hb : busSpramPackUsed width s ≤ total) (hc : total ≤ count*width)
    (hr : s.rawBits ≤ bound) : ∃ out, busSpramPackWhile width mask s = .ok out := by
  by_cases hz : s.rawBits = 0
  · refine ⟨s, ?_⟩
    rw [busSpramPackWhile_unfold]
    simp [busSpramPackBody, hz]
    rfl
  · obtain ⟨u, hu⟩ := advance_success width bound hw mask hm s hr
    obtain ⟨hsu, heu, hru⟩ := busSpramPackAdvance_spec width count total mask s u hs hb hc
      (by omega) hu
    obtain ⟨out, hout⟩ := while_success width count total bound hw mask hm u hsu
      (by rw [heu]; exact hb) hc (by omega)
    refine ⟨out, ?_⟩
    rw [busSpramPackWhile_unfold]
    simpa only [busSpramPackBody, hz, ↓reduceIte, hu, bind, Except.bind, pure, Except.pure] using hout
termination_by s.rawBits

private theorem columns_success {rows : ℕ} (width count total bound : ℕ)
    (hw : width ≤ bound) (mask : BusSpramPackMask)
    (hm : ∀ n, n ≤ bound → ∃ value, mask n = .ok value)
    (inputs : List (ℕ × BusSpramPackColumn rows))
    (hi : ∀ input ∈ inputs, input.1 ≤ bound)
    (s : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s)
    (hr : s.rawBits = 0)
    (hb : busSpramPackUsed width s+(inputs.map Prod.fst).sum ≤ total)
    (hc : total ≤ count*width) :
    ∃ out, busSpramPackColumns width mask inputs s = .ok out := by
  induction inputs generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons input inputs ih =>
    let u : BusSpramPackState rows := {s with raw := input.2, rawBits := input.1}
    have hu : BusSpramPackInvariant width count u := ⟨hs.bits_lt, hs.columns_size, hs.writes_lt⟩
    have hused : busSpramPackUsed width u = busSpramPackUsed width s+input.1 := by
      simp [busSpramPackUsed, u, hr]
    have hb' : busSpramPackUsed width u+(inputs.map Prod.fst).sum ≤ total := by
      simpa [List.map_cons, List.sum_cons, hused, Nat.add_assoc] using hb
    obtain ⟨v, hv⟩ := while_success width count total bound hw mask hm u hu (by omega) hc
      (hi input (by simp))
    obtain ⟨hsv, hev, hrv⟩ := busSpramPackWhile_spec width count total mask u v hu (by omega) hc hv
    obtain ⟨out, hout⟩ := ih (by intro x hx; exact hi x (by simp [hx])) v hsv hrv
      (by rw [hev]; exact hb')
    refine ⟨out, ?_⟩
    change (do let v ← busSpramPackWhile width mask u
               busSpramPackColumns width mask inputs v) = .ok out
    simpa only [hv, bind, Except.bind] using hout

/-- The actual source packing loop needs successful masks only through a bound
on the selected bank width and input-column widths. Masks beyond that bound may fail. -/
theorem busSpramPack_success_bounded_masks {rows : ℕ} (width bound : ℕ)
    (hw : 0 < width) (hwb : width ≤ bound) (mask : BusSpramPackMask)
    (hm : ∀ n, n ≤ bound → ∃ value, mask n = .ok value)
    (inputs : List (ℕ × BusSpramPackColumn rows))
    (hi : ∀ input ∈ inputs, input.1 ≤ bound) :
    ∃ out, busSpramPack width mask inputs = .ok out := by
  let total := (inputs.map Prod.fst).sum
  let count := busSpramBankCount total width
  let s : BusSpramPackState rows := ⟨0,0,fun _ => 0,fun _ => 0,0,Array.replicate count (fun _ => 0),[]⟩
  have hs : BusSpramPackInvariant width count s := ⟨hw, by simp [s], by simp [s]⟩
  obtain ⟨out, hout⟩ := columns_success width count total bound hwb mask hm inputs.reverse
    (by simpa using hi) s hs rfl (by simp [busSpramPackUsed, s, total])
    (busSpramPack_capacity total width hw)
  refine ⟨busSpramPackFlush out, ?_⟩
  change (do let out ← busSpramPackColumns width mask inputs.reverse s
             pure (busSpramPackFlush out)) = .ok _
  simp only [hout, bind, Except.bind, pure, Except.pure]

/-- Bounded mask success suffices for the actual translator, with its original
error order, resolved input columns and final numerical interpretation unchanged. -/
theorem busSpramPackTranslator_succeeds_bounded_masks (rows bound : ℕ)
    (widths : List ℕ) (binPoints : List ℤ) (hd : widths.length = binPoints.length)
    (hi : ∀ w ∈ widths, w ≤ bound)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (hv : ∃ values, toUnsigned () = .ok values)
    (mask : BusSpramPackMask) (hm : ∀ n, n ≤ bound → ∃ value, mask n = .ok value)
    (resolve : BusSpramPackResolve) (width : ℕ)
    (hw : 0 < width) (hw64 : width ≤ 64) (hwb : width ≤ bound) :
    ∃ reply, busSpramPackTranslator rows widths binPoints toUnsigned mask resolve width = .ok reply ∧
      reply.status = 0 ∧ reply.output.rows = rows ∧
      reply.output.columns = busSpramBankCount widths.sum width := by
  obtain ⟨values, hvalues⟩ := hv
  have hinputs : ∀ input ∈ busSpramPackInputs rows widths values, input.1 ≤ bound := by
    intro input hin
    have hmem : input.1 ∈ (busSpramPackInputs rows widths values).map Prod.fst :=
      List.mem_map.mpr ⟨input, hin, rfl⟩
    rw [busSpramPackInputs_widths] at hmem
    exact hi _ hmem
  obtain ⟨out, hout⟩ := busSpramPack_success_bounded_masks width bound hw hwb mask hm
    (busSpramPackInputs rows widths values) hinputs
  have he := busSpramPackTranslator_value rows widths binPoints toUnsigned mask resolve width
    hd hw64 values hvalues out hout
  exact ⟨_, he, busSpramPackTranslator_success rows widths binPoints toUnsigned mask resolve width hw _ he⟩

/-- The actual architecture tries only bank widths at most 36. A common finite
bound for those widths and the input widths covers every numeric mask call. -/
theorem busSpramPackLayout_succeeds_bounded_masks (depth rows bound : ℕ)
    (hbound : 36 ≤ bound) (optimization : String)
    (widths : List ℕ) (binPoints : List ℤ) (hd : widths.length = binPoints.length)
    (hi : ∀ w ∈ widths, w ≤ bound) (hb : 0 < widths.sum) (hcap : widths.sum ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (hv : ∃ values, toUnsigned () = .ok values)
    (mask : BusSpramPackMask) (hm : ∀ n, n ≤ bound → ∃ value, mask n = .ok value)
    (resolve : BusSpramPackResolve) :
    ∃ final, busSpramSourceLayout depth optimization
      (busSpramPackTranslator rows widths binPoints toUnsigned mask resolve) = .ok final := by
  let translate := busSpramPackTranslator rows widths binPoints toUnsigned mask resolve
  obtain ⟨result, trace⟩ := busSpramSourceLoop_terminates translate widths.sum hb hcap
    (busSpramPackTranslator_shape rows widths binPoints toUnsigned mask resolve)
    ⟨busSpramInitialWordSize depth optimization, none⟩ (busSpramInitialWordSize_mem depth optimization)
  obtain ⟨final, hfinal⟩ := trace.success (by
    intro w hw
    have hp : 0 < w ∧ w ≤ 64 ∧ w ≤ bound := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      omega
    obtain ⟨reply, hr, hs, _, _⟩ := busSpramPackTranslator_succeeds_bounded_masks rows bound
      widths binPoints hd hi toUnsigned hv mask hm resolve w hp.1 hp.2.1 hp.2.2
    exact ⟨reply, hr, hs⟩) (busSpramInitialWordSize_mem depth optimization)
  exact ⟨final, trace.actual.trans hfinal⟩

/-- Source-stage execution from numeric masks only at reachable exponents.
For the standard 18-bit component format the required range is 0 through 36. -/
noncomputable def fsbPackedSourceExecutionOfBoundedMasks (p : FftStageNP)
    (hn : 0 < p.nInputs) (hw : 0 < p.inputBitWidth)
    (hcap : busSpramZeroBits (fftStageNBramParams p) ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns (fftStageNDepth p)
      ((fftStageNBramParams p).lanes.map Prod.fst).length))
    (hv : ∃ values, toUnsigned () = .ok values)
    (mask : BusSpramPackMask)
    (hm : ∀ n, n ≤ max 36 p.inputBitWidth → ∃ value, mask n = .ok value)
    (resolve : BusSpramPackResolve) : FftStageNBramSourceExecution p := by
  have hb : 0 < ((fftStageNBramParams p).lanes.map Prod.fst).sum := by
    simp only [fftStageNBramParams, List.map_replicate, List.sum_replicate]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hn) hw
  have hd : ((fftStageNBramParams p).lanes.map Prod.fst).length =
      ((fftStageNBramParams p).lanes.map Prod.snd).length := by simp
  have hi : ∀ w ∈ (fftStageNBramParams p).lanes.map Prod.fst, w ≤ max 36 p.inputBitWidth := by
    intro w h
    simp only [fftStageNBramParams, List.map_replicate, List.mem_replicate] at h
    rcases h with ⟨_, rfl⟩
    exact le_max_right _ _
  have hex := busSpramPackLayout_succeeds_bounded_masks (fftStageNDepth p) (fftStageNDepth p)
    (max 36 p.inputBitWidth) (le_max_left _ _) "Speed"
    ((fftStageNBramParams p).lanes.map Prod.fst) ((fftStageNBramParams p).lanes.map Prod.snd)
    hd hi hb hcap toUnsigned hv mask hm resolve
  exact fsbPackedSourceExecution p hn hw hcap toUnsigned mask resolve
    (Classical.choose hex) (Classical.choose_spec hex)

/-- The bounded constructor retains the exact source callback on all arguments,
including possible errors outside the proved reachable range. -/
theorem fsbPackedSourceExecutionOfBoundedMasks_translate (p : FftStageNP)
    (hn : 0 < p.nInputs) (hw : 0 < p.inputBitWidth)
    (hcap : busSpramZeroBits (fftStageNBramParams p) ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns (fftStageNDepth p)
      ((fftStageNBramParams p).lanes.map Prod.fst).length))
    (hv : ∃ values, toUnsigned () = .ok values)
    (mask : BusSpramPackMask)
    (hm : ∀ n, n ≤ max 36 p.inputBitWidth → ∃ value, mask n = .ok value)
    (resolve : BusSpramPackResolve) :
    (fsbPackedSourceExecutionOfBoundedMasks p hn hw hcap toUnsigned hv mask hm resolve).translate =
      fsbPackedTranslator p toUnsigned mask resolve := rfl

end Casper.Blocks
