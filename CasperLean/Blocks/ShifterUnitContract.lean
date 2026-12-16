/- Public resolved-family, input-side progress, capture identity and timing laws. -/
import CasperLean.Blocks.ShifterUnitRun

namespace Casper.Blocks.ShifterUnit
open Casper.HW Casper.HW.Netlist

/-- Input-side service and validity only. No output or internal correctness law is assumed.
All four ports are present, Slice's range is valid, and the mux selector is 0 or 1
with binary point zero. Enable metadata is unrestricted, as in the primitive. -/
def InputReady (width : ℕ) (offset : ℤ) (ins : Array (Array (Option TV))) (t : ℕ) : Prop :=
  ∃ sel prev pin en : TV,
    raw ins 0 t = some sel ∧ raw ins 1 t = some prev ∧
    raw ins 2 t = some pin ∧ raw ins 3 t = some en ∧
    0 ≤ offset ∧ offset + (width : ℤ) ≤ pin.ty.w ∧ sel.ty.bp = 0 ∧ sel.bits < 2

/-- Complete signed-integer resolution partition followed by the actual public runner. -/
theorem resolved_run (p : Params) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (Casper.Blocks.shifterUnit p) ins T =
      if p.dataWidth < 0 then #[]
      else #[samplePrefix (historySpec (selectedSample p.dataWidth.toNat p.pinOffset ins)
        (raw ins 3)) (T+1)] := by
  unfold Casper.Blocks.shifterUnit resolve
  split_ifs <;> simp [Netlist.sem, run_eq_contract]

theorem inputReady_selected (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (t : ℕ) (h : InputReady width offset ins t) :
    (selectedSample width offset ins t).isSome = true ∧ (raw ins 3 t).isSome = true := by
  obtain ⟨sel,prev,pin,en,hs,hp,hi,he,hlo,hhi,hbp,hsel⟩ := h
  have hslice : sliceValue width offset pin = some (slicePayload width offset pin) := by
    simp [sliceValue,hlo,hhi]
  simp [selectedSample,slicedSample,hs,hp,hi,he,hslice,selectValue,hbp,hsel,show sel.bits ≤ 1 by omega]

/-- Extract the numeric selector and range conditions from public input service. -/
theorem inputReady_bounds (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (t : ℕ) (h : InputReady width offset ins t)
    (sel prev pin : TV) (hs : raw ins 0 t = some sel)
    (hp : raw ins 1 t = some prev) (hi : raw ins 2 t = some pin) :
    0 ≤ offset ∧ offset + (width : ℤ) ≤ pin.ty.w ∧ sel.ty.bp = 0 ∧ sel.bits < 2 := by
  obtain ⟨s,p,q,en,hs',hp',hi',_,hlo,hhi,hbp,hsel⟩ := h
  rw [hs] at hs'
  rw [hp] at hp'
  rw [hi] at hi'
  cases Option.some.inj hs'
  cases Option.some.inj hp'
  cases Option.some.inj hi'
  exact ⟨hlo,hhi,hbp,hsel⟩

theorem inputReady_healthy (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (t : ℕ)
    (h0 : InputReady width offset ins 0)
    (h : ∀ j < t, InputReady width offset ins j) :
    healthy (selectedSample width offset ins) (raw ins 3) t = true := by
  apply (healthy_iff _ _ _).mpr
  exact ⟨(inputReady_selected width offset ins 0 h0).1,
    fun j hj => inputReady_selected width offset ins j (h j hj)⟩

/-- Output production for every clock of every admissible finite history, including startup.
There is no fairness requirement and no antecedent that assumes an output exists. -/
theorem productive (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T)
    (h0 : InputReady width offset ins 0)
    (h : ∀ j < t, InputReady width offset ins j) :
    ∃ out, ((drawing width offset).run ins T)[0]?.bind (·[t]?) = some (some out) := by
  have hh := inputReady_healthy width offset ins t h0 h
  obtain ⟨out,ho⟩ := Option.isSome_iff_exists.mp
    ((historySpec_presence (selectedSample width offset ins) (raw ins 3) t).trans hh)
  refine ⟨out,?_⟩
  rw [run_eq_contract]
  simp [samplePrefix,show t < T+1 by omega,ho]

/-- Every enabled input event is visible at the very next clock; the next enable is irrelevant.
The only service assumptions concern input samples at or before the captured event. -/
theorem capture_delivery (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+1 ≤ T)
    (h : ∀ j ≤ t, InputReady width offset ins j)
    (he : asserted (raw ins 3 t) = true) :
    (((drawing width offset).run ins T)[0]?.bind (·[t+1]?)).getD none =
      selectedSample width offset ins t := by
  rw [run_eq_contract]
  simp only [Array.getElem?_singleton, Option.bind_some]
  have hh := inputReady_healthy width offset ins (t+1) (h 0 (by omega))
    (by intro j hj; exact h j (by omega))
  simpa [samplePrefix,show t+1 < T+1 by omega] using
    historySpec_load (selectedSample width offset ins) (raw ins 3) t hh he

/-- A serviced disabled clock holds the exact typed state, including all metadata. -/
theorem stall_holds (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+1 ≤ T)
    (h : InputReady width offset ins t) (he : asserted (raw ins 3 t) = false) :
    (((drawing width offset).run ins T)[0]?.bind (·[t+1]?)).getD none =
      (((drawing width offset).run ins T)[0]?.bind (·[t]?)).getD none := by
  obtain ⟨hd,hen⟩ := inputReady_selected width offset ins t h
  rw [run_eq_contract]
  simpa [samplePrefix,show t+1 < T+1 by omega,show t < T+1 by omega] using
    historySpec_hold (selectedSample width offset ins) (raw ins 3) t hd hen he

/-- The contributing event is the greatest earlier enabled clock, independent of its payload.
Repeated observations across stalls are one stored event, not fresh captures. -/
theorem latest_capture (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T t j : ℕ) (ht : t ≤ T)
    (h0 : InputReady width offset ins 0)
    (h : ∀ k < t, InputReady width offset ins k)
    (hj : lastEnabled (fun k => asserted (raw ins 3 k)) t = some j) :
    j < t ∧ asserted (raw ins 3 j) = true ∧
    (∀ k, j < k → k < t → asserted (raw ins 3 k) = false) ∧
    (((drawing width offset).run ins T)[0]?.bind (·[t]?)).getD none =
      selectedSample width offset ins j := by
  obtain ⟨hjt,hej,hlast⟩ := (lastEnabled_characterization _ t j).mp hj
  refine ⟨hjt,hej,hlast,?_⟩
  have hh := inputReady_healthy width offset ins t h0 h
  rw [run_eq_contract]
  simp [samplePrefix,show t < T+1 by omega,historySpec,hh,hj]

/-- Capture identity includes both its clock and selected public input port.
The selector facts distinguish the two sources even when their payloads agree;
they are mathematical provenance, not an extra hardware output. -/
theorem latest_source (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T t j : ℕ) (ht : t ≤ T)
    (h0 : InputReady width offset ins 0)
    (h : ∀ k < t, InputReady width offset ins k)
    (hj : lastEnabled (fun k => asserted (raw ins 3 k)) t = some j)
    (sel prev pin : TV) (hs : raw ins 0 j = some sel)
    (hp : raw ins 1 j = some prev) (hi : raw ins 2 j = some pin) :
    j < t ∧ asserted (raw ins 3 j) = true ∧
      ((sel.bits = 0 ∧
        (((drawing width offset).run ins T)[0]?.bind (·[t]?)).getD none =
          some (promote prev.ty (slicePayload width offset pin).ty prev)) ∨
       (sel.bits = 1 ∧
        (((drawing width offset).run ins T)[0]?.bind (·[t]?)).getD none =
          some (promote prev.ty (slicePayload width offset pin).ty
            (slicePayload width offset pin)))) := by
  obtain ⟨hjt,hej,_,hout⟩ := latest_capture width offset ins T t j ht h0 h hj
  obtain ⟨hlo,hhi,hbp,hsel⟩ := inputReady_bounds width offset ins j (h j hjt)
    sel prev pin hs hp hi
  refine ⟨hjt,hej,?_⟩
  rcases (show sel.bits = 0 ∨ sel.bits = 1 by omega) with hz | hz
  · refine Or.inl ⟨hz,?_⟩
    rw [hout]
    simp [selectedSample,slicedSample,hs,hp,hi,sliceValue,hlo,hhi,selectValue,hbp,hz]
  · refine Or.inr ⟨hz,?_⟩
    rw [hout]
    simp [selectedSample,slicedSample,hs,hp,hi,sliceValue,hlo,hhi,selectValue,hbp,hz]

/-- No previously enabled input means typed zero inferred from cycle zero. -/
theorem startup_until_capture (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T)
    (h0 : InputReady width offset ins 0)
    (h : ∀ k < t, InputReady width offset ins k)
    (he : ∀ k < t, asserted (raw ins 3 k) = false) :
    (((drawing width offset).run ins T)[0]?.bind (·[t]?)).getD none =
      (selectedSample width offset ins 0).map (fun v => {v with bits := 0}) := by
  have hh := inputReady_healthy width offset ins t h0 h
  have hl := (lastEnabled_none (fun k => asserted (raw ins 3 k)) t).mpr he
  rw [run_eq_contract]
  simp [samplePrefix,show t < T+1 by omega,historySpec,hh,hl]

/-- A missing or invalid current data path poisons all later model state, even during stalls. -/
theorem missing_data_poison (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T t k : ℕ) (ht : t+1+k ≤ T)
    (hd : selectedSample width offset ins t = none) :
    (((drawing width offset).run ins T)[0]?.bind (·[t+1+k]?)).getD none = none := by
  have hz : historySpec (selectedSample width offset ins) (raw ins 3) (t+1) = none := by
    simp [historySpec,healthy_succ,hd]
  have hp := historySpec_poison (selectedSample width offset ins) (raw ins 3) (t+1) k hz
  rw [run_eq_contract]
  simpa [samplePrefix,show t+1+k < T+1 by omega] using hp

/-- Full arithmetic and metadata of the actual contributing event, with no
output-behavior hypothesis. The only numerical premise is fit/meaningful signed
decoding of the public previous-stage word; Slice discharges its own bound. -/
theorem latest_numeric (width : ℕ) (offset : ℤ)
    (ins : Array (Array (Option TV))) (T t j : ℕ) (ht : t ≤ T)
    (h0 : InputReady width offset ins 0)
    (h : ∀ k < t, InputReady width offset ins k)
    (hj : lastEnabled (fun k => asserted (raw ins 3 k)) t = some j)
    (sel prev pin : TV) (hs : raw ins 0 j = some sel)
    (hp : raw ins 1 j = some prev) (hi : raw ins 2 j = some pin)
    (hn : NumericValue prev) :
    ∃ out,
      (((drawing width offset).run ins T)[0]?.bind (·[t]?)).getD none = some out ∧
      out.ty = commonTy prev.ty (slicePayload width offset pin).ty ∧
      out.bits < 2^out.ty.w ∧
      denotation out = if sel.bits = 0 then denotation prev
        else denotation (slicePayload width offset pin) := by
  obtain ⟨hjt,_,_,hout⟩ := latest_capture width offset ins T t j ht h0 h hj
  obtain ⟨hlo,hhi,hbp,hsel⟩ := inputReady_bounds width offset ins j (h j hjt)
    sel prev pin hs hp hi
  let sliced := slicePayload width offset pin
  let out := if sel.bits = 0 then promote prev.ty sliced.ty prev
    else promote prev.ty sliced.ty sliced
  have hselection : selectValue sel prev sliced = some out := by
    simp [selectValue,hbp,hsel,show sel.bits ≤ 1 by omega,out]
  have hslice : sliceValue width offset pin = some sliced := by
    simp [sliceValue,hlo,hhi,sliced]
  refine ⟨out,?_,selectValue_type sel prev sliced out hselection,
    selectValue_fits sel prev sliced out hn.bits_lt (slicePayload_fits width offset pin) hselection,
    selectValue_denotation sel prev sliced out hn (slicePayload_numeric width offset pin) hselection⟩
  rw [hout]
  simp [selectedSample,slicedSample,hs,hp,hi,hslice,hselection]

end Casper.Blocks.ShifterUnit
