import CasperLean.Blocks.BusMuxMultiRunValue
import CasperLean.Blocks.BusMuxCompleteValues

namespace Casper.Blocks
open Casper.HW

/-- Positive widths, source complex doubling and nonzero selector width are
computed at normalization; no particular bus/selector/time is selected. -/
structure BusMuxChecked where
  widths : List ℕ
  nonempty : 0<widths.length
  positive : ∀ w∈widths, 0<w
  choices : ℕ
  choicesPositive : 0<choices
  singleChoices : choices=1 → 2≤widths.length

def busMuxDecodeWidths : List ℤ → Except String (List {w : ℕ // 0<w})
  | [] => .ok []
  | w::ws => do
      if hw : w≤0 then throw "Need non-zero output width!"
      else
        let rest ← busMuxDecodeWidths ws
        return ⟨w.toNat,by omega⟩::rest

def busMuxFullResolve (p : BusMuxP) : Except String (Option BusMuxChecked) :=
  if hzero : p.nInputs=0 then .ok none else do
    let ws ← busMuxDecodeWidths p.nBits
    let widths := ws.map (fun w => if p.cmplx then 2*w.val else w.val)
    have hp : ∀ w∈widths, 0<w := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      have hp := x.property
      cases p.cmplx <;> simp <;> omega
    if he : 0<widths.length then
      if hs : p.nInputs=1 ∧ widths.length<2 then
        throw "Need non-zero selector division width!"
      else return some ⟨widths,he,hp,p.nInputs,by omega,by omega⟩
    else throw "Selector/data component vector is empty"
  

/-- Successful zero-input initialization is an empty drawing. Single-input mode
selects fields of ONE bus; multi-input mode selects a bus independently per field. -/
def busMuxFull (p : BusMuxP) : Except String (Netlist BM) := do
  let r ← busMuxFullResolve p
  match r with
  | none => return Netlist.mk [] [] (busMuxSingleDrawing [] p.latency p.misc).name
  | some r =>
      return if r.choices=1 then busMuxSingleDrawing r.widths p.latency p.misc
        else busMuxDrawing r.choices r.widths p.latency p.misc

/-- Every raw represented mask has exactly the source empty/error/single/multi
partition. Latency0, arbitrary latency and both complex/misc switches are kept. -/
theorem busMux_full_run (p : BusMuxP) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    (∃ e, busMuxFull p=.error e) ∨
    (busMuxFullResolve p=.ok none ∧ Netlist.sem fuel (busMuxFull p) ins T=#[]) ∨
    ∃ r : BusMuxChecked, busMuxFullResolve p=.ok (some r) ∧
      Netlist.sem fuel (busMuxFull p) ins T=
        if r.choices=1 then busMuxSingleRunStreams r.widths p.latency p.misc ins T
        else busMuxMultiRunStreams r.choices r.widths p.latency p.misc ins T := by
  cases hr : busMuxFullResolve p with
  | error e => exact Or.inl ⟨e,by simp [busMuxFull,hr,bind,Except.bind]⟩
  | ok r =>
    cases r with
    | none =>
      right;left
      refine ⟨rfl,?_⟩
      simp [busMuxFull,hr,bind,pure,Except.bind,Except.pure,Netlist.sem,Netlist.run]
      rfl
    | some r =>
      right;right
      refine ⟨r,rfl,?_⟩
      by_cases hs : r.choices=1
      · simpa [busMuxFull,hr,hs,bind,pure,Except.bind,Except.pure,Netlist.sem] using
          busMuxSingleDrawing_run r.widths p.latency p.misc ins T
      · simpa [busMuxFull,hr,hs,bind,pure,Except.bind,Except.pure,Netlist.sem] using
          busMuxDrawing_run r.choices r.widths p.latency p.misc ins T

/-- The zero mask branch clears all public ports including miscellaneous output. -/
theorem busMux_zero (p : BusMuxP) (hzero : p.nInputs=0) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) : Netlist.sem fuel (busMuxFull p) ins T=#[] := by
  simp [busMuxFull,busMuxFullResolve,hzero,bind,pure,Except.bind,Except.pure,Netlist.sem,Netlist.run]
  rfl


/-- All normalized raw mask branches use the independent arithmetic contract.
The successful checked record contains only static source parameters; it carries
no assumed output, child correctness, or execution predicate. -/
theorem busMux_full_optional (p : BusMuxP) (r : BusMuxChecked)
    (hr : busMuxFullResolve p=.ok (some r)) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t≤T) :
    ((Netlist.sem fuel (busMuxFull p) ins T)[0]?.bind (·[t]?)).getD none =
      if r.choices=1 then busMuxSingleOutputSpec r.widths p.latency ins t
      else busMuxMultiOutputSpec r.choices r.widths p.latency ins t := by
  by_cases hs : r.choices=1
  · rw [if_pos hs]
    have he : busMuxFull p=busMux (busMuxParams 1 r.widths p.latency p.misc) := by
      simp [busMuxFull,hr,hs,bind,pure,Except.bind,Except.pure,busMux_single_eq]
    rw [he]
    exact busMux_single_optional_allwidth r.widths p.latency p.misc (r.singleChoices hs)
      r.positive fuel T t ins ht
  · rw [if_neg hs]
    have hn : 2≤r.choices := by have := r.choicesPositive; omega
    have he : busMuxFull p=busMux (busMuxParams r.choices r.widths p.latency p.misc) := by
      simp [busMuxFull,hr,hs,bind,pure,Except.bind,Except.pure,busMux_multi_eq _ _ _ _ hn]
    rw [he]
    exact busMux_multi_optional_allwidth r.choices r.widths p.latency p.misc hn
      r.nonempty r.positive fuel T t ins ht

/-- The child width decoder is total, preserving every positive integer exactly
and rejecting a nonpositive width instead of clamping it to zero. -/
theorem busMux_width_decode_coverage (xs : List ℤ) :
    (∃e,busMuxDecodeWidths xs=.error e) ∨
      ∃ws,busMuxDecodeWidths xs=.ok ws ∧ ws.map (fun w => (w.val:ℤ))=xs := by
  induction xs with
  | nil => exact Or.inr ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    by_cases hx : x≤0
    · exact Or.inl ⟨"Need non-zero output width!",by simp [busMuxDecodeWidths,hx];rfl⟩
    · rcases ih with ⟨e,he⟩|⟨ws,he,hmap⟩
      · exact Or.inl ⟨e,by simp [busMuxDecodeWidths,hx,he,bind,Except.bind]⟩
      · refine Or.inr ⟨⟨x.toNat,by omega⟩::ws,?_,?_⟩
        · simp [busMuxDecodeWidths,hx,he,bind,pure,Except.bind,Except.pure]
        · simp [hmap,Int.toNat_of_nonneg (show 0≤x by omega)]

/-- Physical vendor help documents fan-in 2 through 32. The Lean generator's
other natural fan-ins remain explicit formal extensions, and no behavior is
claimed here for hardware unused-selector codes or absent samples. -/
def BusMuxDocumentedFanIn (r : BusMuxChecked) : Prop :=
  if r.choices=1 then 2≤r.widths.length ∧ r.widths.length≤32
  else 2≤r.choices ∧ r.choices≤32

end Casper.Blocks
