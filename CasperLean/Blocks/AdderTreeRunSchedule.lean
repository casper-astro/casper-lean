/- Original source scans for an acyclic table with one early output node. -/
import CasperLean.Blocks.AdderTreeRunStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

/-- Scan layer of a drawing whose only forward reference is its early output. -/
def atrPass (e i : ℕ) : ℕ := if i=e then 1 else 0

private theorem atrMask_complete (table : CORTable) (e : ℕ) :
    corMask table (atrPass e) 2 0 = table.map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    by_cases he : i=e <;> simp [corMask,corReady,atrPass,he]

private theorem atrInputs_ready {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (T : ℕ) (table : CORTable) (e pass i : ℕ) (hs : table.size=nl.blocks.length)
    (_hi : i < table.size) (hr : atrPass e i=pass)
    (h : ∀ j < (runPrim nl i).arity, ∀ s q,
      ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) →
        s < nl.blocks.length ∧ s≠e ∧ (i≠e → s < i)) :
    runInputs nl T (corMask table (atrPass e) pass i) i =
      runInputs nl T (table.map some) i := by
  apply runInputs_congr
  intro j hj s q hd
  obtain ⟨hs',hne,hle⟩ := h j hj s q hd
  have hst : s < table.size := by omega
  rw [corMask_get]
  have hready : corReady (atrPass e) pass i s := by
    by_cases hie : i=e
    · simp [atrPass,hie] at hr
      subst pass
      simp [corReady,atrPass,hne]
    · have hsi := hle hie
      simp [atrPass,hie] at hr
      subst pass
      simp [corReady,atrPass,hne,hsi]
  simp [hready,hst]

/-- Two scans of the unchanged original block order finish a drawing with
one early outport. Every other present dependency points strictly backward. -/
theorem atrSchedule_two {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (table : CORTable) (e : ℕ)
    (hs : table.size=nl.blocks.length) (heq : RunEquations nl ins T table)
    (he : e < nl.blocks.length) (he0 : 0 < e)
    (h : ∀ i < nl.blocks.length, ∀ j < (runPrim nl i).arity, ∀ s q,
      ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) →
        s < nl.blocks.length ∧ s≠e ∧ (i≠e → s < i))
    (hp : runPrim nl e = .outport 2)
    (late : ∃ s, e ≤ s ∧ ((runDrivers nl)[e]!)[0]?.getD none=some (s,1)) :
    runSchedule nl ins T=table.map some := by
  have hscan (pass : ℕ) : runScan nl ins T (corMask table (atrPass e) pass 0) =
      (corMask table (atrPass e) (pass+1) 0,corChanged (atrPass e) pass table.size) := by
    apply corScan nl ins T table (atrPass e) pass hs heq
    · intro i hi hr
      exact atrInputs_ready nl T table e pass i hs hi hr (h i (by omega))
    · intro i hi hr
      have hie : i=e := by
        by_contra hn
        simp [atrPass,hn] at hr
      subst i
      have hp0 : pass=0 := by simpa [atrPass] using hr
      subst pass
      obtain ⟨s,hse,hd⟩ := late
      have hne : s≠e := (h e he 0 (by simp [hp,Prim.arity]) s 1 hd).2.1
      simp [runInputs,hp,Prim.arity,hd,corMask_get,corReady,atrPass,hne,
        show ¬s < e by omega]
  have hchanged (pass : ℕ) (hp : pass < 2) : corChanged (atrPass e) pass table.size=true := by
    simp only [corChanged,decide_eq_true_eq]
    rcases (show pass=0 ∨ pass=1 by omega) with rfl|rfl
    · exact ⟨0,by omega,by simp [atrPass,show 0≠e by omega]⟩
    · exact ⟨e,by omega,by simp [atrPass]⟩
  have hh := runSchedule_of_scans nl ins T 2 (fun pass=>corMask table (atrPass e) pass 0)
    (by omega) (by simpa [hs] using corMask_zero table (atrPass e))
    (by intro pass hp; rw [hscan,hchanged pass hp]) (by simp [hs])
    (by intro i hi; rw [atrMask_complete]; simp [show i < table.size by omega])
  simpa only [atrMask_complete] using hh

/-- One scan suffices when even the output bypass reads an earlier row. -/
theorem atrSchedule_one {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (table : CORTable)
    (hs : table.size=nl.blocks.length) (heq : RunEquations nl ins T table)
    (htop : RunTopological nl) (hn : 0<nl.blocks.length) :
    runSchedule nl ins T=table.map some := by
  let states := fun k=>if k=0 then Array.replicate nl.blocks.length none else table.map some
  have hscan := runScan_of_topological nl ins T table hs htop heq hn
  have hh := runSchedule_of_scans nl ins T 1 states (by omega) (by simp [states])
    (by
      intro i hi
      have hi0 : i=0 := by omega
      subst i
      simpa [states] using hscan)
    (by simp [states,hs])
    (by intro i hi; simp [states,show i<table.size by omega])
  simpa [states] using hh

end Casper.Blocks
