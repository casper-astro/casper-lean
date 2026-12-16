import CasperLean.Fixed.Pipeline.Cache
import CasperLean.Fixed.Pipeline.Timing

namespace Casper.Fixed.Pipeline

structure Diagram where
  drawing : Graph
  data : Cache

inductive Status where
  | maskMismatch | invalidLatency | hit | redrawn

inductive Edit where
  | clearUserData | munge | deleteLines | install (n : Nat) | clean | save

structure Result where
  status : Status
  diagram : Diagram
  edits : List Edit

/-- The mask path calls same_state, with the original arguments even after
    local conversion. The trace lists edits issued on a successful redraw. -/
def initializeDrawing (hash : Hash) (library : Bool) (old : Diagram)
    (mask : String) (args : Args) : Result :=
  if mask ≠ "pipeline" then ⟨.maskMismatch,old,[]⟩ else
  match resolve (getVar "latency" args) with
  | none => ⟨.invalidLatency,old,[]⟩
  | some n =>
    if sameState hash old.data (key args) then ⟨.hit,old,[]⟩
    else ⟨.redrawn, ⟨generate n,saveState hash library (key args)⟩,
            [.clearUserData,.munge,.deleteLines,.install n,.clean,.save]⟩

variable (hash : Hash) (lib : Bool) (old : Diagram)

theorem wrong_mask (mask : String) (h : mask ≠ "pipeline") (args : Args) :
    initializeDrawing hash lib old mask args = ⟨.maskMismatch,old,[]⟩ := by
  simp [initializeDrawing,h]

theorem rejected_before_draw (args : Args) (h : resolve (getVar "latency" args) = none) :
    initializeDrawing hash lib old "pipeline" args = ⟨.invalidLatency,old,[]⟩ := by
  simp [initializeDrawing,h]

theorem rejected_edits (k : Storage) (n : Nat) :
    let reject := fun args => initializeDrawing hash lib old "pipeline" args =
      ⟨.invalidLatency,old,[]⟩
    reject [] ∧ reject [("csp_latency",.number .double 3)] ∧
    reject [("latency",.number k (.negSucc n))] ∧ reject [("latency",.fractional)] ∧
    reject [("latency",.complex)] ∧ reject [("latency",.nonfinite)] ∧
    reject [("latency",.nonscalar)] ∧ reject [("latency",.nonnumeric)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cache_hit (v : Value) (n : Nat) (ok : resolve v = some n)
    (version : old.data.version = some 3)
    (state : old.data.state = some (hash (key (callback v))))
    (snap : old.data.snapshot = some (key (callback v))) :
    initializeDrawing hash lib old "pipeline" (callback v) = ⟨.hit,old,[]⟩ := by
  simp [initializeDrawing,(callback_order v).2,ok,state_iff,version,state,snap]

theorem redraw_miss (v : Value) (n : Nat) (ok : resolve v = some n)
    (miss : old.data.version ≠ some 3 ∨ old.data.state ≠ some (hash (key (callback v))) ∨
      old.data.snapshot ≠ some (key (callback v))) :
    initializeDrawing hash lib old "pipeline" (callback v) =
      ⟨.redrawn,⟨generate n, saveState hash lib
        [("defaults",.cell [("block_version",.number .double 2)]), ("latency",.scalar v)]⟩,
        [.clearUserData,.munge,.deleteLines,.install n,.clean,.save]⟩ := by
  have h : sameState hash old.data (key (callback v)) ≠ true := by
    rw [Ne, state_iff]
    grind
  rw [← key_order]
  simp [initializeDrawing,(callback_order v).2,ok,h]

theorem after_redraw (v : Value) (n : Nat) (ok : resolve v = some n)
    (miss : old.data.snapshot ≠ some (key (callback v))) {α : Type} [Zero α]
    (x : Nat → α) (t : Nat) :
    let next := (initializeDrawing hash lib old "pipeline" (callback v)).diagram
    output next.drawing x t = some (if t < n then 0 else x (t-n)) ∧
    (initializeDrawing hash lib next "pipeline" (callback v)).status =
      (if lib then .redrawn else .hit) := by
  rw [redraw_miss hash lib old v n ok (.inr (.inr miss))]
  refine ⟨(complete_contract n x t).1,?_⟩
  cases lib <;> simp [initializeDrawing,(callback_order v).2,ok,key_order,sameState,saveState]

/-- A matching cache is trusted by the callback. Consistency is needed
    only on that path. No hypothesis about data or graph on a miss. -/
theorem initialized_timing (v : Value) (n : Nat) (ok : resolve v = some n)
    (consistent : old.data.version = some 3 → old.data.state = some (hash (key (callback v))) →
      old.data.snapshot = some (key (callback v)) → old.drawing = generate n)
    {α : Type} [Zero α] (x : Nat → α) (t : Nat) :
    let next := (initializeDrawing hash lib old "pipeline" (callback v)).diagram
    output next.drawing x t = some (if t < n then 0 else x (t-n)) ∧
    ∀ i < n, run next.drawing x t i = some (if t ≤ i then 0 else x (t-(i+1))) := by
  have hg : (initializeDrawing hash lib old "pipeline" (callback v)).diagram.drawing =
      generate n := by
    by_cases h : old.data.version ≠ some 3 ∨ old.data.state ≠ some (hash (key (callback v))) ∨
        old.data.snapshot ≠ some (key (callback v))
    · rw [redraw_miss hash lib old v n ok h]
    · simp [not_or] at h
      rw [cache_hit hash lib old v n ok h.1 h.2.1 h.2.2]
      exact consistent h.1 h.2.1 h.2.2
  dsimp only
  rw [hg]
  exact complete_contract n x t

end Casper.Fixed.Pipeline
