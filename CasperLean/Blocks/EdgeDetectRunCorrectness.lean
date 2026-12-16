/- Physical edge_detect results from the original generated runner. -/
import CasperLean.Blocks.EdgeDetectRunValues
import CasperLean.Blocks.EdgeDetectRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- One actual generated sample needs only the current Boolean input and,
after cycle zero, the immediately preceding Boolean input. -/
theorem edgeDetect_sem_sample (kind : EdgeKind) (activeHigh : Bool)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ)
    (x : ℕ → Bool) (t : ℕ) (ht : t ≤ T)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some (edgeBit (x t)))
    (hp : 1 ≤ t → (ins[0]?.bind (·[t-1]?)).getD none =
      some (edgeBit (x (t-1)))) :
    ((Netlist.sem fuel (edgeDetect kind.mask (edgePolarity activeHigh)) ins T)[0]?.bind
      (·[t]?)).getD none =
      some (edgeBit (edgeSpec kind activeHigh (x t) (edgePrevious x t))) := by
  rw [edgeDetect_sem]
  simpa using edgeDetectRunStream_sample kind activeHigh ins T x t ht hx hp

/-- A finite present input prefix gives the exact output transition at every
cycle in that prefix, with no hypothesis on later input samples. -/
theorem edgeDetect_sem_value (kind : EdgeKind) (activeHigh : Bool)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ)
    (x : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (edgeBit (x s)))
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (edgeDetect kind.mask (edgePolarity activeHigh)) ins T)[0]?.bind
      (·[t]?)).getD none =
      some (edgeBit (edgeSpec kind activeHigh (x t) (edgePrevious x t))) :=
  edgeDetect_sem_sample kind activeHigh fuel ins T x t ht (hx t ht)
    (by intro _; exact hx (t-1) (by omega))

/-- The actual delay starts from false; the output at cycle zero still
depends on the current input and selected edge/polarity mode. -/
theorem edgeDetect_sem_startup (kind : EdgeKind) (activeHigh : Bool)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ)
    (x : ℕ → Bool)
    (hx : (ins[0]?.bind (·[0]?)).getD none = some (edgeBit (x 0))) :
    ((Netlist.sem fuel (edgeDetect kind.mask (edgePolarity activeHigh)) ins T)[0]?.bind
      (·[0]?)).getD none = some (edgeBit (edgeSpec kind activeHigh (x 0) false)) := by
  simpa [edgePrevious] using
    edgeDetect_sem_sample kind activeHigh fuel ins T x 0 (by omega) hx (by omega)

/-- The actual current-input gate makes the generated output absent when
that cycle's input is absent, regardless of its prior history. -/
theorem edgeDetect_sem_missing_current (kind : EdgeKind) (activeHigh : Bool)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) (hx : (ins[0]?.bind (·[t]?)).getD none = none) :
    ((Netlist.sem fuel (edgeDetect kind.mask (edgePolarity activeHigh)) ins T)[0]?.bind
      (·[t]?)).getD none = none := by
  rw [edgeDetect_sem]
  simpa using edgeDetectRunStream_missing_current kind activeHigh ins T t ht hx

/-- The source drawing has exactly one physical input port. -/
theorem edgeDetectRaw_input_max (kind : EdgeKind) (activeHigh : Bool) :
    ((edgeDetectRaw kind activeHigh).blocks.filterMap
      (fun x => match x.2 with | .inport m => some m | _ => none)).foldl max 0 = 1 := by
  rfl

/-- The physical `out` API samples the same original generated stream using
its sole input port and the exact finite time horizon. -/
theorem edgeDetectRaw_out_eq_sem (kind : EdgeKind) (activeHigh : Bool)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    let ins := #[(List.range (t+1)).toArray.map (fun s => inp 1 s)]
    (edgeDetectRaw kind activeHigh).out inp fuel 1 t =
      ((Netlist.sem fuel (edgeDetect kind.mask (edgePolarity activeHigh)) ins t)[0]?.bind
        (·[t]?)).getD none := by
  dsimp only
  rw [edgeDetect_generate]
  simp [Netlist.out, Netlist.sem, edgeDetectRaw]

/-- Every supported original initializer returns a graph whose physical
output port reports the selected transition from sparse local input facts. -/
theorem edgeDetect_out_sample (kind : EdgeKind) (activeHigh : Bool)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (x : ℕ → Bool)
    (hx : inp 1 t = some (edgeBit (x t)))
    (hp : 1 ≤ t → inp 1 (t-1) = some (edgeBit (x (t-1)))) :
    ∃ nl, edgeDetect kind.mask (edgePolarity activeHigh) = .ok nl ∧
      nl.out inp fuel 1 t =
        some (edgeBit (edgeSpec kind activeHigh (x t) (edgePrevious x t))) := by
  refine ⟨edgeDetectRaw kind activeHigh, edgeDetect_generate kind activeHigh, ?_⟩
  rw [edgeDetectRaw_out_eq_sem]
  apply edgeDetect_sem_sample kind activeHigh fuel _ t x t (Nat.le_refl t)
  · simpa using hx
  · intro h
    simpa [show t-1 < t+1 by omega] using hp h

end Casper.Blocks
