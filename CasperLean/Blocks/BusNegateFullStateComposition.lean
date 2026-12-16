import CasperLean.Blocks.BusNegateFullDrawing
import CasperLean.Blocks.BusNegateFullHistory

/-! Composition of the actual parallel lane registers with the aggregate clocked
interpreter. Registers start with zero *output words*. In floating mode this is
positive zero, not the result of applying the negation function to a zero input.
Arithmetic failures are collected in lane order by the represented diagnostic
observer. That observer introduces no physical port.
-/
namespace Casper.BusNegateFull

/-- Collect independently computed lane results in physical MSB-first order. -/
def collectResults : Nat → List (Except ArithmeticError Word) → Except Nat (List (Nat × Nat))
  | _, [] => .ok []
  | index, result :: rest => match result with
    | .error _ => .error index
    | .ok value => match collectResults (index + 1) rest with
      | .error i => .error i
      | .ok values => .ok ((value.bits, value.width) :: values)

def packResults (results : List (Except ArithmeticError Word)) : Except Nat Nat :=
  (collectResults 0 results).map Casper.concat

/-- Every scalar path is interpreted independently before the diagnostic/packing observer. -/
def parallelResults (c : Circuit) (bits : Nat) : List (Except ArithmeticError Word) :=
  (compile c).paths.map (fun path => pathExec path bits)

/-- Parallel scalar paths for an inherited input of explicit width `inputWidth`. -/
def parallelResultsWithWidth (inputWidth : Nat) (c : Circuit) (bits : Nat) :
    List (Except ArithmeticError Word) :=
  (compileWithWidth inputWidth c).paths.map (fun path => pathExec path bits)

/-- Zero-initialized outputs of the individual Negate registers. -/
def zeroResults (c : Circuit) : List (Except ArithmeticError Word) :=
  c.lanes.map fun l => .ok ⟨0, l.width, laneOutputMetadata c.mode l⟩

private theorem collect_compiled_paths (mode : Mode) (fracWidth : Int)
    (latency total offset index bits : Nat) (lanes : List Lane) :
    collectResults index
      ((compilePaths mode fracWidth latency total offset index lanes).map
        (fun path => pathExec path bits)) =
    pathsExec (compilePaths mode fracWidth latency total offset index lanes) bits := by
  induction lanes generalizing offset index with
  | nil => rfl
  | cons l rest ih =>
    simp only [compilePaths, List.map_cons, collectResults, pathsExec]
    rw [ih (offset + l.width) (index + 1)]
    rfl

/-- Evaluating all parallel paths then packing is the drawing interpreter. -/
theorem pack_parallelResults (c : Circuit) (bits : Nat) :
    packResults (parallelResults c bits) = busExec c bits := by
  unfold packResults parallelResults busExec
  congr 1
  exact collect_compiled_paths _ _ _ _ _ _ _ _

/-- Evaluating all inherited-width parallel paths then packing is the
inherited-width drawing interpreter. -/
theorem pack_parallelResultsWithWidth (inputWidth : Nat) (c : Circuit) (bits : Nat) :
    packResults (parallelResultsWithWidth inputWidth c bits) =
      busExecWithWidth inputWidth c bits := by
  unfold packResults parallelResultsWithWidth busExecWithWidth
  congr 1
  exact collect_compiled_paths _ _ _ _ _ _ _ _

private theorem collect_zeros (mode : Mode) (index : Nat) (lanes : List Lane) :
    collectResults index (lanes.map fun l =>
      (.ok ⟨0, l.width, laneOutputMetadata mode l⟩ : Except ArithmeticError Word)) =
    .ok (lanes.map fun l => (0, l.width)) := by
  induction lanes generalizing index with
  | nil => rfl
  | cons l rest ih => simp [collectResults, ih]

private theorem concat_zeros (lanes : List Lane) :
    Casper.concat (lanes.map fun l => (0, l.width)) = 0 := by
  induction lanes with
  | nil => rfl
  | cons l rest ih => simp [Casper.concat, ih]

/-- Packing source register initialization gives raw zero for both numeric modes. -/
theorem pack_zeroResults (c : Circuit) : packResults (zeroResults c) = .ok 0 := by
  simp [packResults, zeroResults, collect_zeros, concat_zeros, Except.map]

def eventMap {α β : Type} (f : α → β) (e : Event α) : Event β :=
  ⟨e.origin, f e.value⟩

/-- A pure observer commutes with the operational registers and the current-presence gate. -/
theorem eventPipe_map {α β : Type} (f : α → β) (L : Nat) (z : α)
    (x : Nat → Option α) (t : Nat) :
    (eventPipe L z x t).map (eventMap f) =
      eventPipe L (f z) (fun s => (x s).map f) t := by
  simp only [eventPipe_history]
  cases hnow : x t with
  | none => simp [presentGate]
  | some now =>
    simp only [Option.map_some, presentGate_some]
    by_cases hL : L ≤ t <;>
      simp [hL, Option.map_map, Function.comp_def, eventMap]

/-- The vector of all lane results is registered simultaneously for the shared latency. -/
def parallelDrawing (c : Circuit) (input : Nat → Option Nat) (t : Nat) :
    Option (Event (List (Except ArithmeticError Word))) :=
  eventPipe c.latency (zeroResults c)
    (fun s => (input s).map (parallelResults c)) t

/-- Source-shaped parallel registers and the packed aggregate register chain agree.
This is the bridge used by the clocked public interpreter; no arithmetic is
moved across initialization and no lane-order assumption is supplied. -/
theorem parallelDrawing_packed (c : Circuit) (input : Nat → Option Nat) (t : Nat) :
    (parallelDrawing c input t).map (eventMap packResults) =
      eventPipe c.latency (.ok 0) (fun s => (input s).map (busExec c)) t := by
  unfold parallelDrawing
  rw [eventPipe_map, pack_zeroResults]
  simp [Option.map_map, Function.comp_def, pack_parallelResults]

/-- Projection of the vector register state is exactly an independent lane register.
All lanes read the same previous clock, so this theorem also rules out sequential
in-place lane updates or a hidden dependency on neighboring lane payloads. -/
theorem parallel_register_projection (c : Circuit) (input : Nat → Option Nat)
    (t stage lane : Nat) :
    registers ((some (zeroResults c)).bind (fun results => results[lane]?))
      (fun s => ((input s).map (parallelResults c)).bind (fun results => results[lane]?))
      t stage =
    (registers (some (zeroResults c))
      (fun s => (input s).map (parallelResults c)) t stage).bind
        (fun results => results[lane]?) := by
  exact registers_map (fun r : Option (List (Except ArithmeticError Word)) =>
    r.bind (fun results => results[lane]?)) _ _ _ _

theorem parallel_stage_zero (c : Circuit) (input : Nat → Option Nat) (stage : Nat) :
    registers (some (zeroResults c)) (fun s => (input s).map (parallelResults c)) 0 stage =
      some (zeroResults c) := rfl

theorem parallel_stage_load (c : Circuit) (input : Nat → Option Nat) (t : Nat) :
    registers (some (zeroResults c)) (fun s => (input s).map (parallelResults c)) (t + 1) 0 =
      (input t).map (parallelResults c) := rfl

theorem parallel_stage_shift (c : Circuit) (input : Nat → Option Nat) (t stage : Nat) :
    registers (some (zeroResults c)) (fun s => (input s).map (parallelResults c))
      (t + 1) (stage + 1) =
    registers (some (zeroResults c)) (fun s => (input s).map (parallelResults c)) t stage := rfl

end Casper.BusNegateFull
