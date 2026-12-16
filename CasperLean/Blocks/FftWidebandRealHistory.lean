import CasperLean.Blocks.PipelineComplete

/-!
Clock-indexed wrapper registers.  The executable recursion adds one physical
register per stage; its specification uses a direct historical index.  The
seed is explicit model initialization, not an asserted System Generator reset.
-/
namespace Casper.FftWidebandReal

def clockPipe {α : Type} : Nat → α → (Nat → α) → Nat → α
  | 0, _, input => input
  | depth + 1, seed, input => fun time =>
      match time with
      | 0 => seed
      | time + 1 => clockPipe depth seed input time

def clockHistory {α : Type} (depth : Nat) (seed : α) (input : Nat → α)
    (time : Nat) : α :=
  if depth ≤ time then input (time - depth) else seed

theorem clockPipe_history {α : Type} (depth : Nat) (seed : α)
    (input : Nat → α) (time : Nat) :
    clockPipe depth seed input time = clockHistory depth seed input time := by
  induction depth generalizing time with
  | zero => simp [clockPipe, clockHistory]
  | succ depth ih =>
    cases time with
    | zero => simp [clockPipe, clockHistory]
    | succ time =>
      simpa [clockPipe, clockHistory, Nat.succ_le_succ_iff] using ih time

theorem clockPipe_delivery {α : Type} (depth : Nat) (seed : α)
    (input : Nat → α) (event : Nat) :
    clockPipe depth seed input (event + depth) = input event := by
  simp [clockPipe_history, clockHistory]

theorem clockPipe_startup {α : Type} (depth : Nat) (seed : α)
    (input : Nat → α) (time : Nat) (before : time < depth) :
    clockPipe depth seed input time = seed := by
  simp [clockPipe_history, clockHistory, Nat.not_le.mpr before]

theorem clockPipe_stage_initial {α : Type} (stage : Nat) (seed : α)
    (input : Nat → α) : clockPipe (stage + 1) seed input 0 = seed := rfl

theorem clockPipe_stage_step {α : Type} (stage : Nat) (seed : α)
    (input : Nat → α) (time : Nat) :
    clockPipe (stage + 1) seed input (time + 1) = clockPipe stage seed input time := rfl

theorem clockPipe_composition {α : Type} (first second : Nat) (seed : α)
    (input : Nat → α) (time : Nat) :
    clockPipe second seed (clockPipe first seed input) time =
      clockPipe (second + first) seed input time := by
  induction second generalizing time with
  | zero => simp only [clockPipe, Nat.zero_add]
  | succ second ih =>
    cases time with
    | zero => simp [clockPipe, Nat.succ_add]
    | succ time => simpa [clockPipe, Nat.succ_add] using ih time

def pipeOrigin (depth time : Nat) : Option Nat :=
  if depth ≤ time then some (time - depth) else none

theorem pipe_origin_delivery (depth event : Nat) :
    pipeOrigin depth (event + depth) = some event := by
  simp [pipeOrigin]

theorem pipe_origin_unique (depth time event : Nat)
    (present : pipeOrigin depth time = some event) : time = event + depth := by
  unfold pipeOrigin at present
  split at present
  · simp only [Option.some.injEq] at present
    omega
  · cases present

theorem pipeline_event_identity (depth first second : Nat) :
    (first + depth = second + depth ↔ first = second) ∧
    (first + depth < second + depth ↔ first < second) := by omega

/-- Exact bridge to the accepted pipeline interpreter on total typed data.
The recursive wrapper registers and the accepted Netlist semantics agree at
every point of every finite prefix.  Zero startup is the accepted model seed. -/
theorem accepted_pipeline_bridge (depth fuel horizon time : Nat)
    (ty : Casper.HW.Ty) (input : Nat → Nat) (within : time ≤ horizon) :
    ((Casper.HW.Netlist.sem fuel (Casper.Blocks.pipeline (depth : Int))
      #[(List.range (horizon + 1)).toArray.map (fun t =>
        some (⟨ty, input t⟩ : Casper.HW.TV))] horizon)[0]?.bind (·[time]?)).getD none =
      some ⟨ty, clockPipe depth 0 input time⟩ := by
  have bridge := Casper.Blocks.pipeline_complete depth fuel horizon time ty input within
  unfold Casper.Blocks.PipelineContract at bridge
  rw [bridge, clockPipe_history]
  unfold clockHistory
  by_cases before : time < depth
  · simp [before, Nat.not_le.mpr before]
  · simp [before, Nat.le_of_not_gt before]

def finiteTrace {α : Type} (trace : Nat → α) : Nat → List α
  | 0 => []
  | length + 1 => finiteTrace trace length ++ [trace length]

theorem finiteTrace_length {α : Type} (trace : Nat → α) (length : Nat) :
    (finiteTrace trace length).length = length := by
  induction length with
  | zero => rfl
  | succ length ih => simp [finiteTrace, ih]

theorem finiteTrace_extension {α : Type} (trace : Nat → α) (length : Nat) :
    finiteTrace trace (length + 1) = finiteTrace trace length ++ [trace length] := rfl

end Casper.FftWidebandReal
