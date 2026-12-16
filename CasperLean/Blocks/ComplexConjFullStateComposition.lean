import CasperLean.Blocks.ComplexConjFullDrawing
import CasperLean.Blocks.ComplexConjFullHistory

/-!
Source-shaped state composition. Every real component is stored separately from
its imaginary primitive result, including when that primitive reports an error.
Thus the diagnostic observer cannot erase the real branch's internal state.
Projection commutes with the simultaneous registers; grouping all real fields
into the single source Delay is a pure packing observation of this same state.
-/
namespace CasperLean.ComplexConjFull

open Casper.BusNegateFull (ArithmeticError Word Event eventPipe eventPipe_map eventMap
  registers registers_map registers_history runOperations laneOutputMetadata)

abbrev LaneBranches := Nat × Except ArithmeticError Word

/-- Read both source branches. The imaginary error does not short-circuit the
raw real branch; only the later public diagnostic observer collects errors. -/
def pathBranches (inputWidth : Nat) (p : PairPath) (bits : Nat) : LaneBranches :=
  (Casper.sliceMSB inputWidth (p.realField * p.lane.width) p.lane.width bits,
    runOperations p.operations
      ⟨Casper.sliceMSB inputWidth (p.imagField * p.lane.width) p.lane.width bits,
        p.lane.width, .signedFixed p.lane.bp⟩)

/-- Observe one real/imaginary pair after its registers. -/
def observeLaneBranches (branches : LaneBranches) : Except ArithmeticError ComplexWord :=
  branches.2.map (fun im => ⟨branches.1, im.bits⟩)

theorem pathBranches_observed (inputWidth : Nat) (p : PairPath) (bits : Nat) :
    observeLaneBranches (pathBranches inputWidth p bits) = pathExec inputWidth p bits := rfl

/-- All real and imaginary source paths evaluated independently at one clock. -/
def pathBranchResults (inputWidth : Nat) (c : Circuit) (bits : Nat) : List LaneBranches :=
  (compile c).paths.map (fun p => pathBranches inputWidth p bits)

/-- Literal raw-zero output initialization, including floating-point Negates. -/
def zeroBranchResults (c : Circuit) : List LaneBranches :=
  List.replicate c.count
    (0, .ok ⟨0, c.width, laneOutputMetadata c.mode c.lane⟩)

/-- The downstream join/permutation observer retains the first error diagnostic
or packs successful adjacent component pairs in their physical order. -/
def observePathBranches (w : Nat) (results : List LaneBranches) : Except Nat Nat :=
  (collect 0 (results.map observeLaneBranches)).map (pack w)

/-- Source branch evaluation followed by the public observer is the drawing's
actual combinational interpreter, with all arithmetic failures retained. -/
theorem pathBranchResults_observed (inputWidth : Nat) (c : Circuit) (bits : Nat) :
    observePathBranches c.width (pathBranchResults inputWidth c bits) =
      eval inputWidth c bits := by
  simp [observePathBranches, pathBranchResults, eval, evalDrawing,
    List.map_map, Function.comp_def, pathBranches_observed]
  rfl

private theorem collect_zeroPairs (n index : Nat) :
    collect index (List.replicate n
      (.ok ⟨0, 0⟩ : Except ArithmeticError ComplexWord)) =
      .ok (List.replicate n ⟨0, 0⟩) := by
  induction n generalizing index with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, collect, ih]

private theorem pack_zeroPairs (w n : Nat) :
    pack w (List.replicate n ⟨0, 0⟩) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pack] at ih ⊢
    simp [List.replicate_succ, fields, Casper.concat, ih]

/-- Zero initialization is applied after negation, preserving positive raw zero
at startup instead of the negative-zero output of floating negation. -/
theorem zeroBranchResults_observed (c : Circuit) :
    observePathBranches c.width (zeroBranchResults c) = .ok 0 := by
  simp [observePathBranches, zeroBranchResults, List.map_replicate,
    observeLaneBranches, Except.map, collect_zeroPairs, pack_zeroPairs]

/-- Source clocked state before downstream observation. All branches use the
same configured latency and the same admission clock. -/
def sourceBranchClock (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t : Nat) : Option (Event (List LaneBranches)) :=
  eventPipe c.latency (zeroBranchResults c)
    (fun s => (input s).map (pathBranchResults inputWidth c)) t

/-- Main implementation-to-clock bridge: the aggregate interpreter is exactly
the observation of the actual independent source real/imaginary registers. -/
theorem sourceBranchClock_observed (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t : Nat) :
    (sourceBranchClock inputWidth c input t).map
      (eventMap (observePathBranches c.width)) =
      runClock c.latency (eval inputWidth c) input t := by
  unfold sourceBranchClock
  rw [eventPipe_map, zeroBranchResults_observed]
  simp [runClock, Option.map_map, Function.comp_def, pathBranchResults_observed]

/-- Explicit simultaneous state of every source real and imaginary register. -/
def sourceRegisters (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t stage : Nat) : Option (List LaneBranches) :=
  registers (some (zeroBranchResults c))
    (fun s => (input s).map (pathBranchResults inputWidth c)) t stage

theorem sourceRegisters_initial (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (stage : Nat) :
    sourceRegisters inputWidth c input 0 stage = some (zeroBranchResults c) := rfl

theorem sourceRegisters_load (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t : Nat) :
    sourceRegisters inputWidth c input (t + 1) 0 =
      (input t).map (pathBranchResults inputWidth c) := rfl

theorem sourceRegisters_shift (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t stage : Nat) :
    sourceRegisters inputWidth c input (t + 1) (stage + 1) =
      sourceRegisters inputWidth c input t stage := rfl

/-- Exact state content at every stage, over arbitrary unbounded histories. -/
theorem sourceRegisters_history (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t stage : Nat) :
    sourceRegisters inputWidth c input t stage =
      if stage < t then (input (t - (stage + 1))).map (pathBranchResults inputWidth c)
      else some (zeroBranchResults c) :=
  registers_history _ _ _ _

/-- A raw real component is delayed independently, even while its corresponding
imaginary primitive has an error diagnostic. -/
theorem source_register_real_projection (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t stage lane : Nat) :
    registers ((some (zeroBranchResults c)).bind (fun xs => xs[lane]?.map Prod.fst))
      (fun s => ((input s).map (pathBranchResults inputWidth c)).bind
        (fun xs => xs[lane]?.map Prod.fst)) t stage =
      (sourceRegisters inputWidth c input t stage).bind
        (fun xs => xs[lane]?.map Prod.fst) := by
  exact registers_map (fun xs : Option (List LaneBranches) =>
    xs.bind (fun ys => ys[lane]?.map Prod.fst)) _ _ _ _

/-- Each imaginary Negate observes only its own previous register state. -/
theorem source_register_imag_projection (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t stage lane : Nat) :
    registers ((some (zeroBranchResults c)).bind (fun xs => xs[lane]?.map Prod.snd))
      (fun s => ((input s).map (pathBranchResults inputWidth c)).bind
        (fun xs => xs[lane]?.map Prod.snd)) t stage =
      (sourceRegisters inputWidth c input t stage).bind
        (fun xs => xs[lane]?.map Prod.snd) := by
  exact registers_map (fun xs : Option (List LaneBranches) =>
    xs.bind (fun ys => ys[lane]?.map Prod.snd)) _ _ _ _

/-- Pack the complete real branch that the source routes through one Delay. -/
def realBus (w : Nat) (xs : List LaneBranches) : Nat :=
  Casper.concat (xs.map (fun x => (x.1, w)))

/-- Grouping all real components into the source's single bus Delay commutes
with every clock transition; no mathematical assumption about its data is needed. -/
theorem source_register_real_bus (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t stage : Nat) :
    registers ((some (zeroBranchResults c)).map (realBus c.width))
      (fun s => ((input s).map (pathBranchResults inputWidth c)).map
        (realBus c.width)) t stage =
      (sourceRegisters inputWidth c input t stage).map (realBus c.width) := by
  exact registers_map (fun xs : Option (List LaneBranches) => xs.map (realBus c.width))
    _ _ _ _

end CasperLean.ComplexConjFull
