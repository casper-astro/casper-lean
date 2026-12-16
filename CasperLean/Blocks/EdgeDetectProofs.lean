/- Universal transition detection for the actual edge_detect drawing. -/
import CasperLean.Core.EvalLemmas
import CasperLean.Blocks.Timing

namespace Casper.Blocks
open Casper.HW

/-- The three supported edge selections in the mask. -/
inductive EdgeKind | rising | falling | both
  deriving DecidableEq, Repr

def EdgeKind.mask : EdgeKind → String
  | .rising => "Rising" | .falling => "Falling" | .both => "Both"

def edgePolarity (activeHigh : Bool) : String :=
  if activeHigh then "Active High" else "Active Low"

/-- A one-bit Boolean wire, with a raw representation fitting its width. -/
def edgeBit (x : Bool) : TV := ⟨{ w := 1, bool := true }, if x then 1 else 0⟩

/-- The previous sample, using the delay's zero initial condition at cycle zero. -/
def edgePrevious (x : ℕ → Bool) (t : ℕ) : Bool := if 1 ≤ t then x (t - 1) else false

/-- Detection is a predicate on the current and previous samples. Polarity changes
the level denoting detection; it does not change which transition is detected. -/
def edgeSpec (kind : EdgeKind) (activeHigh now previous : Bool) : Bool :=
  let detected := match kind with
    | .rising => now && !previous
    | .falling => !now && previous
    | .both => xor now previous
  if activeHigh then detected else !detected

private def edgeLogic (kind : EdgeKind) (activeHigh : Bool) : LogicFn :=
  match kind, activeHigh with
  | .rising, true => .nor | .falling, true => .and | .both, true => .xnor
  | .rising, false => .or | .falling, false => .nand | .both, false => .xor

private def edgeDrawing (kind : EdgeKind) (activeHigh : Bool) : Netlist EdgeV where
  blocks := [(.inp, .inport 1), (.delay, .delay 1 false), (.inverter, .inverter 0),
    (.edgeOp, .logical (edgeLogic kind activeHigh) 2 0), (.out, .outport 1)]
  wires := [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .inverter, 1⟩,
    ⟨.inverter, 1, .edgeOp, 1⟩, ⟨.delay, 1, .edgeOp, 2⟩, ⟨.edgeOp, 1, .out, 1⟩]
  name
    | .inp => "in" | .delay => "Delay" | .inverter => "Inverter"
    | .edgeOp => "edge_op" | .out => "out"

private theorem edgeDrawing_generated (kind : EdgeKind) (activeHigh : Bool) :
    edgeDetect kind.mask (edgePolarity activeHigh) = .ok (edgeDrawing kind activeHigh) := by
  cases kind <;> cases activeHigh <;> rfl

private theorem edgeLogic_eval (kind : EdgeKind) (activeHigh now previous : Bool) :
    (Prim.logical (edgeLogic kind activeHigh) 2 0).evalComb
      [edgeBit (!now), edgeBit previous] = some (edgeBit (edgeSpec kind activeHigh now previous)) := by
  cases kind <;> cases activeHigh <;> cases now <;> cases previous <;> decide

/-- Every supported edge selection and polarity computes the exact transition
predicate in every cycle, including startup, on a total Boolean input stream.
This is a theorem about the netlist returned by the existing generator, under eval. -/
theorem edgeDetect_correct (kind : EdgeKind) (activeHigh : Bool)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → Bool)
    (hx : ∀ t, inp 1 t = some (edgeBit (x t))) (f : ℕ) (hf : 4 ≤ f) :
    ∃ nl, edgeDetect kind.mask (edgePolarity activeHigh) = .ok nl ∧
      ∀ t, nl.eval inp f t .out 1 =
        some (edgeBit (edgeSpec kind activeHigh (x t) (edgePrevious x t))) := by
  refine ⟨edgeDrawing kind activeHigh, edgeDrawing_generated kind activeHigh, ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by omega⟩
  let nl := edgeDrawing kind activeHigh
  have hin : ∀ t, nl.eval inp (g + 1) t .inp 1 = some (edgeBit (x t)) := by
    intro t
    rw [nl.eval_inport inp (n := 1) (by simp [nl, edgeDrawing, Netlist.prim])]
    exact hx t
  have hinv : ∀ t, nl.eval inp (g + 2) t .inverter 1 = some (edgeBit (!(x t))) := by
    intro t
    rw [nl.eval_unary0 inp (p := .inverter 0) (s := .inp) (q := 1) (sp := 1)
      (by simp [nl, edgeDrawing, Netlist.prim]) (by simp [nl, edgeDrawing, Netlist.driver])
      rfl rfl rfl rfl (by intro k h; cases h), hin]
    cases x t <;> rfl
  have hdelay : ∀ t, nl.eval inp (g + 2) t .delay 1 = some (edgeBit (edgePrevious x t)) := by
    intro t
    rw [nl.eval_delay inp (L := 1) (r := false) (s := .inp) (q := 1) (sp := 1)
      (by simp [nl, edgeDrawing, Netlist.prim]) (by simp [nl, edgeDrawing, Netlist.driver]), hin]
    simp only [Option.bind_some]
    unfold edgePrevious
    split_ifs with ht
    · exact hin (t - 1)
    · rfl
  intro t
  change nl.eval inp (g + 4) t .out 1 = _
  rw [nl.eval_outport inp (n := 1) (s := .edgeOp) (q := 1) (sp := 1)
    (by simp [nl, edgeDrawing, Netlist.prim]) (by simp [nl, edgeDrawing, Netlist.driver])]
  rw [nl.eval_binary0 inp (p := .logical (edgeLogic kind activeHigh) 2 0)
    (s₁ := .inverter) (q₁ := 1) (s₂ := .delay) (q₂ := 1) (sp := 1)
    (by simp [nl, edgeDrawing, Netlist.prim]) (by simp [nl, edgeDrawing, Netlist.driver])
    (by simp [nl, edgeDrawing, Netlist.driver]) rfl rfl rfl rfl (by intro k h; cases h), hinv, hdelay]
  exact edgeLogic_eval kind activeHigh (x t) (edgePrevious x t)

end Casper.Blocks
