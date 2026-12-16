import CasperLean.Fixed.BusExpand.Graph

namespace Casper.Fixed.BusExpand

def isPort : Node → Bool
  | .output .. => true
  | _ => false

def isSink : Node → Bool
  | .sink .. => true
  | _ => false

def portnum (c : Config) : Nat :=
  1 + c.lanes.countP (fun l => l.kept && c.switches.model)

def workspaceCount (c : Config) : Nat :=
  c.lanes.countP (fun l => l.kept && c.switches.log)

def format (l : Lane) : String :=
  match l.kind with
  | .boolean => "b"
  | .discard => "X"
  | .signed => s!"f{l.width}.{l.bp}"
  | .unsigned => s!"uf{l.width}.{l.bp}"

def suffix (c : Config) : String :=
  if c.switches.showFormat && !c.lanes.isEmpty then
    ": " ++ String.intercalate "," (c.lanes.map format)
  else ""

def label (count : Nat) := if count = 1 then "workspace sink" else "workspace sinks"

def display (c : Config) : String :=
  let base := s!"{portnum c - 1} outputs" ++ suffix c
  if c.switches.log then
    base ++ s!", {workspaceCount c} {label (workspaceCount c)} ({c.switches.stem}_?)"
  else base

theorem counts_on_paths (n : Nat) (s : Switches) (xs : List Slot) :
    (xs.flatMap (laneNodes n s)).countP isPort = (if s.model then xs.length else 0) ∧
    (xs.flatMap (laneNodes n s)).countP isSink = (if s.log then xs.length else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_append, ih.1, ih.2]
    cases hl : s.log <;> cases hm : s.model <;> by_cases hb : x.lane.kind = .boolean <;>
      simp [laneNodes, hl, hm, hb, List.countP_cons, isPort, isSink, Nat.add_comm]

theorem drawn_counts (c : Config) :
    (draw c).nodes.countP isPort = (if c.switches.model then retained c.lanes else 0) ∧
    (draw c).nodes.countP isSink = (if c.switches.log then retained c.lanes else 0) := by
  have h := counts_on_paths c.lanes.length c.switches (layout c.lanes)
  rw [draw, generatedNodes, body_empty, ← layout_size]
  cases he : layout c.lanes with
  | nil => simp
  | cons x xs =>
    rw [he] at h
    simpa [List.countP_cons, isPort, isSink] using h

theorem gated_count (ls : List Lane) (b : Bool) :
    ls.countP (fun l => l.kept && b) = if b then retained ls else 0 := by
  cases b <;> simp [retained, List.countP_eq_length_filter]

theorem actual_counts (c : Config) :
    portnum c - 1 = (draw c).nodes.countP isPort ∧
    workspaceCount c = (draw c).nodes.countP isSink := by
  rw [(drawn_counts c).1, (drawn_counts c).2, portnum, workspaceCount, gated_count, gated_count]
  omega

/-- The counts come directly from physical terminals, including zero, discard
gaps, workspace only, and dual logging. Formatting still includes every gap. -/
theorem annotation_exact (c : Config) :
    let ps := (draw c).nodes.countP isPort
    let ws := (draw c).nodes.countP isSink
    display c = s!"{ps} outputs" ++
      (if c.switches.showFormat && !c.lanes.isEmpty then
        ": " ++ String.intercalate "," (c.lanes.map format) else "") ++
      (if c.switches.log then
        s!", {ws} {if ws = 1 then "workspace sink" else "workspace sinks"} ({c.switches.stem}_?)"
       else "") := by
  dsimp only [display, suffix, label]
  rw [(actual_counts c).1, (actual_counts c).2]
  cases c.switches.log <;> simp

structure Controls where
  logging : Bool
  prefixEnabled : Bool
  modelEnabled : Bool

def maskControls (on : Bool) : Controls := ⟨on,false,false⟩
def compatibilityCallback (ui : Controls) := ui

/-- CASPER-213 remains in SID 8. The checkbox callback is disabled and even
the compatibility function has no effect. Programmatic values still work. -/
theorem disabled_when_logging :
    let ui := compatibilityCallback (maskControls true)
    ui.logging = true ∧ ui.prefixEnabled = false ∧ ui.modelEnabled = false := by decide

theorem example_gap :
    display ⟨[⟨2,0,.discard⟩,⟨1,0,.boolean⟩], true,false,"out",true⟩ =
      "0 outputs: X,b, 1 workspace sink (out_?)" := by decide

end Casper.Fixed.BusExpand
