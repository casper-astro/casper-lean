import CasperLean.Blocks.BusNegateFullConfig
import CasperLean.Blocks.BusNegateFullDrawing
import CasperLean.Blocks.BusNegateFullHistory
import CasperLean.Blocks.BusNegateFullStateComposition
import CasperLean.Core.Netlist
import CasperLean.Core.Ports

/-! Complete clocked contract for the family-local represented circuit.
The model evaluates the generated split/primitive/join drawing and then uses
the explicit simultaneous-register recurrence. It does not claim an unproved
equivalence with the legacy recursive evaluator or vendor execution.
-/
namespace Casper.BusNegateFull

open Casper.HW

structure Inputs where
  din : Option Nat
  misci : Option TV
  deriving DecidableEq, Repr

/-- Ghost event identities accompany the two represented wires. They are not
additional physical ports. An error identifies the first failing arithmetic
lane in the model; the source has no overflow-output port. -/
structure Outputs where
  data : Option (Event (Except Nat Nat))
  misc : Option (Event TV)
  deriving DecidableEq, Repr

theorem Outputs.ext {a b : Outputs} (hd : a.data = b.data) (hm : a.misc = b.misc) :
    a = b := by
  cases a
  cases b
  simp_all

def dataSamples (c : Circuit) (input : Nat → Inputs) (t : Nat) :
    Option (Except Nat Nat) :=
  (input t).din.map (busExec c)

/-- Operational interpreter. Its register state advances on every clock,
including clocks with missing modeled input values. -/
def run (c : Circuit) (miscTy : Ty) (input : Nat → Inputs) (t : Nat) : Outputs :=
  ⟨eventPipe c.latency (.ok 0) (dataSamples c input) t,
    if c.misc then eventPipe c.latency ⟨miscTy, 0⟩ (fun s => (input s).misci) t
    else none⟩

/-- The public interpreter is exactly the separately registered lane drawing,
including raw-zero startup in floating mode. -/
theorem run_data_from_parallel (c : Circuit) (miscTy : Ty)
    (input : Nat → Inputs) (t : Nat) :
    (run c miscTy input t).data =
      (parallelDrawing c (fun s => (input s).din) t).map (eventMap packResults) := by
  exact (parallelDrawing_packed c (fun s => (input s).din) t).symm

/-- Independent closed-form public contract: select the contributing input
clock first, then apply the signed/sign-field mathematical bus contract. -/
def specification (c : Circuit) (miscTy : Ty) (input : Nat → Inputs) (t : Nat) : Outputs :=
  ⟨presentGate (input t).din
      (if c.latency ≤ t then
        (input (t - c.latency)).din.map
          (fun bits => ⟨some (t - c.latency), busSpec c bits⟩)
       else some ⟨none, .ok 0⟩),
   if c.misc then presentGate (input t).misci
      (if c.latency ≤ t then
        (input (t - c.latency)).misci.map
          (fun value => ⟨some (t - c.latency), value⟩)
       else some ⟨none, ⟨miscTy, 0⟩⟩)
   else none⟩

/-- Main contract: every valid circuit, all input histories and every clock.
No hypothesis assumes an output, child correctness, or implementation equality. -/
theorem complete_contract (c : Circuit) (hc : c.Valid) (miscTy : Ty)
    (input : Nat → Inputs) (t : Nat) :
    run c miscTy input t = specification c miscTy input t := by
  apply Outputs.ext
  · simp only [run, eventPipe_history, dataSamples, specification]
    cases hnow : (input t).din with
    | none => simp [presentGate]
    | some now =>
      simp only [Option.map_some, presentGate_some]
      split
      · cases hthen : (input (t - c.latency)).din with
        | none => simp
        | some bits => simp [bus_correct c hc bits]
      · rfl
  · simp [run, specification, eventPipe_history]

/-! ### Inherited input width

The `din` wire inherits its width from the surrounding design. Upstream Slices
are taken from the MSB of that actual input, so the general interpreter is
parameterized by an explicit `inputWidth`; its domain is `c.width ≤ inputWidth`.
`run`/`specification` above are exactly the equal-width specialization
(`run_eq_runWithWidth`, `specification_eq_width`). -/

def dataSamplesWithWidth (inputWidth : Nat) (c : Circuit) (input : Nat → Inputs) (t : Nat) :
    Option (Except Nat Nat) :=
  (input t).din.map (busExecWithWidth inputWidth c)

/-- Operational interpreter for an inherited input of width `inputWidth`. -/
def runWithWidth (inputWidth : Nat) (c : Circuit) (miscTy : Ty) (input : Nat → Inputs)
    (t : Nat) : Outputs :=
  ⟨eventPipe c.latency (.ok 0) (dataSamplesWithWidth inputWidth c input) t,
    if c.misc then eventPipe c.latency ⟨miscTy, 0⟩ (fun s => (input s).misci) t
    else none⟩

/-- Closed-form contract for an inherited input: the bus contract is applied to
the top `c.width` bits of the actual `inputWidth`-bit word. -/
def specificationWithWidth (inputWidth : Nat) (c : Circuit) (miscTy : Ty)
    (input : Nat → Inputs) (t : Nat) : Outputs :=
  ⟨presentGate (input t).din
      (if c.latency ≤ t then
        (input (t - c.latency)).din.map
          (fun bits => ⟨some (t - c.latency), busSpec c (bits / 2 ^ (inputWidth - c.width))⟩)
       else some ⟨none, .ok 0⟩),
   if c.misc then presentGate (input t).misci
      (if c.latency ≤ t then
        (input (t - c.latency)).misci.map
          (fun value => ⟨some (t - c.latency), value⟩)
       else some ⟨none, ⟨miscTy, 0⟩⟩)
   else none⟩

theorem run_eq_runWithWidth (c : Circuit) (miscTy : Ty) (input : Nat → Inputs) (t : Nat) :
    run c miscTy input t = runWithWidth c.width c miscTy input t := rfl

theorem specification_eq_width (c : Circuit) (miscTy : Ty) (input : Nat → Inputs)
    (t : Nat) :
    specification c miscTy input t = specificationWithWidth c.width c miscTy input t := by
  simp [specification, specificationWithWidth]

/-- General clocked contract: every valid circuit, every inherited input width
`inputWidth ≥ c.width`, all input histories and every clock. -/
theorem complete_contract_with_width (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (hw : c.width ≤ inputWidth) (miscTy : Ty) (input : Nat → Inputs) (t : Nat) :
    runWithWidth inputWidth c miscTy input t =
      specificationWithWidth inputWidth c miscTy input t := by
  apply Outputs.ext
  · simp only [runWithWidth, eventPipe_history, dataSamplesWithWidth, specificationWithWidth]
    cases hnow : (input t).din with
    | none => simp [presentGate]
    | some now =>
      simp only [Option.map_some, presentGate_some]
      split
      · cases hthen : (input (t - c.latency)).din with
        | none => simp
        | some bits => simp [bus_correct_with_width inputWidth c hc hw bits]
      · rfl
  · simp [runWithWidth, specificationWithWidth, eventPipe_history]

/-- Exact inherited-width pipeline delivery with hypotheses only on input presence. -/
theorem data_delivery_with_width (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (hw : c.width ≤ inputWidth) (miscTy : Ty) (input : Nat → Inputs)
    (s bits current : Nat) (hs : (input s).din = some bits)
    (hn : (input (s + c.latency)).din = some current) :
    (runWithWidth inputWidth c miscTy input (s + c.latency)).data =
      some ⟨some s, busSpec c (bits / 2 ^ (inputWidth - c.width))⟩ := by
  have h := eventPipe_delivery c.latency (.ok 0) (dataSamplesWithWidth inputWidth c input)
    s (busExecWithWidth inputWidth c bits) (busExecWithWidth inputWidth c current)
    (by simp [dataSamplesWithWidth, hs]) (by simp [dataSamplesWithWidth, hn])
  simpa [runWithWidth, bus_correct_with_width inputWidth c hc hw bits] using h

/-- Concrete clocked witness of the inherited-width semantics: an 8-bit `0x10`
held on `din` into one zero-latency 4-bit Wrap lane yields `1111` (15). -/
theorem wide_input_run_witness (miscTy : Ty) (t : Nat) :
    (runWithWidth 8 wideInputWitnessCircuit miscTy (fun _ => ⟨some 0x10, none⟩) t).data =
      some ⟨some t, .ok 15⟩ := by
  have h := data_delivery_with_width 8 wideInputWitnessCircuit
    (by decide) (by decide) miscTy (fun _ => ⟨some 0x10, none⟩) t 0x10 0x10 rfl rfl
  have hs : busSpec wideInputWitnessCircuit (0x10 / 2 ^ (8 - wideInputWitnessCircuit.width)) =
      .ok 15 := by decide
  rw [hs] at h
  simpa [wideInputWitnessCircuit] using h

/-- Read exactly the physical public output list, discarding ghost origins.
Arithmetic failures remain diagnostic outcomes, not invented hardware pins. -/
def publicOutputs (c : Circuit) (out : Outputs) : List (Option (Except Nat TV)) :=
  let data := out.data.map (fun e => e.value.map (fun bits => ⟨{w := c.width}, bits⟩))
  if c.misc then [data, out.misc.map (fun e => .ok e.value)] else [data]

theorem public_output_count (c : Circuit) (out : Outputs) :
    (publicOutputs c out).length = if c.misc then 2 else 1 := by
  cases hm : c.misc <;> simp [publicOutputs, hm]

theorem public_data_metadata (c : Circuit) (out : Outputs) (bits : Nat)
    (e : Event (Except Nat Nat)) (he : out.data = some e) (hv : e.value = .ok bits) :
    (publicOutputs c out).head? = some (some (.ok ⟨{w := c.width}, bits⟩)) := by
  cases hm : c.misc <;> simp [publicOutputs, he, hv, hm, Except.map]

/-- Exact pipeline delivery with hypotheses only on input presence. -/
theorem data_delivery (c : Circuit) (hc : c.Valid) (miscTy : Ty) (input : Nat → Inputs)
    (s bits current : Nat) (hs : (input s).din = some bits)
    (hn : (input (s + c.latency)).din = some current) :
    (run c miscTy input (s + c.latency)).data =
      some ⟨some s, busSpec c bits⟩ := by
  have h := eventPipe_delivery c.latency (.ok 0) (dataSamples c input)
    s (busExec c bits) (busExec c current)
    (by simp [dataSamples, hs]) (by simp [dataSamples, hn])
  simpa [run, bus_correct c hc bits] using h

theorem misc_delivery (c : Circuit) (hm : c.misc = true) (miscTy : Ty)
    (input : Nat → Inputs) (s : Nat) (value current : TV)
    (hs : (input s).misci = some value)
    (hn : (input (s + c.latency)).misci = some current) :
    (run c miscTy input (s + c.latency)).misc = some ⟨some s, value⟩ := by
  simpa [run, hm] using eventPipe_delivery c.latency ⟨miscTy, 0⟩
    (fun t => (input t).misci) s value current hs hn

theorem data_startup (c : Circuit) (miscTy : Ty) (input : Nat → Inputs) (t bits : Nat)
    (ht : t < c.latency) (hx : (input t).din = some bits) :
    (run c miscTy input t).data = some ⟨none, .ok 0⟩ := by
  simp [run, eventPipe_history, dataSamples, hx, Nat.not_le.mpr ht]

theorem misc_startup (c : Circuit) (hm : c.misc = true) (miscTy : Ty)
    (input : Nat → Inputs) (t : Nat) (value : TV)
    (ht : t < c.latency) (hx : (input t).misci = some value) :
    (run c miscTy input t).misc = some ⟨none, ⟨miscTy, 0⟩⟩ := by
  simp [run, hm, eventPipe_history, hx, Nat.not_le.mpr ht]

theorem zero_latency (c : Circuit) (hL : c.latency = 0) (hc : c.Valid)
    (miscTy : Ty) (input : Nat → Inputs) (t bits : Nat)
    (hx : (input t).din = some bits) :
    (run c miscTy input t).data = some ⟨some t, busSpec c bits⟩ := by
  simpa [hL] using data_delivery c hc miscTy input t bits bits hx (by simpa [hL] using hx)

theorem data_origin (c : Circuit) (miscTy : Ty) (input : Nat → Inputs)
    (t s : Nat) (value : Except Nat Nat)
    (h : (run c miscTy input t).data = some ⟨some s, value⟩) :
    t = s + c.latency ∧ ∃ bits, (input s).din = some bits ∧ busExec c bits = value := by
  have ho := eventPipe_origin c.latency (Except.ok 0 : Except Nat Nat) (dataSamples c input) t s value h
  refine ⟨ho.1, ?_⟩
  have hh := ho.2
  cases hx : (input s).din with
  | none => simp [dataSamples, hx] at hh
  | some bits =>
    exact ⟨bits, rfl, by simpa [dataSamples, hx] using hh⟩

theorem no_duplication (c : Circuit) (miscTy : Ty) (input : Nat → Inputs)
    (t u s : Nat) (a b : Except Nat Nat)
    (ht : (run c miscTy input t).data = some ⟨some s, a⟩)
    (hu : (run c miscTy input u).data = some ⟨some s, b⟩) : t = u :=
  eventPipe_no_duplication c.latency (Except.ok 0 : Except Nat Nat) (dataSamples c input) t u s a b ht hu

theorem event_order (c : Circuit) (miscTy : Ty) (input : Nat → Inputs)
    (t u s r : Nat) (a b : Except Nat Nat)
    (ht : (run c miscTy input t).data = some ⟨some s, a⟩)
    (hu : (run c miscTy input u).data = some ⟨some r, b⟩) :
    t < u ↔ s < r :=
  eventPipe_order c.latency (Except.ok 0 : Except Nat Nat) (dataSamples c input) t u s r a b ht hu

theorem data_misc_alignment (c : Circuit) (hc : c.Valid) (hm : c.misc = true)
    (miscTy : Ty) (input : Nat → Inputs) (s bits current : Nat) (value now : TV)
    (hd : (input s).din = some bits) (hdn : (input (s + c.latency)).din = some current)
    (hm0 : (input s).misci = some value) (hmn : (input (s + c.latency)).misci = some now) :
    (run c miscTy input (s + c.latency)).data = some ⟨some s, busSpec c bits⟩ ∧
    (run c miscTy input (s + c.latency)).misc = some ⟨some s, value⟩ :=
  ⟨data_delivery c hc miscTy input s bits current hd hdn,
    misc_delivery c hm miscTy input s value now hm0 hmn⟩

/-- Losslessness under continuous input-side availability. There is one output
event for each input event, including an explicitly reported arithmetic error. -/
theorem all_events_delivered (c : Circuit) (hc : c.Valid) (miscTy : Ty)
    (input : Nat → Inputs) (h : ∀ t, ∃ x, (input t).din = some x) (s : Nat) :
    ∃ bits, (input s).din = some bits ∧
      (run c miscTy input (s + c.latency)).data = some ⟨some s, busSpec c bits⟩ := by
  obtain ⟨bits, hb⟩ := h s
  obtain ⟨current, hn⟩ := h (s + c.latency)
  exact ⟨bits, hb, data_delivery c hc miscTy input s bits current hb hn⟩

/-- Every valid configuration is inhabited by an infinite useful history,
including every latency, every positive lane count, both modes, all overflow
policies, and either misc setting. No output-side service assumption is used. -/
theorem productive_operation (c : Circuit) (hc : c.Valid) (miscTy : Ty) (side : TV) :
    ∃ out, out < 2 ^ c.width ∧
      ∀ s, (run c miscTy (fun _ => ⟨some 0, some side⟩) (s + c.latency)).data =
        some ⟨some s, .ok out⟩ := by
  obtain ⟨out, ho⟩ := bus_zero_productive c hc
  refine ⟨out, bus_width c hc 0 out ho, ?_⟩
  intro s
  have hs := data_delivery c hc miscTy (fun _ => ⟨some 0, some side⟩)
    s 0 0 rfl rfl
  rw [← bus_correct c hc 0, ho] at hs
  exact hs

theorem prefix_consistency (c : Circuit) (miscTy : Ty) (x y : Nat → Inputs)
    (T t : Nat) (ht : t ≤ T) (h : ∀ s ≤ T, x s = y s) :
    run c miscTy x t = run c miscTy y t := by
  apply Outputs.ext
  · exact eventPipe_prefix c.latency (.ok 0) (dataSamples c x) (dataSamples c y)
      T t ht (by intro s hs; simp [dataSamples, h s hs])
  · simp only [run]
    split
    · exact eventPipe_prefix c.latency ⟨miscTy, 0⟩ (fun s => (x s).misci)
        (fun s => (y s).misci) T t ht (by intro s hs; rw [h s hs])
    · rfl

def trace (c : Circuit) (miscTy : Ty) (input : Nat → Inputs) (T : Nat) : List Outputs :=
  (List.range (T + 1)).map (run c miscTy input)

theorem trace_length (c : Circuit) (miscTy : Ty) (input : Nat → Inputs) (T : Nat) :
    (trace c miscTy input T).length = T + 1 := by simp [trace]

theorem trace_contract (c : Circuit) (hc : c.Valid) (miscTy : Ty)
    (input : Nat → Inputs) (T : Nat) :
    trace c miscTy input T = (List.range (T + 1)).map (specification c miscTy input) := by
  apply List.map_congr_left
  intro t _
  exact complete_contract c hc miscTy input t

theorem trace_prefix (c : Circuit) (miscTy : Ty) (input : Nat → Inputs) (T U : Nat)
    (h : T ≤ U) : (trace c miscTy input U).take (T + 1) = trace c miscTy input T := by
  simp [trace, ← List.map_take, List.take_range, Nat.min_eq_left (by omega : T + 1 ≤ U + 1)]

/-- End-to-end entry point includes frontend errors and successful empty graphs. -/
def executeResolved (r : RawConfig) (miscTy : Ty) (input : Nat → Inputs) (T : Nat) :
    Except ConfigError (List (List (Option (Except Nat TV)))) :=
  match resolve r with
  | .error e => .error e
  | .ok none => .ok []
  | .ok (some c) => .ok ((trace c miscTy input T).map (publicOutputs c))

theorem resolved_contract (r : RawConfig) (miscTy : Ty) (input : Nat → Inputs) (T : Nat) :
    executeResolved r miscTy input T =
      match resolve r with
      | .error e => .error e
      | .ok none => .ok []
      | .ok (some c) => .ok ((List.range (T + 1)).map
          (fun t => publicOutputs c (specification c miscTy input t))) := by
  cases hr : resolve r with
  | error e => simp [executeResolved, hr]
  | ok value =>
    cases value with
    | none => simp [executeResolved, hr]
    | some c =>
      simp [executeResolved, hr, trace_contract c (resolve_valid r c hr),
        List.map_map, Function.comp_def]

/-- End-to-end entry point for an inherited input of explicit width `inputWidth`. -/
def executeResolvedWithWidth (inputWidth : Nat) (r : RawConfig) (miscTy : Ty)
    (input : Nat → Inputs) (T : Nat) :
    Except ConfigError (List (List (Option (Except Nat TV)))) :=
  match resolve r with
  | .error e => .error e
  | .ok none => .ok []
  | .ok (some c) => .ok ((List.range (T + 1)).map
      (fun t => publicOutputs c (runWithWidth inputWidth c miscTy input t)))

/-- Resolved inherited-width contract. The premise states the drawing-level
domain: every resolved active bus fits inside the inherited input. -/
theorem resolved_contract_with_width (inputWidth : Nat) (r : RawConfig)
    (hw : ∀ c, resolve r = .ok (some c) → c.width ≤ inputWidth)
    (miscTy : Ty) (input : Nat → Inputs) (T : Nat) :
    executeResolvedWithWidth inputWidth r miscTy input T =
      match resolve r with
      | .error e => .error e
      | .ok none => .ok []
      | .ok (some c) => .ok ((List.range (T + 1)).map
          (fun t => publicOutputs c (specificationWithWidth inputWidth c miscTy input t))) := by
  cases hr : resolve r with
  | error e => simp [executeResolvedWithWidth, hr]
  | ok value =>
    cases value with
    | none => simp [executeResolvedWithWidth, hr]
    | some c =>
      simp only [executeResolvedWithWidth, hr]
      congr 1
      apply List.map_congr_left
      intro t _
      rw [complete_contract_with_width inputWidth c (resolve_valid r c hr) (hw c hr)]

theorem empty_has_no_interface (r : RawConfig) (h : resolve r = .ok none)
    (miscTy : Ty) (input : Nat → Inputs) (T : Nat) :
    executeResolved r miscTy input T = .ok [] := by simp [executeResolved, h]

theorem disabled_misc_absent (c : Circuit) (hm : c.misc = false) (miscTy : Ty)
    (input : Nat → Inputs) (t : Nat) : (run c miscTy input t).misc = none := by
  simp [run, hm]

theorem missing_current_suppresses_data (c : Circuit) (miscTy : Ty)
    (input : Nat → Inputs) (t : Nat) (h : (input t).din = none) :
    (run c miscTy input t).data = none := by
  simp [run, eventPipe, dataSamples, h]

/- Parent and delegated cache transitions. The host supplies existing direct
children, link metadata, the hash function and empty-field re-evaluation.
The two children never share a cache or a cache-hit decision. -/

def expandKey (d : Drawing) (outputNum : Value := num 2) : Args :=
  keyed [("mode",text "divisions of equal size"),("outputNum",num 2),("outputWidth",num 8),
    ("outputBinaryPt",num 7),("outputArithmeticType",num 1),("outputToWorkspace",text "off"),
    ("variablePrefix",text "out"),("outputToModelAsWell",text "off"),
    ("block_version",num 1),("draw_version",num 3)]
    [("mode",text "divisions of arbitrary size"),("outputNum",outputNum),
     ("outputWidth",row (d.splitterWidths.map Int.ofNat)),("outputBinaryPt",row d.splitterBinaryPoints),
     ("outputArithmeticType",row d.splitterArithmetic),("show_format",text "on"),
     ("outputToWorkspace",text "off"),("variablePrefix",text ""),("outputToModelAsWell",text "on")]

def createKey (d : Drawing) : Args :=
  keyed [("inputNum",num 2)] [("inputNum",num d.joinInputCount)]

structure Child where
  cache : Cache
  net : Net
  /-- Live evaluated mask field on bus_expand, unused on bus_create.
  This field is independent of both the last saved parameters and lane count. -/
  outputNum : Value := num 2

def inheritedOutputNum : Option Child → Value
  | none => num 2
  | some c => c.outputNum

structure Environment where
  path : String
  maskType : String
  library : Bool
  hash : Hash
  /-- True when an evaluated field with nonempty source fails re-evaluation
  or re-evaluates nonempty in same_state. -/
  emptyFault : String → Bool
  existing : List Located
  /-- Normalized ancestor, reference or built-in path selected by StaticLinkStatus. -/
  source : Nat → String
  child : Nat → Child
  forceReuse : Bool
  inheritedWidth : Nat

def selectChild (env : Environment) (name ref : String) : Except String (Option Child) :=
  match handles env.path name env.existing with
  | [] => .ok none
  | [h] => if env.forceReuse || (env.source h).toLower == ref.toLower
    then .ok (some (env.child h)) else .ok none
  | _ => .error name

def childStep (env : Environment) (exactCheck : Bool) (a : Args) (net : Net)
    (old : Option Child) : Child :=
  let hit := if exactCheck then sameStateExact else sameState
  match old with
  | some c => if hit env.hash c.cache a then c else ⟨saveState env.hash env.library a,net,c.outputNum⟩
  | none => ⟨saveState env.hash env.library a,net,num 2⟩

inductive Outcome where
  | refused (reason : ConfigError) (unchanged : Cache)
  | retained (unchanged : Cache)
  | interrupted (reason : ConfigError) (expired : Cache)
  | duplicate (name : String) (expired : Cache)
  | cleared (saved : Cache)
  | drawn (c : Circuit) (root : Net) (debus bussify : Child) (saved : Cache)

def redraw (env : Environment) (old : Cache) (a : Args) (l : Option Layout) : Outcome :=
  let dirty := invalidate (expire old)
  let saved := saveState env.hash env.library a
  match l with
  | none => .cleared saved
  | some layout =>
    match selectChild env "debus" "casper_library_flow_control/bus_expand" with
    | .error n => .duplicate n dirty
    | .ok before =>
      match resolveExpanded layout.config layout.widths layout.points layout.policies with
      | .error e => .interrupted e dirty
      | .ok c =>
        let g := generate env.inheritedWidth c
        let split := childStep env true (expandKey g.drawing (inheritedOutputNum before)) g.debus before
        match selectChild env "bussify" "casper_library_flow_control/bus_create" with
        | .error n => .duplicate n dirty
        | .ok after =>
          .drawn c g.root split (childStep env false (createKey g.drawing) g.bussify after) saved

def initializeBlock (env : Environment) (old : Cache) (args : Args) : Outcome :=
  match validate env.path env.maskType env.library args with
  | .error e => .refused e old
  | .ok l =>
    let a := keyed defaults args
    match a.find? (fun p => isEmpty p.2 && env.emptyFault p.1) with
    | some p => .refused (.maskEvaluation p.1) old
    | none =>
      if sameState env.hash old a then .retained old
      else redraw env old a l

theorem validation_first (env : Environment) (old : Cache) (args : Args) (e : ConfigError)
    (h : validate env.path env.maskType env.library args = .error e) :
    initializeBlock env old args = .refused e old := by rw [initializeBlock,h]

theorem after_validation (env : Environment) (old : Cache) (args : Args) (l : Option Layout)
    (h : validate env.path env.maskType env.library args = .ok l) :
    initializeBlock env old args =
      let a := keyed defaults args
      match a.find? (fun p => isEmpty p.2 && env.emptyFault p.1) with
      | some p => .refused (.maskEvaluation p.1) old
      | none => if sameState env.hash old a then .retained old else redraw env old a l := by
  rw [initializeBlock,h]

theorem select_exact (e : Environment) (n ref : String) :
    selectChild e n ref =
      match handles e.path n e.existing with
      | [] => .ok none
      | [h] => if e.forceReuse || (e.source h).toLower == ref.toLower
        then .ok (some (e.child h)) else .ok none
      | _ => .error n := rfl

theorem child_lifecycle (e : Environment) (a : Args) (net : Net) (c : Child) (b : Bool) :
    childStep e b a net none = ⟨saveState e.hash e.library a,net,num 2⟩ ∧
    childStep e b a net (some c) =
      if (if b then sameStateExact else sameState) e.hash c.cache a then c
      else ⟨saveState e.hash e.library a,net,c.outputNum⟩ := ⟨rfl,rfl⟩

theorem redraw_success (env : Environment) (old : Cache) (a : Args) (l : Layout)
    (p q : Option Child) (c : Circuit)
    (hp : selectChild env "debus" "casper_library_flow_control/bus_expand" = .ok p)
    (hc : resolveExpanded l.config l.widths l.points l.policies = .ok c)
    (hq : selectChild env "bussify" "casper_library_flow_control/bus_create" = .ok q) :
    let g := generate env.inheritedWidth c
    redraw env old a (some l) = .drawn c g.root
      (childStep env true (expandKey g.drawing (inheritedOutputNum p)) g.debus p)
      (childStep env false (createKey g.drawing) g.bussify q)
      (saveState env.hash env.library a) := by
  simp [redraw,hp,hc,hq]

theorem interrupted_redraw (env : Environment) (old : Cache) (a : Args) (l : Layout)
    (p : Option Child) (err : ConfigError)
    (hp : selectChild env "debus" "casper_library_flow_control/bus_expand" = .ok p)
    (hc : resolveExpanded l.config l.widths l.points l.policies = .error err) :
    redraw env old a (some l) = .interrupted err (expire old) ∧
    sameState env.hash (expire old) a = false := by
  simp [redraw,hp,hc,invalidate,expire,sameState]

theorem typed_clock_contract (path : String) (lib : Bool) (args : Args) (c : Circuit)
    (h : resolveArgs path lib args = .ok (some c))
    (w : Nat) (hw : c.width ≤ w) (miscTy : Ty) (input : Nat → Inputs) (t : Nat) :
    c.Valid ∧ runWithWidth w c miscTy input t = specificationWithWidth w c miscTy input t := by
  cases hv : validate path "bus_negate" lib args <;> simp [resolveArgs,hv,Except.bind] at h
  have hc := finish_valid _ _ h
  exact ⟨hc,complete_contract_with_width w c hc hw miscTy input t⟩

/-- MaskCallbackString positions five and six, in set_param_state call order.
These callbacks read raw strings even when the initialization value is evaluated. -/
def uiUpdates (index : Nat) (floating kind : String) : List (String × Bool) :=
  let fp := floating == "on"
  let custom := kind == "custom"
  match index with
  | 5 => [("float_type",fp),("exp_width",fp && custom),("frac_width",fp && custom),
          ("n_bits_in",!fp),("bin_pt_in",!fp)]
  | 6 => [("exp_width",custom),("frac_width",custom)]
  | _ => []

theorem ui_callbacks (f k : String) :
    uiUpdates 5 f k = [("float_type",f == "on"),("exp_width",f == "on" && k == "custom"),
      ("frac_width",f == "on" && k == "custom"),("n_bits_in",!(f == "on")),
      ("bin_pt_in",!(f == "on"))] ∧
    uiUpdates 6 f k = [("exp_width",k == "custom"),("frac_width",k == "custom")] := ⟨rfl,rfl⟩

theorem collision_rebuild (env : Environment) (old : Cache) (args : Args) (l : Option Layout)
    (ok : validate env.path env.maskType env.library args = .ok l)
    (clean : (keyed defaults args).find? (fun p => isEmpty p.2 && env.emptyFault p.1) = none)
    (changed : ∀ v, old.snapshot = some v →
      view true v ≠ view true (serialize (keyed defaults args))) :
    initializeBlock env old args = redraw env old (keyed defaults args) l := by
  rw [after_validation env old args l ok]
  simp [clean,(collision_miss env.hash old _ changed).1]

theorem typed_collision (h : Hash) (k : String) (c d : Class) (u v : List Nat)
    (xs ys : List Number) (diff : c ≠ d ∨ u ≠ v ∨ xs ≠ ys) :
    sameState h (saveState h false (keyed defaults [(k,.array c u xs)]))
      (keyed defaults [(k,.array d v ys)]) = false := by
  rw [← Bool.not_eq_true,saved_hit]
  intro hit
  have he := hit.2
  simp only [keyed,serialize,List.length_cons,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,view,views,List.cons.injEq,List.append_cancel_left_eq,
    Token.leaf.injEq,true_and,and_true] at he
  grind

theorem cleardown (env : Environment) (old : Cache) (a : Args) :
    redraw env old a none = .cleared (saveState env.hash env.library a) := rfl

theorem rebuild_graph (env : Environment) (old : Cache) (args : Args) (l : Layout) (c : Circuit)
    (ok : validate env.path env.maskType env.library args = .ok (some l))
    (clean : (keyed defaults args).find? (fun p => isEmpty p.2 && env.emptyFault p.1) = none)
    (miss : sameState env.hash old (keyed defaults args) = false)
    (hp : selectChild env "debus" "casper_library_flow_control/bus_expand" = .ok none)
    (hc : resolveExpanded l.config l.widths l.points l.policies = .ok c)
    (hq : selectChild env "bussify" "casper_library_flow_control/bus_create" = .ok none) :
    let g := generate env.inheritedWidth c
    initializeBlock env old args = .drawn c g.root
      ⟨saveState env.hash env.library (expandKey g.drawing (num 2)),g.debus,num 2⟩
      ⟨saveState env.hash env.library (createKey g.drawing),g.bussify,num 2⟩
      (saveState env.hash env.library (keyed defaults args)) ∧ c.Valid := by
  refine ⟨?_,resolveExpanded_valid _ _ _ _ _ hc⟩
  rw [after_validation env old args _ ok]
  simp [clean,miss,redraw_success env old _ l none none c hp hc hq,childStep,inheritedOutputNum]


theorem expandKey_exact (d : Drawing) (outputNum : Value) :
    expandKey d outputNum =
      keyed [("mode",text "divisions of equal size"),("outputNum",num 2),("outputWidth",num 8),
        ("outputBinaryPt",num 7),("outputArithmeticType",num 1),("outputToWorkspace",text "off"),
        ("variablePrefix",text "out"),("outputToModelAsWell",text "off"),
        ("block_version",num 1),("draw_version",num 3)]
        [("mode",text "divisions of arbitrary size"),("outputNum",outputNum),
         ("outputWidth",row (d.splitterWidths.map Int.ofNat)),("outputBinaryPt",row d.splitterBinaryPoints),
         ("outputArithmeticType",row d.splitterArithmetic),("show_format",text "on"),
         ("outputToWorkspace",text "off"),("variablePrefix",text ""),("outputToModelAsWell",text "on")] := rfl

theorem createKey_exact (d : Drawing) :
    createKey d =
      keyed [("inputNum",num 2)] [("inputNum",num d.joinInputCount)] := rfl

theorem redraw_exact (env : Environment) (old : Cache) (a : Args) (l : Option Layout) :
    redraw env old a l =
      let dirty := invalidate (expire old)
      let saved := saveState env.hash env.library a
      match l with
      | none => .cleared saved
      | some layout =>
        match selectChild env "debus" "casper_library_flow_control/bus_expand" with
        | .error n => .duplicate n dirty
        | .ok before =>
          match resolveExpanded layout.config layout.widths layout.points layout.policies with
          | .error e => .interrupted e dirty
          | .ok c =>
            let g := generate env.inheritedWidth c
            let split := childStep env true (expandKey g.drawing (inheritedOutputNum before)) g.debus before
            match selectChild env "bussify" "casper_library_flow_control/bus_create" with
            | .error n => .duplicate n dirty
            | .ok after =>
              .drawn c g.root split (childStep env false (createKey g.drawing) g.bussify after) saved := rfl

theorem inherited_outputNum (d : Drawing) (c : Child) :
    (expandKey d (inheritedOutputNum none)).lookup "outputNum" = some (num 2) ∧
    (expandKey d (inheritedOutputNum (some c))).lookup "outputNum" = some c.outputNum :=
  ⟨rfl,rfl⟩

theorem expand_preserves_outputNum (env : Environment) (d : Drawing) (net : Net) (c : Child) :
    (childStep env true (expandKey d (inheritedOutputNum (some c))) net (some c)).outputNum =
      c.outputNum := by
  simp only [childStep, ite_true]
  split <;> rfl

set_option maxHeartbeats 2000000 in
theorem expand_saved_hit (h : Hash) (d : Drawing) (v : Value) :
    let a := expandKey d v
    sameStateExact h (saveState h false a) a = true := by
  intro a
  have hit := (saved_hit h a a).mpr ⟨rfl,rfl⟩
  rw [sameStateExact, hit, Bool.true_and]
  change parameterMatch (expandKey d v) (expandKey d v) = true
  simp [parameterMatch, expandKey, keyed, List.lookup, isequaln]
  decide

theorem inherited_three_hit (env : Environment) (d : Drawing) (oldNet newNet : Net) :
    let old : Child := ⟨saveState env.hash false (expandKey d (num 3)),oldNet,num 3⟩
    childStep env true (expandKey d (inheritedOutputNum (some old))) newNet (some old) = old := by
  simp only [childStep, ite_true, inheritedOutputNum, expand_saved_hit]

end Casper.BusNegateFull

namespace Casper.BusNegateFull
namespace Simulink
open Casper.Simulink Casper.HW

variable (c : Circuit) (miscTy : Ty)

def inputs : Ports := join (single (packed c.width)) (bus (Fin c.misc.toNat) miscTy)
def outputs : Ports := inputs c miscTy

def encode (x : Stream (inputs c miscTy)) (t : Nat) : Inputs :=
  ⟨some ((x t).data (.inl ())).toNat,
    if h : 0 < c.misc.toNat then some ((x t).tv (.inr ⟨0, h⟩)) else none⟩

/-- Absent and failed arithmetic samples read as zero on the data bus. -/
def decode (x : Stream (inputs c miscTy)) (y : Outputs) :
    PortFrame (outputs c miscTy) :=
  let data := (y.data.bind fun e => e.value.toOption).getD 0
  let side := (y.misc.map fun e => e.value.bits).getD 0
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun _ => data) (fun _ => side) i),
    ((y.data.bind Event.origin).map (pulses x)).getD false⟩

def block : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t => decode c miscTy x (run c miscTy (encode c miscTy x) t)⟩

theorem spec (hc : c.Valid) :
    Spec (block c miscTy) (fun x t =>
      decode c miscTy x (specification c miscTy (encode c miscTy x) t)) := by
  intro x
  funext t
  exact congrArg (decode c miscTy x) (complete_contract c hc miscTy _ t)

theorem sync (hc : c.Valid) : SyncContract (block c miscTy) c.latency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c miscTy hc x]
  funext t
  simp only [pulses, PortFrame.sync, outputs, inputs, join, single, bus, Bool.true_and,
    decode, specification, encode, presentGate_some, shift]
  split <;> rfl

end Simulink
end Casper.BusNegateFull
