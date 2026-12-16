import CasperLean.Blocks.ComplexConjFullDrawing
import CasperLean.Blocks.ComplexConjFullHistory
import CasperLean.Blocks.ComplexConjFullStateComposition
import CasperLean.Core.Ports

/-! Complete public contract for the resolved complex_conj represented circuit.
All register transitions are operational; the public specification selects the
contributing clock and uses the independent mathematical lane specification.
-/
namespace CasperLean.ComplexConjFull

open Casper.BusNegateFull (ArithmeticError Event eventPipe eventMap)

def pathSamples (inputWidth : Nat) (c : Circuit) (bits : Nat) :
    List (Except ArithmeticError ComplexWord) :=
  (compile c).paths.map (fun p => pathExec inputWidth p bits)
def zeroSamples (c : Circuit) : List (Except ArithmeticError ComplexWord) :=
  List.replicate c.count (.ok ⟨0, 0⟩)
def observe (c : Circuit) (samples : List (Except ArithmeticError ComplexWord)) : Except Nat Nat :=
  (collect 0 samples).map (pack c.width)

theorem collect_replicate_ok (i n : Nat) (z : ComplexWord) :
    collect i (List.replicate n (.ok z)) = .ok (List.replicate n z) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, collect, ih]

theorem pack_zero (w n : Nat) : pack w (List.replicate n ⟨0, 0⟩) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pack] at ih ⊢
    simp [List.replicate_succ, fields, Casper.concat, ih]

theorem observe_zero (c : Circuit) : observe c (zeroSamples c) = .ok 0 := by
  simp [observe, zeroSamples, collect_replicate_ok, pack_zero, Except.map]
theorem observe_paths (inputWidth : Nat) (c : Circuit) (bits : Nat) :
    observe c (pathSamples inputWidth c bits) = eval inputWidth c bits := rfl

/-- Every lane's actual primitive result is registered simultaneously. Startup
stores raw output zeros. No imaginary negation is moved across initialization. -/
def parallelDrawing (inputWidth : Nat) (c : Circuit) (input : Nat → Option Nat) (t : Nat) :=
  eventPipe c.latency (zeroSamples c)
    (fun s => (input s).map (pathSamples inputWidth c)) t

/-- Public execution observes the generated lane registers and packs their fields. -/
def run (inputWidth : Nat) (c : Circuit) (input : Nat → Option Nat) (t : Nat) :
    Option (Event (Except Nat Nat)) :=
  (parallelDrawing inputWidth c input t).map (eventMap (observe c))

/-- This is a proved aggregate-register equivalence, not an assumed child contract. -/
theorem run_eq_runClock (inputWidth : Nat) (c : Circuit) (input : Nat → Option Nat) (t : Nat) :
    run inputWidth c input t = runClock c.latency (eval inputWidth c) input t := by
  unfold run parallelDrawing
  rw [Casper.BusNegateFull.eventPipe_map]
  simp [observe_zero, observe_paths, runClock, Option.map_map, Function.comp_def]

theorem run_from_source_branches (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t : Nat) :
    run inputWidth c input t =
      (sourceBranchClock inputWidth c input t).map (eventMap (observePathBranches c.width)) := by
  rw [run_eq_runClock, sourceBranchClock_observed]

def specification (inputWidth : Nat) (c : Circuit) (input : Nat → Option Nat) (t : Nat) :=
  clockSpec c.latency (busSpec inputWidth c) input t

/-- All positive-size valid configurations, all declared input widths at least
the configured bus width, every optional input history and every clock. -/
theorem complete_contract (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (_hwidth : c.totalWidth ≤ inputWidth) (input : Nat → Option Nat) (t : Nat) :
    run inputWidth c input t = specification inputWidth c input t := by
  rw [run_eq_runClock]
  exact runClock_refines c.latency _ _ (drawing_correct inputWidth c hc) input t

theorem register_stage_history (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t stage : Nat) :
    Casper.BusNegateFull.registers (some (zeroSamples c))
      (fun s => (input s).map (pathSamples inputWidth c)) t stage =
      if stage < t then (input (t - (stage + 1))).map (pathSamples inputWidth c)
      else some (zeroSamples c) :=
  Casper.BusNegateFull.registers_history _ _ _ _

theorem register_lane_projection (inputWidth : Nat) (c : Circuit)
    (input : Nat → Option Nat) (t stage lane : Nat) :
    Casper.BusNegateFull.registers
      ((some (zeroSamples c)).bind (fun xs => xs[lane]?))
      (fun s => ((input s).map (pathSamples inputWidth c)).bind (fun xs => xs[lane]?))
      t stage =
    (Casper.BusNegateFull.registers (some (zeroSamples c))
      (fun s => (input s).map (pathSamples inputWidth c)) t stage).bind
        (fun xs => xs[lane]?) :=
  Casper.BusNegateFull.registers_map
    (fun r : Option (List (Except ArithmeticError ComplexWord)) => r.bind (fun xs => xs[lane]?))
    _ _ _ _

theorem data_delivery (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (input : Nat → Option Nat) (s bits current : Nat)
    (hs : input s = some bits) (hn : input (s + c.latency) = some current) :
    run inputWidth c input (s + c.latency) = some ⟨some s, busSpec inputWidth c bits⟩ := by
  rw [run_eq_runClock, runClock_delivery _ _ _ _ _ _ hs hn, drawing_correct inputWidth c hc]

theorem startup (inputWidth : Nat) (c : Circuit) (input : Nat → Option Nat)
    (t bits : Nat) (ht : t < c.latency) (hx : input t = some bits) :
    run inputWidth c input t = some ⟨none, .ok 0⟩ := by
  rw [run_eq_runClock]
  exact runClock_startup _ _ _ _ _ ht hx

theorem zero_latency (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (hL : c.latency = 0) (input : Nat → Option Nat) (t bits : Nat)
    (hx : input t = some bits) :
    run inputWidth c input t = some ⟨some t, busSpec inputWidth c bits⟩ := by
  simpa [hL] using data_delivery inputWidth c hc input t bits bits hx (by simpa [hL] using hx)

theorem event_origin (inputWidth : Nat) (c : Circuit) (input : Nat → Option Nat)
    (t s : Nat) (value : Except Nat Nat)
    (h : run inputWidth c input t = some ⟨some s, value⟩) :
    t = s + c.latency ∧ ∃ bits, input s = some bits ∧ eval inputWidth c bits = value := by
  rw [run_eq_runClock] at h
  exact runClock_origin _ _ _ _ _ _ h

theorem no_duplication (inputWidth : Nat) (c : Circuit) (input : Nat → Option Nat)
    (t u s : Nat) (a b : Except Nat Nat)
    (ht : run inputWidth c input t = some ⟨some s, a⟩)
    (hu : run inputWidth c input u = some ⟨some s, b⟩) : t = u := by
  have h1 := (event_origin inputWidth c input t s a ht).1
  have h2 := (event_origin inputWidth c input u s b hu).1
  omega

theorem event_order (inputWidth : Nat) (c : Circuit) (input : Nat → Option Nat)
    (t u s r : Nat) (a b : Except Nat Nat)
    (ht : run inputWidth c input t = some ⟨some s, a⟩)
    (hu : run inputWidth c input u = some ⟨some r, b⟩) : t < u ↔ s < r := by
  have h1 := (event_origin inputWidth c input t s a ht).1
  have h2 := (event_origin inputWidth c input u r b hu).1
  omega

theorem all_events_delivered (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (input : Nat → Option Nat) (service : ∀ t, ∃ bits, input t = some bits) (s : Nat) :
    ∃ bits, input s = some bits ∧
      run inputWidth c input (s + c.latency) = some ⟨some s, busSpec inputWidth c bits⟩ := by
  obtain ⟨bits, hb⟩ := service s
  obtain ⟨current, hn⟩ := service (s + c.latency)
  exact ⟨bits, hb, data_delivery inputWidth c hc input s bits current hb hn⟩

theorem prefix_consistency (inputWidth : Nat) (c : Circuit) (x y : Nat → Option Nat)
    (T t : Nat) (ht : t ≤ T) (h : ∀ s ≤ T, x s = y s) :
    run inputWidth c x t = run inputWidth c y t := by
  simp only [run_eq_runClock]
  exact runClock_prefix _ _ _ _ _ _ ht h

theorem missing_does_not_stall (inputWidth : Nat) (c : Circuit) (hL : c.latency = 1) :
    run inputWidth c (fun t => if t = 1 then none else some t) 3 =
      some ⟨some 2, eval inputWidth c 2⟩ := by
  rw [run_eq_runClock, hL]
  exact runClock_missing_does_not_stall _

structure PublicWord where
  bits : Nat
  width : Nat
  binaryPoint : Int := 0
  signed : Bool := false
  deriving DecidableEq, Repr

/-- Erase ghost provenance and retain the sole physical z* word's metadata. -/
def publicOutput (c : Circuit) (out : Option (Event (Except Nat Nat))) :
    Option (Except Nat PublicWord) :=
  out.map (fun e => e.value.map (fun bits => ⟨bits, c.totalWidth, 0, false⟩))

theorem public_metadata (c : Circuit) (origin : Option Nat) (bits : Nat) :
    publicOutput c (some ⟨origin, .ok bits⟩) =
      some (.ok ⟨bits, c.totalWidth, 0, false⟩) := rfl

inductive RunError where
  | configuration (error : ConfigError)
  | inheritedWidth (actual required : Nat)
  deriving DecidableEq, Repr

def executeResolved (r : RawConfig) (inputWidth : Nat) (input : Nat → Option Nat) (t : Nat) :
    Except RunError (List (Option (Event (Except Nat Nat)))) :=
  match resolve r with
  | .error e => .error (.configuration e)
  | .ok none => .ok []
  | .ok (some c) => if c.totalWidth ≤ inputWidth then .ok [run inputWidth c input t]
      else .error (.inheritedWidth inputWidth c.totalWidth)

def resolvedSpecification (r : RawConfig) (inputWidth : Nat) (input : Nat → Option Nat) (t : Nat) :
    Except RunError (List (Option (Event (Except Nat Nat)))) :=
  match resolve r with
  | .error e => .error (.configuration e)
  | .ok none => .ok []
  | .ok (some c) => if c.totalWidth ≤ inputWidth then .ok [specification inputWidth c input t]
      else .error (.inheritedWidth inputWidth c.totalWidth)

/-- Entire resolved frontend: every rejection, empty cleanup and active execution.
No success/configuration or child-output hypothesis is imposed on raw input. -/
theorem resolved_contract (r : RawConfig) (inputWidth : Nat)
    (input : Nat → Option Nat) (t : Nat) :
    executeResolved r inputWidth input t = resolvedSpecification r inputWidth input t := by
  unfold executeResolved resolvedSpecification
  cases hr : resolve r with
  | error e => rfl
  | ok result =>
    cases result with
    | none => rfl
    | some c =>
      simp only
      split
      next hw => rw [complete_contract inputWidth c (resolve_valid r c hr) hw]
      next => rfl

theorem empty_no_ports (r : RawConfig) (h : r.nInputs = 0) (inputWidth : Nat)
    (input : Nat → Option Nat) (t : Nat) : executeResolved r inputWidth input t = .ok [] := by
  simp [executeResolved, zero_priority r h]

theorem narrow_input_rejected (r : RawConfig) (c : Circuit) (hr : resolve r = .ok (some c))
    (inputWidth : Nat) (hw : inputWidth < c.totalWidth) (input : Nat → Option Nat) (t : Nat) :
    executeResolved r inputWidth input t = .error (.inheritedWidth inputWidth c.totalWidth) := by
  simp [executeResolved, hr, Nat.not_le.mpr hw]

theorem distinguish_latency (s : Nat) :
    run 16 (witnessCircuit .wrap 1) (fun _ => some 0x1234) (s + 1) =
      some ⟨some s, .ok 0x1e3c⟩ := by
  rw [run_eq_runClock]
  exact runClock_delivery 1 _ _ s 0x1234 0x1234 rfl rfl

/-- Every positive-count configuration has an infinite productive history,
including Flag-as-error, every binary point, and both arithmetic modes. -/
theorem productive_operation (inputWidth : Nat) (c : Circuit) (hc : c.Valid) :
    ∃ out, eval inputWidth c 0 = .ok out ∧ out < 2 ^ c.totalWidth ∧
      ∀ s, run inputWidth c (fun _ => some 0) (s + c.latency) = some ⟨some s, .ok out⟩ := by
  obtain ⟨z, hz, _⟩ := pair_productive c.mode c.lane 0 hc.2.1
  have hp : pairSpec c.mode c.lane ⟨0, 0⟩ = .ok z := by
    rw [← pair_correct c.mode c.lane ⟨0, 0⟩ hc.2.1]
    exact hz
  have he : eval inputWidth c 0 = .ok (pack c.width (List.replicate c.count z)) := by
    rw [drawing_correct inputWidth c hc]
    simp [busSpec, inputPair, hp, collect_replicate_ok, Except.map]
  refine ⟨_, he, output_width inputWidth c hc 0 _ he, ?_⟩
  intro s
  rw [run_eq_runClock,
    runClock_delivery c.latency (eval inputWidth c) (fun _ => some 0) s 0 0 rfl rfl, he]

/-! ## Host initialization, `reuse_block` preserved omitted params, short-circuit child errors, and CASPER-395 -/

open Casper.BusNegateFull (Value text num row Located handles overflowCode)

/-- Omitted mask parameters on `munge_in` / `munge_out` preserved by `reuse_block`
(`complex_conj_init.m` lines 108–112, 144–148) and initialized from `munge` mask
defaults (`Unsigned`, `0`) when fresh or replaced. -/
structure MungeOmitted where
  arithTypeOut : String := "Unsigned"
  binPtOut : Int := 0
  deriving DecidableEq, Repr

/-- Omitted mask parameters on `bus_expand` preserved by `reuse_block`
(`complex_conj_init.m` lines 115–118) and initialized from `bus_expand` mask
defaults (`off`, `out`, `off`) when fresh or replaced. -/
structure ExpandOmitted where
  outputToWorkspace : String := "off"
  variablePrefix : String := "out"
  outputToModelAsWell : String := "off"
  deriving DecidableEq, Repr

/-- Omitted mask parameters on `real_delay` (`xbsIndex_r4/Delay`) preserved by `reuse_block`. -/
structure DelayOmitted where
  rst : String := "off"
  en : String := "off"
  deriving DecidableEq, Repr

structure ChildState where
  cache : CacheState := {}
  mungeOmitted : MungeOmitted := {}
  expandOmitted : ExpandOmitted := {}
  delayOmitted : DelayOmitted := {}
  expandVarNameValid : Bool := true

structure HostEnv where
  path : String
  maskType : String
  library : Bool
  hash : HashFn
  /-- True when an evaluated mask parameter has an empty value whose source string is
  non-empty and either fails re-evaluation or re-evaluates non-empty (`same_state.m`). -/
  emptyFault : String → Bool
  existing : List Located
  source : Nat → String
  child : Nat → ChildState
  forceReuse : Bool

inductive RedrawError where
  | config (error : ConfigError)
  | duplicateBlock (name : String)
  | mungeBinPtOut (childName : String) (binPtOut : Int) (totalWidth : Nat)
  | expandInvalidVarName (prefixText : String)
  deriving DecidableEq, Repr

/-- Direct-child selection from `reuse_block.m` lines 45–68 and 130–148:
unique direct child matching `ref` (case-insensitively) or under `forceReuse` is reused
with its omitted parameters and cache intact; non-matching child is replaced (`none`);
more than one direct child with the same name errors with `casper:MultipleBlocksForName`. -/
def selectChild (env : HostEnv) (name ref : String) : Except RedrawError (Option ChildState) :=
  match handles env.path name env.existing with
  | [] => .ok none
  | [h] =>
      if env.forceReuse || (env.source h).toLower == ref.toLower then
        .ok (some (env.child h))
      else .ok none
  | _ => .error (.duplicateBlock name)

def mungeDefaultsArgs : Args :=
  [("divisions", num 1), ("div_size", num 1), ("order", num 0),
   ("arith_type_out", text "Unsigned"), ("bin_pt_out", num 0)]

def mungeChildKey (c : Circuit) (orderList : List Int) (om : MungeOmitted) : Args :=
  keyedArgs mungeDefaultsArgs
    [("divisions", num (2 * c.count)),
     ("div_size", row (List.replicate (2 * c.count) (c.width : Int))),
     ("order", row orderList),
     ("arith_type_out", text om.arithTypeOut),
     ("bin_pt_out", num om.binPtOut)]

def expandDefaultsArgs : Args :=
  [("mode", text "divisions of equal size"), ("outputNum", num 2), ("outputWidth", num 8),
   ("outputBinaryPt", num 7), ("outputArithmeticType", num 1), ("outputToWorkspace", text "off"),
   ("variablePrefix", text "out"), ("outputToModelAsWell", text "off"),
   ("block_version", num 1), ("draw_version", num 3)]

def expandChildKey (c : Circuit) (om : ExpandOmitted) : Args :=
  keyedArgs expandDefaultsArgs
    [("mode", text "divisions of equal size"), ("outputNum", num 2),
     ("outputWidth", num (c.width * c.count)), ("outputBinaryPt", num 0),
     ("outputArithmeticType", num 0), ("outputToWorkspace", text om.outputToWorkspace),
     ("variablePrefix", text om.variablePrefix),
     ("outputToModelAsWell", text om.outputToModelAsWell)]

def negateDefaultsArgs : Args :=
  [("drawing_revision", num 4), ("n_bits_in", row [8, 8, 8]), ("bin_pt_in", num 8),
   ("cmplx", text "off"), ("floating_point", text "off"), ("float_type", text "single"),
   ("exp_width", num 8), ("frac_width", num 24), ("n_vectors", num 1),
   ("overflow", num 1), ("misc", text "off"), ("csp_latency", num 2)]

def negateChildKey (c : Circuit) : Args :=
  keyedArgs negateDefaultsArgs
    [("n_bits_in", row (List.replicate c.count (c.width : Int))),
     ("bin_pt_in", num c.point),
     ("n_vectors", num c.count),
     ("floating_point", text (if c.mode == .floating then "on" else "off")),
     ("float_type", text (if c.mode == .floating && (c.expWidth != 8 || c.fracWidth != 24) then "custom" else "single")),
     ("exp_width", num c.expWidth),
     ("frac_width", num c.fracWidth),
     ("cmplx", text "off"),
     ("overflow", num (overflowCode c.overflow)),
     ("misc", text "off"),
     ("csp_latency", num c.latency)]

def createChildKey : Args :=
  keyedArgs [("inputNum", num 2)] [("inputNum", num 2)]

def reuseChildCache (env : HostEnv) (exactCheck : Bool) (key : Args)
    (old : Option ChildState) : ChildState :=
  let base : ChildState := old.getD {}
  let hit := if exactCheck then sameStateExact env.hash base.cache key
             else sameState env.hash base.cache (encodeArgs key)
  if old.isSome && hit then base
  else { base with cache := saveState env.hash env.library key }

inductive InitOutcome where
  | refused (reason : ConfigError) (unchanged : CacheState)
  | retained (unchanged : CacheState)
  | cleared (saved : CacheState)
  | interrupted (reason : RedrawError) (expired : CacheState)
  | drawn (c : Circuit) (d : Drawing)
      (mungeIn busExpand realDelay imagNegate busCreate mungeOut : ChildState)
      (saved : CacheState)

/-- Step-by-step redraw execution from `complex_conj_init.m` lines 94–158.
`begin_bus_redraw` (`beginBusRedrawCache`) plus `delete_lines` (`invalidateState`)
immediately clear `old.stateHash := none` while keeping `snapshot`/`parameters` intact.
Any child failure (munge slice/width limit, preserved stale `bin_pt_out`, preserved
`bus_expand` workspace variable name error, or `reuse_block` duplicate name) short-circuits
all remaining children and `save_state`, leaving the parent cache invalidated. -/
def redraw (env : HostEnv) (old : CacheState) (keyArgs : Args) (opt : Option Circuit) :
    InitOutcome :=
  let dirty := invalidateState (beginBusRedrawCache old)
  let saved := saveState env.hash env.library keyArgs
  match opt with
  | none => .cleared saved
  | some c =>
    match selectChild env "z" "built-in/Inport" with
    | .error e => .interrupted e dirty
    | .ok _ =>
      match selectChild env "munge_in" "casper_library_flow_control/munge" with
      | .error e => .interrupted e dirty
      | .ok oldMIn =>
        match finish (some c) with
        | .error e => .interrupted (.config e) dirty
        | .ok none => .interrupted (.config .invalidResolvedShape) dirty
        | .ok (some cValid) =>
          let omIn := (oldMIn.getD {}).mungeOmitted
          if (cValid.totalWidth : Int) < omIn.binPtOut then
            .interrupted (.mungeBinPtOut "munge_in" omIn.binPtOut cValid.totalWidth) dirty
          else
            let inOrder := ((List.range (2 * cValid.count)).map (inputOrder cValid.count)).map Int.ofNat
            let mIn := reuseChildCache env false (mungeChildKey cValid inOrder omIn) oldMIn
            match selectChild env "bus_expand" "casper_library_flow_control/bus_expand" with
            | .error e => .interrupted e dirty
            | .ok oldExp =>
              let expBase := oldExp.getD {}
              let omExp := expBase.expandOmitted
              if omExp.outputToWorkspace == "on" && !expBase.expandVarNameValid then
                .interrupted (.expandInvalidVarName omExp.variablePrefix) dirty
              else
                let bExp := reuseChildCache env true (expandChildKey cValid omExp) oldExp
                match selectChild env "real_delay" "xbsIndex_r4/Delay" with
                | .error e => .interrupted e dirty
                | .ok oldDel =>
                  let rDel := oldDel.getD {}
                  match selectChild env "imag_negate" "casper_library_bus/bus_negate" with
                  | .error e => .interrupted e dirty
                  | .ok oldNeg =>
                    let iNeg := reuseChildCache env false (negateChildKey cValid) oldNeg
                    match selectChild env "bus_create" "casper_library_flow_control/bus_create" with
                    | .error e => .interrupted e dirty
                    | .ok oldCre =>
                      let bCre := reuseChildCache env false createChildKey oldCre
                      match selectChild env "munge_out" "casper_library_flow_control/munge" with
                      | .error e => .interrupted e dirty
                      | .ok oldMOut =>
                        let omOut := (oldMOut.getD {}).mungeOmitted
                        if (cValid.totalWidth : Int) < omOut.binPtOut then
                          .interrupted (.mungeBinPtOut "munge_out" omOut.binPtOut cValid.totalWidth) dirty
                        else
                          let outOrder := ((List.range (2 * cValid.count)).map (outputOrder cValid.count)).map Int.ofNat
                          let mOut := reuseChildCache env false (mungeChildKey cValid outOrder omOut) oldMOut
                          match selectChild env "z*" "built-in/Outport" with
                          | .error e => .interrupted e dirty
                          | .ok _ => .drawn cValid (compile cValid) mIn bExp rDel iNeg bCre mOut saved

/-- **Universal interrupted-redraw cache contract**: EVERY `.interrupted r s` outcome of `redraw`
(duplicate `z`/`munge_in`/`bus_expand`/`real_delay`/`imag_negate`/`bus_create`/`munge_out`/`z*`,
`finish` failure, preserved `munge_in`/`munge_out` `bin_pt_out` error, and preserved
`bus_expand` invalid workspace-variable-name error) returns exactly the invalidated cache
`invalidateState (beginBusRedrawCache old)`, never stale `old` and never the saved cache. Mutating
ANY post-`begin_bus_redraw` error branch of `redraw` to return `old` makes this proof fail. -/
theorem redraw_interrupted_cache (env : HostEnv) (old : CacheState) (keyArgs : Args)
    (opt : Option Circuit) (r : RedrawError) (s : CacheState)
    (h : redraw env old keyArgs opt = .interrupted r s) :
    s = invalidateState (beginBusRedrawCache old) := by
  unfold redraw at h
  dsimp only at h
  repeat' first
    | (injection h; done)
    | (injection h with _ h2; exact h2.symm)
    | split at h

/-- Every interrupted redraw leaves `stateHash = none`, preserves `snapshot`/`parameters`, and
misses `sameState`/`sameStateExact` for EVERY hash function and key. -/
theorem redraw_interrupted_invalidates_cache (env : HostEnv) (old : CacheState)
    (keyArgs : Args) (opt : Option Circuit) (r : RedrawError) (s : CacheState)
    (h : redraw env old keyArgs opt = .interrupted r s) :
    s.stateHash = none ∧ s.snapshot = old.snapshot ∧ s.parameters = old.parameters ∧
    (∀ hf k, sameState hf s k = false) ∧ (∀ hf a, sameStateExact hf s a = false) := by
  have hs := redraw_interrupted_cache env old keyArgs opt r s h
  have hdirty : invalidateState (beginBusRedrawCache old) = beginBusRedrawCache old := by
    simp [invalidateState, beginBusRedrawCache]
  rw [hdirty] at hs
  subst hs
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro hf k; simp [beginBusRedrawCache, sameState]
  · intro hf a; simp [beginBusRedrawCache, sameStateExact, sameState]

/-- Zero-lane (`n_inputs == 0`) redraw returns the `save_state` cache. -/
theorem redraw_cleared_cache (env : HostEnv) (old : CacheState) (keyArgs : Args)
    (s : CacheState) (h : redraw env old keyArgs none = .cleared s) :
    s = saveState env.hash env.library keyArgs := by
  unfold redraw at h
  dsimp only at h
  injection h with h2
  exact h2.symm

/-- **Universal success-path cache contract**: EVERY `.drawn` outcome of `redraw` returns
the `save_state` cache (`saved`), never the invalidated `dirty` cache and never stale `old`. -/
theorem redraw_drawn_cache (env : HostEnv) (old : CacheState) (keyArgs : Args)
    (opt : Option Circuit) (c : Circuit) (d : Drawing)
    (mIn bExp rDel iNeg bCre mOut : ChildState) (s : CacheState)
    (h : redraw env old keyArgs opt = .drawn c d mIn bExp rDel iNeg bCre mOut s) :
    s = saveState env.hash env.library keyArgs := by
  unfold redraw at h
  dsimp only at h
  repeat' first
    | (injection h; done)
    | (injection h with _ _ _ _ _ _ _ _ h2; exact h2.symm)
    | split at h

/-- For a non-library block, the `.drawn` cache is the populated `saveState` (hits `sameState`
for the new key) and is distinct from the invalidated `dirty` cache (which misses). -/
theorem redraw_drawn_saved_not_dirty (env : HostEnv) (old : CacheState) (keyArgs : Args)
    (opt : Option Circuit) (c : Circuit) (d : Drawing)
    (mIn bExp rDel iNeg bCre mOut : ChildState) (s : CacheState)
    (hlib : env.library = false)
    (h : redraw env old keyArgs opt = .drawn c d mIn bExp rDel iNeg bCre mOut s) :
    s = saveState env.hash false keyArgs ∧
    s.parameters = some keyArgs ∧
    s.stateHash = some (env.hash (keyCell (encodeArgs keyArgs))) ∧
    sameState env.hash s (encodeArgs keyArgs) = true ∧
    sameState env.hash (invalidateState (beginBusRedrawCache old)) (encodeArgs keyArgs) = false ∧
    s ≠ invalidateState (beginBusRedrawCache old) := by
  have hs := redraw_drawn_cache env old keyArgs opt c d mIn bExp rDel iNeg bCre mOut s h
  rw [hlib] at hs
  have hdirty : invalidateState (beginBusRedrawCache old) = beginBusRedrawCache old := by
    simp [invalidateState, beginBusRedrawCache]
  have hhit : sameState env.hash (saveState env.hash false keyArgs) (encodeArgs keyArgs) = true :=
    (saved_state_hit env.hash keyArgs keyArgs).2 ⟨rfl, rfl⟩
  have hmiss : sameState env.hash (invalidateState (beginBusRedrawCache old))
      (encodeArgs keyArgs) = false := by
    rw [hdirty]; simp [beginBusRedrawCache, sameState]
  subst hs
  refine ⟨rfl, rfl, rfl, hhit, hmiss, ?_⟩
  intro heq
  rw [heq] at hhit
  rw [hhit] at hmiss
  exact Bool.noConfusion hmiss

/-- Complete `complex_conj_init(blk, varargin{:})` lifecycle at `6989d899`:
1. `get_var` + parent validation (`validateArgsList`) BEFORE `same_state` (fixes CASPER-395).
2. `same_state` v3 empty-evaluated-param check and cache hit check.
3. `check_mask_type(blk, 'complex_conj')`.
4. `redraw` (`begin_bus_redraw` + 8 children + `clean_blocks` + `save_state`). -/
def initializeBlock (env : HostEnv) (old : CacheState) (args : Args) : InitOutcome :=
  match validateArgsList (encodeArgs args) with
  | .error e => .refused e old
  | .ok opt =>
    let keyArgs := keyedArgs initializerDefaultsArgs args
    match keyArgs.find? (fun p => isEmptyValue p.2 && env.emptyFault p.1) with
    | some p => .refused (.maskEvaluation p.1) old
    | none =>
      if sameState env.hash old (encodeArgs keyArgs) then .retained old
      else if env.maskType != "complex_conj" then .refused .maskMismatch old
      else redraw env old keyArgs opt

/-- **CASPER-395 positive contract**: ANY validation failure (including negative `n_inputs`
or non-finite/non-integer/char/cell edits) is rejected BEFORE `same_state`, BEFORE
`check_mask_type`, and BEFORE `begin_bus_redraw`/`delete_lines`, preserving any general
`old : CacheState` (including a populated saved cache) and existing wiring untouched. -/
theorem validation_before_cache_hit (env : HostEnv) (old : CacheState) (args : Args)
    (e : ConfigError) (h : validateArgsList (encodeArgs args) = .error e) :
    initializeBlock env old args = .refused e old := by
  simp [initializeBlock, h]

theorem casper_395_negative_lanes_preserve_wiring (env : HostEnv) (old : CacheState)
    (n : Int) (hn : n < 0) (rest : Args) :
    initializeBlock env old (("n_inputs", num n) :: rest) =
      .refused (.negativeLaneCount n) old := by
  have h1 : matlabCharEq "n_inputs" (text "defaults") = false := by decide
  have h2 : matlabCharEq "n_inputs" (text "n_inputs") = true := by decide
  have hget : getVarList "n_inputs" (stateKeyList initializerDefaultsArgs
      (encodeArgs (("n_inputs", num n) :: rest))) = num n := by
    simp [getVarList, stateKeyList, encodeArgs, getVarFuel, lookupOddKey, h1, h2]
  have hni : asScalarRealFiniteInt (num n) = some n := by
    simp [num, row, Casper.BusNegateFull.vector, asScalarRealFiniteInt,
      Casper.BusNegateFull.asInteger, Casper.BusNegateFull.realNumber]
  have hval : validateArgsList (encodeArgs (("n_inputs", num n) :: rest)) =
      .error (.negativeLaneCount n) := by
    simp only [validateArgsList, validateMask, readMaskList, hget, hni, hn, ↓reduceIte]
    rfl
  exact validation_before_cache_hit env old _ _ hval

theorem casper_395_populated_cache_still_rejects (env : HostEnv) (h0 : HashFn)
    (prevArgs rest : Args) (n : Int) (hn : n < 0) :
    let populated := saveState h0 false prevArgs
    initializeBlock env populated (("n_inputs", num n) :: rest) =
      .refused (.negativeLaneCount n) populated :=
  casper_395_negative_lanes_preserve_wiring env (saveState h0 false prevArgs) n hn rest

theorem mask_mismatch_preserves_cache (env : HostEnv) (old : CacheState) (args : Args)
    (opt : Option Circuit) (hval : validateArgsList (encodeArgs args) = .ok opt)
    (hclean : (keyedArgs initializerDefaultsArgs args).find?
      (fun p => isEmptyValue p.2 && env.emptyFault p.1) = none)
    (hmiss : sameState env.hash old (encodeArgs (keyedArgs initializerDefaultsArgs args)) = false)
    (hbad : env.maskType ≠ "complex_conj") :
    initializeBlock env old args = .refused .maskMismatch old := by
  simp [initializeBlock, hval, hclean, hmiss, hbad]

/-- Non-vacuous cache invalidation on `munge_in` slice-limit or width-limit child error
for ANY general `(old : CacheState)`: short-circuits redraw, preserves `old.snapshot`
and `old.parameters`, and guarantees `sameState` and `sameStateExact` return `false` for
EVERY hash function and EVERY key. -/
theorem munge_limit_error_invalidates_cache (env : HostEnv) (old : CacheState)
    (keyArgs : Args) (c : Circuit) (err : ConfigError)
    (hz : selectChild env "z" "built-in/Inport" = .ok none)
    (hm : selectChild env "munge_in" "casper_library_flow_control/munge" = .ok none)
    (hfin : finish (some c) = .error err) :
    let dirty := invalidateState (beginBusRedrawCache old)
    redraw env old keyArgs (some c) = .interrupted (.config err) dirty ∧
    dirty.stateHash = none ∧
    dirty.snapshot = old.snapshot ∧
    dirty.parameters = old.parameters ∧
    (∀ h k, sameState h dirty k = false) ∧
    (∀ h a, sameStateExact h dirty a = false) := by
  have hdirty : invalidateState (beginBusRedrawCache old) = beginBusRedrawCache old := by
    simp [invalidateState, beginBusRedrawCache]
  dsimp only
  refine ⟨by simp [redraw, hz, hm, hfin], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdirty]; rfl
  · rw [hdirty]; rfl
  · rw [hdirty]; rfl
  · intro h k; rw [hdirty]; simp [beginBusRedrawCache, sameState]
  · intro h a; rw [hdirty]; simp [beginBusRedrawCache, sameStateExact, sameState]

/-- Non-vacuous cache invalidation on `reuse_block` duplicate-child error for ANY
general `(old : CacheState)` (and populated `saveState`): short-circuits before
creating/updating subsequent children or calling `save_state`. -/
theorem duplicate_child_invalidates_cache (env : HostEnv) (old : CacheState)
    (keyArgs : Args) (c : Circuit)
    (hz : selectChild env "z" "built-in/Inport" = .error (.duplicateBlock "z")) :
    let dirty := invalidateState (beginBusRedrawCache old)
    redraw env old keyArgs (some c) = .interrupted (.duplicateBlock "z") dirty ∧
    dirty.stateHash = none ∧
    dirty.snapshot = old.snapshot ∧
    (∀ h k, sameState h dirty k = false) ∧
    (∀ h a, sameStateExact h dirty a = false) := by
  have hdirty : invalidateState (beginBusRedrawCache old) = beginBusRedrawCache old := by
    simp [invalidateState, beginBusRedrawCache]
  dsimp only
  refine ⟨by simp [redraw, hz], ?_, ?_, ?_, ?_⟩
  · rw [hdirty]; rfl
  · rw [hdirty]; rfl
  · intro h k; rw [hdirty]; simp [beginBusRedrawCache, sameState]
  · intro h a; rw [hdirty]; simp [beginBusRedrawCache, sameStateExact, sameState]

/-- Non-vacuous cache invalidation when a reused `munge_in` preserves an omitted
`bin_pt_out > c.totalWidth` (short-circuiting before `bus_expand`, `real_delay`,
`imag_negate`, `bus_create`, `munge_out`, `z*`, and `save_state`), for ANY populated
`saveState` cache `old`. -/
theorem preserved_munge_bin_pt_error_invalidates_saved_cache (env : HostEnv) (h0 : HashFn)
    (prevArgs keyArgs : Args) (c : Circuit) (hc : c.Valid) (oldMIn : ChildState)
    (hz : selectChild env "z" "built-in/Inport" = .ok none)
    (hm : selectChild env "munge_in" "casper_library_flow_control/munge" = .ok (some oldMIn))
    (hbp : (c.totalWidth : Int) < oldMIn.mungeOmitted.binPtOut) :
    let old := saveState h0 false prevArgs
    let dirty := invalidateState (beginBusRedrawCache old)
    redraw env old keyArgs (some c) =
      .interrupted (.mungeBinPtOut "munge_in" oldMIn.mungeOmitted.binPtOut c.totalWidth) dirty ∧
    dirty.stateHash = none ∧
    dirty.snapshot = some (keyCell (encodeArgs prevArgs)) ∧
    dirty.parameters = some prevArgs ∧
    (∀ h k, sameState h dirty k = false) := by
  have hfin : finish (some c) = .ok (some c) := by
    simp [finish, not_lt_of_ge hc.2.2.2.1, not_lt_of_ge hc.2.2.2.2.1, hc]
  have hdirty : invalidateState (beginBusRedrawCache (saveState h0 false prevArgs)) =
      beginBusRedrawCache (saveState h0 false prevArgs) := by
    simp [invalidateState, beginBusRedrawCache]
  dsimp only
  refine ⟨by simp [redraw, hz, hm, hfin, hbp], ?_, ?_, ?_, ?_⟩
  · rw [hdirty]; rfl
  · rw [hdirty]; rfl
  · rw [hdirty]; rfl
  · intro h k; rw [hdirty]; simp [beginBusRedrawCache, sameState]

/-- `reuse_block` preserves omitted parameters (`arith_type_out`, `bin_pt_out`,
`outputToWorkspace`, `variablePrefix`, `outputToModelAsWell`, `rst`, `en`) on reused
children, while installing library mask defaults on fresh/replaced children. -/
theorem reuse_preserves_omitted_params (env : HostEnv) (exactCheck : Bool)
    (key : Args) (c : ChildState) :
    (reuseChildCache env exactCheck key (some c)).mungeOmitted = c.mungeOmitted ∧
    (reuseChildCache env exactCheck key (some c)).expandOmitted = c.expandOmitted ∧
    (reuseChildCache env exactCheck key (some c)).delayOmitted = c.delayOmitted ∧
    (reuseChildCache env exactCheck key none).mungeOmitted = {} ∧
    (reuseChildCache env exactCheck key none).expandOmitted = {} ∧
    (reuseChildCache env exactCheck key none).delayOmitted = {} := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · unfold reuseChildCache; dsimp only; split <;> split <;> rfl
  · unfold reuseChildCache; dsimp only; split <;> split <;> rfl
  · unfold reuseChildCache; dsimp only; split <;> split <;> rfl

/-- Hash-collision resistance: when the stored v3 snapshot differs from the new
`('defaults', defaults, varargin{:})` key (even under a colliding hash function),
`initializeBlock` misses `same_state` and runs `redraw`. -/
theorem collision_rebuilds_drawing (env : HostEnv) (old : CacheState) (args : Args)
    (opt : Option Circuit) (hval : validateArgsList (encodeArgs args) = .ok opt)
    (hclean : (keyedArgs initializerDefaultsArgs args).find?
      (fun p => isEmptyValue p.2 && env.emptyFault p.1) = none)
    (hmask : env.maskType = "complex_conj")
    (hchanged : ∀ v, old.snapshot = some v →
      Casper.BusNegateFull.view true v ≠
        Casper.BusNegateFull.view true (keyCell (encodeArgs (keyedArgs initializerDefaultsArgs args)))) :
    initializeBlock env old args = redraw env old (keyedArgs initializerDefaultsArgs args) opt := by
  have hmiss := collision_misses_v3 env.hash old _ hchanged
  simp [initializeBlock, hval, hclean, hmiss, hmask]

/-- `bus_expand` uses `sameStateExact`: even when `sameState` v3 hits, a class-only
mismatch on a saved parameter field misses `sameStateExact`. -/
theorem expand_sameStateExact_class_sensitivity (hash : HashFn) (c : Circuit)
    (om : ExpandOmitted) :
    let key := expandChildKey c om
    let badParams : Args :=
      [("mode", text "divisions of equal size"), ("outputNum", .array .int32 [1, 1] [Casper.BusNegateFull.realNumber 2]),
       ("outputWidth", num (c.width * c.count)), ("outputBinaryPt", num 0),
       ("outputArithmeticType", num 0), ("outputToWorkspace", text om.outputToWorkspace),
       ("variablePrefix", text om.variablePrefix),
       ("outputToModelAsWell", text om.outputToModelAsWell)]
    let cache : CacheState :=
      ⟨some (num 3), some (hash (keyCell (encodeArgs key))),
       some (keyCell (encodeArgs key)), some (keyedArgs expandDefaultsArgs badParams), true⟩
    sameState hash cache (encodeArgs key) = true ∧
    sameStateExact hash cache key = false := by
  have hv : Casper.BusNegateFull.isequal (num 3) (num 3) = true := by decide
  have hs : ∀ x, Casper.BusNegateFull.sameValues x x = true := by
    intro x; simp [Casper.BusNegateFull.sameValues]
  refine ⟨by simp [sameState, hv, hs], ?_⟩
  simp [sameStateExact, parameterMatch, expandChildKey, keyedArgs, List.lookup,
    Casper.BusNegateFull.outerClass, num, row, Casper.BusNegateFull.vector]

/-- End-to-end typed clock contract: every evaluated MATLAB `Args` accepted by
`resolveArgs` discharges `c.Valid`, Level-0 `BusNegateFull.resolve` on `childRawConfig c`,
bus-level `imag_bus_eq_child_busExec`, and the complete unbounded clock contract. -/
theorem typed_clock_contract (args : Args) (c : Circuit)
    (h : resolveArgs args = .ok (some c))
    (inputWidth : Nat) (hw : c.totalWidth ≤ inputWidth)
    (input : Nat → Option Nat) (t : Nat) :
    c.Valid ∧
    Casper.BusNegateFull.resolve (childRawConfig c) = .ok (some (childCircuit c)) ∧
    (∀ bits, imagOutputBus inputWidth c bits =
      Casper.BusNegateFull.busExec (childCircuit c) (imagBus inputWidth c bits)) ∧
    run inputWidth c input t = specification inputWidth c input t := by
  cases hv : validateArgsList (encodeArgs args) with
  | error e => simp [resolveArgs, resolveArgsList, hv, Except.bind] at h
  | ok opt =>
    simp only [resolveArgs, resolveArgsList, hv, Except.bind] at h
    have hc := finish_valid opt c h
    exact ⟨hc, child_resolves c hc,
      fun bits => imag_bus_eq_child_busExec inputWidth c hc bits,
      complete_contract inputWidth c hc hw input t⟩

end CasperLean.ComplexConjFull

namespace CasperLean.ComplexConjFull.Simulink
open Casper.Simulink

open Casper.BusNegateFull (Event)

def inputs (w : Nat) : Ports := single (packed w)
def outputs (c : Circuit) : Ports := single (packed c.totalWidth)

def encode (w : Nat) (x : Stream (inputs w)) (t : Nat) : Option Nat :=
  some ((x t).data ()).toNat

/-- An arithmetic error has no payload. Keep the event identity for alignment. -/
def decode (c : Circuit) (marker : Nat → Bool) (y : Option (Event (Except Nat Nat))) :
    PortFrame (outputs c) :=
  let bits := match y with
    | some ⟨_, .ok n⟩ => n
    | _ => 0
  ⟨fun _ => BitVec.ofNat _ bits, ((y.bind Event.origin).map marker).getD false⟩

def block (w : Nat) (c : Circuit) : SimulinkBlock (inputs w) (outputs c) :=
  ⟨fun x t => decode c (pulses x) (run w c (encode w x) t)⟩

theorem spec (w : Nat) (c : Circuit) (hc : c.Valid) (hw : c.totalWidth ≤ w) :
    Spec (block w c) (fun x t =>
      decode c (pulses x) (specification w c (encode w x) t)) := by
  intro x
  funext t
  exact congrArg (decode c (pulses x)) (complete_contract w c hc hw (encode w x) t)

theorem sync (w : Nat) (c : Circuit) (hc : c.Valid) (hw : c.totalWidth ≤ w) :
    SyncContract (block w c) c.latency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec w c hc hw x]
  funext t
  simp only [pulses, shift, specification, clockSpec]
  split <;> rfl

end CasperLean.ComplexConjFull.Simulink
