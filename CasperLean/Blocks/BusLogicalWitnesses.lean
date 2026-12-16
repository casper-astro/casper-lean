import CasperLean.Blocks.BusLogicalCircuit
import CasperLean.Blocks.BusLogicalParamWitnesses

/-!
Closed nonzero executions of the public raw frontend and compiled interpreter.
They supplement the universally quantified contract and parameter witnesses;
the examples exercise the complete expander, Logical, register and pack path.
-/
namespace Casper.BusLogical

open Casper.HW

/-- An empty-mask result has no public output arrays. -/
theorem empty_drawing_execution (p : BusLogicalP)
    (h : busLogicalResolve p = .ok .empty) (inputs : Inputs) (T : Nat) :
    execute p inputs T = .ok #[] := by
  simp [execute, h, bind, pure, Except.bind, Except.pure]

/-- Rejected resolved parameters propagate their diagnostic unchanged. -/
theorem rejected_parameters_execution (p : BusLogicalP) (message : String)
    (h : busLogicalResolve p = .error message) (inputs : Inputs) (T : Nat) :
    execute p inputs T = .error message := by
  simp [execute, h, bind, Except.bind]

theorem productiveParameters_execute (n latency : Nat) (hn : 0 < n)
    (operation : LogicFn) (signedA signedB signedOut complex enabled misc align : Bool)
    (bound : 2 * (complexFactor complex * n) ≤ 9007199254740992)
    (inputs : Inputs) (T : Nat) :
    execute (productiveParameters n latency operation signedA signedB signedOut
      complex enabled misc align) inputs T =
      .ok (run (productiveConfig n latency hn operation signedA signedB signedOut
        complex enabled misc align) inputs T) := by
  simp [execute, productiveParameters_resolve n latency hn operation signedA signedB
    signedOut complex enabled misc align bound, bind, pure, Except.bind, Except.pure]

def witnessWord (width bits : Nat) : TV := ⟨⟨width, .unsigned, 0, false⟩, bits⟩

def nonzeroInputs : Inputs := {
  a := fun _ => some (witnessWord 2 1)
  b := fun _ => some (witnessWord 2 0)
  enable := fun _ => none
  misc := fun _ => none }

/-- A positive-latency raw configuration delivers a nonzero packed word after
its actual register transition.  The complete finite output is stated. -/
theorem raw_nonzero_execution :
    execute (productiveParameters 1 1 .or false false false false false false false)
      nonzeroInputs 1 =
      .ok #[#[some (witnessWord 2 0), some (witnessWord 2 1)]] := by
  rw [productiveParameters_execute 1 1 (by decide) _ _ _ _ _ _ _ _ (by decide)]
  apply congrArg Except.ok
  simp [nonzeroInputs, run, Circuit.run, compile, productiveConfig, LaneProgram.run,
    pipeline, runPipeline, runRegister, finiteStream, compileLane,
    aIndex, bIndex, enableIndex, outputType, BusLogicalChecked.aFormats,
    BusLogicalChecked.bFormats, witnessWord, complexFactor, witnessLane,
    Casper.Blocks.BusExpandMixedLane.ty, serviceEvent, LaneProgram.evaluate,
    unpack, sliceWord, sliceOffset, formatWidths, totalWidth, packOptional,
    packWords, Casper.concat, Casper.sliceMSB, witnessOutput, witnessArith,
    List.ofFn_succ, List.range_succ]
  all_goals decide

def stalledMiscInputs : Inputs := {
  a := fun t => some (witnessWord 2 (t + 1))
  b := fun _ => some (witnessWord 2 0)
  enable := fun t => some (witnessWord 1 (if t = 0 then 1 else 0))
  misc := fun t => some (witnessWord 2 (t + 1)) }

/-- The complete raw execution shows that data holds during a stall while
misc continues its wall-clock delay.  At clock two they carry different words. -/
theorem raw_stalled_misc_execution :
    execute (productiveParameters 1 1 .or false false false false true true false)
      stalledMiscInputs 2 =
      .ok #[#[some (witnessWord 2 0), some (witnessWord 2 1), some (witnessWord 2 1)],
        #[some (witnessWord 2 0), some (witnessWord 2 1), some (witnessWord 2 2)]] := by
  rw [productiveParameters_execute 1 1 (by decide) _ _ _ _ _ _ _ _ (by decide)]
  apply congrArg Except.ok
  simp [stalledMiscInputs, run, Circuit.run, compile, productiveConfig, LaneProgram.run,
    pipeline, runPipeline, runRegister, runMisc, finiteStream, compileLane,
    aIndex, bIndex, enableIndex, outputType, BusLogicalChecked.aFormats,
    BusLogicalChecked.bFormats, witnessWord, complexFactor, witnessLane,
    Casper.Blocks.BusExpandMixedLane.ty, serviceEvent, LaneProgram.evaluate,
    unpack, sliceWord, sliceOffset, formatWidths, totalWidth, packOptional,
    packWords, Casper.concat, Casper.sliceMSB, witnessOutput, witnessArith,
    List.ofFn_succ, List.range_succ]
  all_goals decide

def complexEnableInputs : Inputs := {
  a := fun _ => some (witnessWord 8 255)
  b := fun _ => some (witnessWord 8 0)
  enable := fun _ => some (witnessWord 2 2)
  misc := fun _ => none }

/-- Four physical lanes inherit enable bits in order 0,0,1,1. Only physical
lanes zero and one advance, producing packed 11110000. -/
theorem raw_complex_enable_execution :
    execute (productiveParameters 2 1 .or false false false true true false false)
      complexEnableInputs 1 =
      .ok #[#[some (witnessWord 8 0), some (witnessWord 8 240)]] := by
  rw [productiveParameters_execute 2 1 (by decide) _ _ _ _ _ _ _ _ (by decide)]
  apply congrArg Except.ok
  simp [complexEnableInputs, run, Circuit.run, compile, productiveConfig, LaneProgram.run,
    pipeline, runPipeline, runRegister, finiteStream, compileLane,
    aIndex, bIndex, enableIndex, outputType, BusLogicalChecked.aFormats,
    BusLogicalChecked.bFormats, witnessWord, complexFactor, witnessLane,
    Casper.Blocks.BusExpandMixedLane.ty, serviceEvent, LaneProgram.evaluate,
    unpack, sliceWord, sliceOffset, formatWidths, totalWidth, packOptional,
    packWords, Casper.concat, Casper.sliceMSB, witnessOutput, witnessArith,
    List.ofFn_succ, List.range_succ]
  all_goals decide

/-- Zero latency remains combinational even when the enabled-mode control is
absent and therefore denotes no service event. -/
theorem raw_zero_latency_execution :
    execute (productiveParameters 1 0 .or false false false false true false false)
      nonzeroInputs 0 = .ok #[#[some (witnessWord 2 1)]] := by
  rw [productiveParameters_execute 1 0 (by decide) _ _ _ _ _ _ _ _ (by decide)]
  apply congrArg Except.ok
  simp [nonzeroInputs, run, Circuit.run, compile, productiveConfig, LaneProgram.run,
    pipeline, runPipeline, runRegister, finiteStream, compileLane,
    aIndex, bIndex, enableIndex, outputType, BusLogicalChecked.aFormats,
    BusLogicalChecked.bFormats, witnessWord, complexFactor, witnessLane,
    Casper.Blocks.BusExpandMixedLane.ty, serviceEvent, LaneProgram.evaluate,
    unpack, sliceWord, sliceOffset, formatWidths, totalWidth, packOptional,
    packWords, Casper.concat, Casper.sliceMSB, witnessOutput, witnessArith,
    List.ofFn_succ, List.range_succ]
  all_goals decide

private theorem witness_tv_ext (a b : TV) (hty : a.ty = b.ty) (hbits : a.bits = b.bits) :
    a = b := by
  cases a
  cases b
  simp_all

/-- The actual MSB expander recovers every member of a uniform packed bus. -/
theorem unpack_repeated (n j : Nat) (hj : j < n) (v : TV)
    (hfit : v.bits < 2 ^ v.ty.w) :
    unpack (List.replicate n v.ty) j (some (packWords (List.replicate n v))) = some v := by
  have hwidth : totalWidth (List.replicate n v.ty) =
      (packWords (List.replicate n v)).ty.w := by
    simp [totalWidth, formatWidths, packWords]
  rw [unpack_present _ _ _ (by simpa using hj) (by omega)]
  apply congrArg some
  apply witness_tv_ext
  · exact List.getD_replicate v.ty hj
  · have hf : Casper.Fits (List.replicate n (v.bits, v.ty.w)) := by
      intro pair h
      have he := (List.mem_replicate.mp h).2
      subst pair
      exact hfit
    have hr := Casper.field_concat (List.replicate n (v.bits, v.ty.w)) hf j
      (by simpa using hj)
    simp only [List.map_replicate, List.getElem_replicate] at hr
    have hs := Casper.sliceMSB_eq_field (List.replicate n v.ty.w)
      (Casper.concat (List.replicate n (v.bits, v.ty.w))) j
    simp only [List.getD_replicate v.ty.w hj] at hs
    simpa only [sliceWord, packWords, sliceOffset, formatWidths, List.map_replicate,
      List.getD_replicate v.ty hj] using hs.trans hr

def witnessOperand (signed : Bool) (bits : Nat) : TV :=
  ⟨(witnessLane signed).val.ty, bits⟩

def productiveBitsA : LogicFn → Nat
  | .and | .or | .xor => 3
  | .nand | .nor | .xnor => 0

def productiveBitsB : LogicFn → Nat
  | .and => 3
  | _ => 0

theorem productiveOperand_fits (operation : LogicFn) (signed : Bool) :
    (witnessOperand signed (productiveBitsA operation)).bits <
        2 ^ (witnessOperand signed (productiveBitsA operation)).ty.w ∧
    (witnessOperand signed (productiveBitsB operation)).bits <
        2 ^ (witnessOperand signed (productiveBitsB operation)).ty.w := by
  cases operation <;> cases signed <;> decide

theorem productiveWord (operation : LogicFn) (signedA signedB signedOut : Bool) :
    evalWord operation (witnessOutput signedOut).val
      (witnessOperand signedA (productiveBitsA operation))
      (witnessOperand signedB (productiveBitsB operation)) =
      ⟨(witnessOutput signedOut).val, 3⟩ := by
  cases operation <;> cases signedA <;> cases signedB <;> cases signedOut <;> decide

/-- Legal constant data, all source enables serviced, and present misc. The
operand choice makes every one of the six logical functions return bits 11. -/
def productiveInputs (n : Nat) (operation : LogicFn) (signedA signedB complex : Bool) : Inputs := {
  a := fun _ => some (packWords (List.replicate (complexFactor complex * n)
    (witnessOperand signedA (productiveBitsA operation))))
  b := fun _ => some (packWords (List.replicate (complexFactor complex * n)
    (witnessOperand signedB (productiveBitsB operation))))
  enable := fun _ => some (witnessWord n (2 ^ n - 1))
  misc := fun _ => some (witnessWord 2 1) }

theorem productiveInputs_legal (n latency : Nat) (hn : 0 < n) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool) (t : Nat) :
    LegalData (productiveConfig n latency hn operation signedA signedB signedOut
      complex enabled misc align) (productiveInputs n operation signedA signedB complex) t := by
  intro s hs
  refine ⟨_, _, rfl, rfl, ?_, ?_⟩
  all_goals
    simp [productiveConfig, BusLogicalChecked.aFormats, BusLogicalChecked.bFormats,
      totalWidth, formatWidths, packWords, witnessOperand]

theorem serviceEvent_all_ones (width index : Nat) (hi : index < width) (enabled : Bool) :
    serviceEvent width index enabled (fun _ => some (witnessWord width (2 ^ width - 1))) =
      (fun _ => true) := by
  funext t
  have hbit : width - index - 1 < width := by omega
  cases enabled <;> simp [serviceEvent, witnessWord, hi, hbit]

theorem productiveInputs_service (n latency : Nat) (hn : 0 < n) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool)
    (j : Fin (productiveConfig n latency hn operation signedA signedB signedOut
      complex enabled misc align).output.length) :
    laneService (productiveConfig n latency hn operation signedA signedB signedOut
      complex enabled misc align) (productiveInputs n operation signedA signedB complex) j =
      (fun _ => true) := by
  let c := productiveConfig n latency hn operation signedA signedB signedOut
    complex enabled misc align
  change serviceEvent n (enableIndex c j) enabled
    (fun _ => some (witnessWord n (2 ^ n - 1))) = (fun _ => true)
  exact serviceEvent_all_ones n _ (enableIndex_lt c j) enabled

theorem productiveInputs_evaluate (n latency : Nat) (hn : 0 < n) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool)
    (j : Fin (productiveConfig n latency hn operation signedA signedB signedOut
      complex enabled misc align).output.length) (t : Nat) :
    (compileLane (productiveConfig n latency hn operation signedA signedB signedOut
      complex enabled misc align) j).evaluate
      (compile (productiveConfig n latency hn operation signedA signedB signedOut
        complex enabled misc align))
      (productiveInputs n operation signedA signedB complex) t =
      some ⟨(witnessOutput signedOut).val, 3⟩ := by
  let c := productiveConfig n latency hn operation signedA signedB signedOut
    complex enabled misc align
  have hja : aIndex c j < complexFactor complex * n := by
    simpa [c, productiveConfig, BusLogicalChecked.aFormats] using aIndex_lt c j
  have hjb : bIndex c j < complexFactor complex * n := by
    simpa [c, productiveConfig, BusLogicalChecked.bFormats] using bIndex_lt c j
  have ha := unpack_repeated _ _ hja
    (witnessOperand signedA (productiveBitsA operation))
    (productiveOperand_fits operation signedA).1
  have hb := unpack_repeated _ _ hjb
    (witnessOperand signedB (productiveBitsB operation))
    (productiveOperand_fits operation signedB).2
  have ha' : unpack c.aFormats (aIndex c j)
      ((productiveInputs n operation signedA signedB complex).a t) =
      some (witnessOperand signedA (productiveBitsA operation)) := by
    simpa [c, productiveConfig, BusLogicalChecked.aFormats, productiveInputs, witnessOperand] using ha
  have hb' : unpack c.bFormats (bIndex c j)
      ((productiveInputs n operation signedA signedB complex).b t) =
      some (witnessOperand signedB (productiveBitsB operation)) := by
    simpa [c, productiveConfig, BusLogicalChecked.bFormats, productiveInputs, witnessOperand] using hb
  change (compileLane c j).evaluate (compile c) _ t = _
  simp only [LaneProgram.evaluate, compileLane, compile]
  rw [ha', hb']
  have hout : outputType c j = (witnessOutput signedOut).val := by
    exact List.getElem_replicate j.isLt
  change some (evalWord operation (outputType c j)
    (witnessOperand signedA (productiveBitsA operation))
    (witnessOperand signedB (productiveBitsB operation))) = _
  rw [hout]
  exact congrArg some (productiveWord operation signedA signedB signedOut)

theorem productiveInputs_lane (n latency : Nat) (hn : 0 < n) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool)
    (j : Fin (productiveConfig n latency hn operation signedA signedB signedOut
      complex enabled misc align).output.length) :
    laneAt (productiveConfig n latency hn operation signedA signedB signedOut
      complex enabled misc align) (productiveInputs n operation signedA signedB complex)
      j latency latency = some ⟨(witnessOutput signedOut).val, 3⟩ := by
  let c := productiveConfig n latency hn operation signedA signedB signedOut
    complex enabled misc align
  have heval : (compileLane c j).evaluate (compile c)
      (productiveInputs n operation signedA signedB complex) =
      (fun _ => some ⟨(witnessOutput signedOut).val, 3⟩) := by
    funext t
    exact productiveInputs_evaluate n latency hn operation signedA signedB signedOut
      complex enabled misc align j t
  have hservice := productiveInputs_service n latency hn operation signedA signedB
    signedOut complex enabled misc align j
  change (pipeline latency (some ⟨outputType c j, 0⟩)
    ((compileLane c j).evaluate (compile c) (productiveInputs n operation signedA signedB complex))
    (laneService c (productiveInputs n operation signedA signedB complex) j)
    latency)[latency]?.getD none = _
  rw [heval, hservice]
  exact pipeline_productive latency _ _

theorem packed_repeated_nonzero (n : Nat) (hn : 0 < n) (v : TV)
    (hfit : v.bits < 2 ^ v.ty.w) (hv : v.bits ≠ 0) :
    (packWords (List.replicate n v)).bits ≠ 0 := by
  have hfits : ∀ x ∈ List.replicate n v, x.bits < 2 ^ x.ty.w := by
    intro x hx
    have he := (List.mem_replicate.mp hx).2
    subst x
    exact hfit
  have hfirst := (pack_correct (List.replicate n v) hfits).2.2 0 (by simpa using hn)
  intro hz
  simp only [hz, Nat.zero_div, Nat.zero_mod, List.getElem_replicate] at hfirst
  exact hv hfirst.symm

theorem productiveInputs_packed (n latency : Nat) (hn : 0 < n) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool) :
    ((run (productiveConfig n latency hn operation signedA signedB signedOut
      complex enabled misc align) (productiveInputs n operation signedA signedB complex)
      latency)[0]?.getD #[])[latency]?.getD none =
      some (packWords (List.replicate (complexFactor complex * n)
        (⟨(witnessOutput signedOut).val, 3⟩ : TV))) := by
  let c := productiveConfig n latency hn operation signedA signedB signedOut
    complex enabled misc align
  let inputs := productiveInputs n operation signedA signedB complex
  rw [run_data _ _ latency latency (Nat.le_refl _)]
  have hlanes : laneValues c inputs latency latency =
      List.replicate (complexFactor complex * n) (some (⟨(witnessOutput signedOut).val, 3⟩ : TV)) := by
    unfold laneValues
    have hfn : (fun j : Fin c.output.length => laneAt c inputs j latency latency) =
        (fun _ => some (⟨(witnessOutput signedOut).val, 3⟩ : TV)) := by
      funext j
      exact productiveInputs_lane n latency hn operation signedA signedB signedOut
        complex enabled misc align j
    rw [hfn]
    simp [c, productiveConfig, List.ofFn_const]
  change packOptional (laneValues c inputs latency latency) = _
  rw [hlanes]
  simpa only [List.map_replicate] using
    packOptional_map_some (List.replicate (complexFactor complex * n)
      (⟨(witnessOutput signedOut).val, 3⟩ : TV))

/-- The whole raw frontend and compiled circuit have a legal nonzero execution
for every fitting positive lane count, natural latency, operation, signedness and switch
combination in `productiveParameters`. The input history is explicit and all
enables are serviced; no output or refinement premise is assumed. -/
theorem productiveParameters_nonzero (n latency : Nat) (hn : 0 < n) (operation : LogicFn)
    (signedA signedB signedOut complex enabled misc align : Bool)
    (bound : 2 * (complexFactor complex * n) ≤ 9007199254740992) :
    let c := productiveConfig n latency hn operation signedA signedB signedOut
      complex enabled misc align
    let inputs := productiveInputs n operation signedA signedB complex
    LegalData c inputs latency ∧
    ∃ outputs word,
      execute (productiveParameters n latency operation signedA signedB signedOut
        complex enabled misc align) inputs latency = .ok outputs ∧
      (outputs[0]?.getD #[])[latency]?.getD none = some word ∧ 0 < word.bits := by
  dsimp only
  refine ⟨productiveInputs_legal n latency hn operation signedA signedB signedOut
    complex enabled misc align latency, _, _,
    productiveParameters_execute n latency hn operation signedA signedB signedOut
      complex enabled misc align bound _ latency,
    productiveInputs_packed n latency hn operation signedA signedB signedOut
      complex enabled misc align, ?_⟩
  apply Nat.pos_of_ne_zero
  apply packed_repeated_nonzero _ (Nat.mul_pos (complexFactor_positive complex) hn)
  · change 3 < 2 ^ 2
    decide
  · change (3 : Nat) ≠ 0
    decide


open Drawing Mask

structure DrawingState where
  saved : Saved
  graph : Graph

/-- The partial graph left by a failed external operation is unconstrained.
A cleared success marker prevents even a colliding hash from reusing it. -/
structure Environment where
  hash : Mask.Hash
  classes : Classes
  library : Bool
  partialGraph : Graph
  interrupted : Bool

def redraw (e : Environment) (s : DrawingState) (p : BusLogicalP) :
    Except String Unit × DrawingState :=
  let args := parentArgs e.classes p
  match prepare p with
  | .error msg => (.error msg,s)
  | .ok () =>
    if sameState e.hash s.saved args then (.ok (),s)
    else
      let cleared := DrawingState.mk (expire s.saved) e.partialGraph
      if e.interrupted then (.error "Interrupted redraw",cleared)
      else match busLogicalResolve p with
      | .error msg => (.error msg,cleared)
      | .ok .empty => (.ok (),⟨save e.hash e.library args,⟨⟨[],[]⟩,[]⟩⟩)
      | .ok (.configured c) =>
        (.ok (),⟨save e.hash e.library args,draw e.hash e.library c s.graph⟩)

theorem preflight_failure (e : Environment) (s : DrawingState) (p : BusLogicalP)
    (m : String) (h : prepare p = .error m) :
    redraw e s p = (.error m,s) := by simp [redraw,h]

/-- Neither length error can erase a drawing, even on a stale cache hit. -/
theorem unwired_drawing_execution (p : BusLogicalP) (h : early p = false)
    (v : validDescriptors p) (bad : p.conflictingSizes ∨ p.countOut > p.components)
    (inputs : Inputs) (T : Nat) (e : Environment) (s : DrawingState) :
    let msg := if p.conflictingSizes then "conflicting component sizes"
      else "more output components than inputs"
    busLogicalResolve p = .error msg ∧ execute p inputs T = .error msg ∧
      redraw e s p = (.error msg,s) := by
  intro msg
  have hv : validate p = .error msg := by
    rw [sizes_checked p v]
    unfold msg
    split_ifs <;> first | rfl | tauto
  obtain ⟨hr,hp⟩ := validation_error p msg h hv
  exact ⟨hr,rejected_parameters_execution p msg hr inputs T,preflight_failure e s p msg hp⟩

theorem redraw_hit (e : Environment) (s : DrawingState) (p : BusLogicalP)
    (h : prepare p = .ok ()) (hit : sameState e.hash s.saved (parentArgs e.classes p) = true) :
    redraw e s p = (.ok (),s) := by simp [redraw,h,hit]

theorem redraw_failure (e : Environment) (s : DrawingState) (p : BusLogicalP)
    (h : prepare p = .ok ()) (miss : sameState e.hash s.saved (parentArgs e.classes p) = false)
    (failure : e.interrupted = true ∨ ∃ m, busLogicalResolve p = .error m) :
    (redraw e s p).2 = ⟨⟨s.saved.version,none,s.saved.snapshot,s.saved.parameters⟩,e.partialGraph⟩ ∧
      ∀ args, sameState e.hash (redraw e s p).2.saved args = false := by
  rcases failure with hi | ⟨m,hm⟩
  · simp [redraw,h,miss,hi]; simp [expire,sameState]
  · cases hi : e.interrupted <;> simp [redraw,h,miss,hi,hm] <;> simp [expire,sameState]

theorem redraw_empty (e : Environment) (s : DrawingState) (p : BusLogicalP)
    (empty : p.nBitsA = [] ∨ p.nBitsB = []) (ok : e.interrupted = false) :
    let a := parentArgs e.classes p
    redraw e s p = if sameState e.hash s.saved a then (.ok (),s)
      else (.ok (),⟨save e.hash e.library a,⟨⟨[],[]⟩,[]⟩⟩) := by
  have h : prepare p = .ok () := by
    rcases empty with h | h <;> simp [prepare,early,h,pure,Except.pure]
  simp [redraw,h,ok,empty_precedes_all_checks p empty]

theorem redraw_success (e : Environment) (s : DrawingState) (p : BusLogicalP)
    (c : BusLogicalChecked) (resolved : busLogicalResolve p = .ok (.configured c))
    (ok : e.interrupted = false) (miss : sameState e.hash s.saved (parentArgs e.classes p) = false) :
    redraw e s p = (.ok (),⟨save e.hash e.library (parentArgs e.classes p),
      ⟨top c,(children c s.graph).map (install e.hash e.library s.graph)⟩⟩) := by
  have h : prepare p = .ok () := by
    cases he : early p with
    | true => simp [prepare,he,pure,Except.pure]
    | false =>
      cases hv : validate p with
      | error msg => have := (validation_error p msg he hv).1; rw [resolved] at this; contradiction
      | ok u =>
        cases hn : normalizeSourceFields p with
        | error msg =>
          unfold early at he
          simp [busLogicalResolve,he,hv,hn,bind,Except.bind] at resolved
        | ok f => simp [prepare,he,hv,hn,bind,Except.bind,pure,Except.pure]
  simp [redraw,h,ok,miss,resolved,draw]

theorem descriptor_inventory (p : BusLogicalP) :
    vectors p = (vectorShape p.layouts.nBitsA p.nBitsA && vectorShape p.layouts.binPtA p.binPtA &&
      vectorShape p.layouts.typeA p.typeA && vectorShape p.layouts.nBitsB p.nBitsB &&
      vectorShape p.layouts.binPtB p.binPtB && vectorShape p.layouts.typeB p.typeB &&
      vectorShape p.layouts.nBitsOut p.nBitsOut && vectorShape p.layouts.binPtOut p.binPtOut &&
      vectorShape p.layouts.typeOut p.typeOut) ∧
    p.countA = max p.nBitsA.length (max p.binPtA.length p.typeA.length) ∧
    p.countB = max p.nBitsB.length (max p.binPtB.length p.typeB.length) ∧
    p.countOut = max p.nBitsOut.length (max p.binPtOut.length p.typeOut.length) ∧
    p.components = max p.countA p.countB ∧
    (p.conflictingSizes ↔
      let sizes := [p.nBitsA.length,p.binPtA.length,p.typeA.length,p.nBitsB.length,
        p.binPtB.length,p.typeB.length,p.nBitsOut.length,p.binPtOut.length,
        p.typeOut.length].eraseDups.mergeSort (· ≤ ·)
      sizes.length > 2 ∨ (sizes.length = 2 ∧ sizes.head? ≠ some 1)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩

theorem replication_inventory (p : BusLogicalP) :
    replicateSourceFields p = (do
      let wa ← replicateField p.nBitsA p.countA
      let ba ← replicateField p.binPtA p.countA
      let ta ← replicateField p.typeA p.countA
      let wb ← replicateField p.nBitsB p.countB
      let bb ← replicateField p.binPtB p.countB
      let tb ← replicateField p.typeB p.countB
      let wo ← replicateField p.nBitsOut p.components
      let bo ← replicateField p.binPtOut p.components
      let t ← replicateField p.typeOut p.components
      return ⟨wa,ba,ta,wb,bb,tb,wo,bo,t⟩) := rfl

theorem vector_shapes (xs : List Int) (r c : Nat) (ds : List Nat) :
    vectorShape (.matrix r c) xs = ((r == 1 || c == 1) && xs.length == r*c) ∧
    vectorShape (.tensor (r::c::ds)) xs =
      ((r == 1 || c == 1) && xs.length == r*c && ds.all (· == 1)) ∧
    vectorShape .column xs = true ∧ (vectorShape .row xs = true ↔ xs ≠ []) := by
  cases xs <;> simp [vectorShape,dimensions]

theorem resolved_orientation (p : BusLogicalP) (l : BusLogicalLayouts)
    (v : vectors p = true) (w : vectors {p with layouts := l} = true) :
    busLogicalResolve {p with layouts := l} = busLogicalResolve p := by
  have hv : validate {p with layouts := l} = validate p := by
    unfold validate
    rw [v,w]
    rfl
  unfold busLogicalResolve
  rw [hv]
  rfl

def uneven (cx : Bool) : BusLogicalP :=
  {initializerDefaults with
   nBitsA := [2,5], nBitsB := [1,3], binPtA := [0,1],
   binPtB := [0,1], typeA := [0,1], typeB := [2,0], nBitsOut := [4,6], binPtOut := [-1,2],
   typeOut := [1,0], cmplx := cx, layouts := {
     nBitsA := .column, binPtB := .column,
     typeB := .column, nBitsOut := .column, typeOut := .column}}

def observedFormats (p : BusLogicalP) : Option (List Ty × List Ty × List Ty) :=
  match busLogicalResolve p with
  | .ok (.configured c) => some (c.aFormats,c.bFormats,c.output)
  | _ => none

/-- Both real and complex modes pass heterogeneous column descriptors all
the way through the two expander children and sign selection. -/
theorem heterogeneous_columns :
    let a : Ty := ⟨2,.unsigned,0,false⟩
    let b : Ty := ⟨5,.signed,1,false⟩
    let c : Ty := {w := 1, bool := true}
    let d : Ty := ⟨3,.unsigned,1,false⟩
    let e : Ty := ⟨4,.signed,-1,false⟩
    let f : Ty := ⟨6,.unsigned,2,false⟩
    observedFormats (uneven false) = some ([a,b],[c,d],[e,f]) ∧
    observedFormats (uneven true) = some ([a,a,b,b],[c,c,d,d],[e,e,f,f]) := by
  constructor <;> simp [observedFormats,uneven,initializerDefaults,busLogicalResolve,validate,
    BusLogicalP.conflictingSizes,BusLogicalP.lengths,arrayLength,List.eraseDups_cons,
    BusLogicalP.countA,BusLogicalP.countB,BusLogicalP.components,BusLogicalP.countOut] <;> rfl

theorem early_rejections :
    busLogicalResolve {(uneven true) with typeA := [0,9]} = .error "Invalid type_a at lane 2: 9" ∧
    busLogicalResolve {(uneven false) with typeB := [9,0]} = .error "Invalid type_b at lane 1: 9" ∧
    busLogicalResolve {(uneven true) with typeOut := [1,2]} = .error "Invalid type_out at lane 2: 2" ∧
    busLogicalResolve {(uneven false) with binPtA := [1,1]} =
      .error "Logical child: align_bp off requires equal input binary points" := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp [uneven,initializerDefaults,busLogicalResolve,validate,BusLogicalP.conflictingSizes,
    BusLogicalP.lengths,arrayLength,List.eraseDups_cons,BusLogicalP.countA,
    BusLogicalP.countB,BusLogicalP.components,BusLogicalP.countOut]
  rfl

namespace Mask

theorem version_and_snapshot (h : Mask.Hash) (args : Args) (cls : String)
    (ds : List Nat) (z : List Number) (snap : Value) :
    sameState h ⟨some (.array cls ds z),some (h (pairs args)),some snap,none⟩ args = true ↔
      shape ds = [1,1] ∧ z.map realIfZero = [.finite 3] ∧ canonical true snap = canonical true (pairs args) := by
  simp [hit_iff,canonical,and_assoc]

theorem class_identity (cls : String) (ds : List Nat) (data : List Number) (fields : Value) :
    className (.array cls ds data) = cls ∧ className (.cell ds fields) = "cell" ∧
    canonical true (.array cls ds data) = .array cls (shape ds) (data.map realIfZero) ∧
    canonical false (.array cls ds data) = .array "numeric" (shape ds) (data.map realIfZero) ∧
    canonical true (.cell ds fields) = .cell (shape ds) (canonical true fields) ∧
    canonical false (.cell ds fields) = .cell (shape ds) (canonical false fields) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem defaults_cell_identity (x y : Value) :
    matchesField [("defaults",cellRow [x])] ("defaults",cellRow [y]) = true ↔
      equalN x y = true := by
  simp [parameter_cell,cellRow,spine,canonical,className,equalN]

theorem nested_class_change (h : Mask.Hash) (c d : String) (hne : c ≠ d)
    (ds : List Nat) (data : List Number) :
    let a := fun k => [("defaults",cellRow [cellRow [.array k ds data]])]
    matchesField (a c) ("defaults",cellRow [cellRow [.array d ds data]]) = true ∧
    sameState h (save h false (a c)) (a d) = false := by
  dsimp only
  constructor
  · rw [defaults_cell_identity]
    simp [equalN,cellRow,spine,canonical]
  · apply (collision_miss h _ _ _).1
    simp [save,pairs,cellRow,spine,canonical,hne]

theorem ordered_key (args : Args) (d : Args) :
    withDefaults d args = ("defaults",pairs d)::args ∧
    pairs args = cellRow (args.flatMap (fun kv => [text kv.1,kv.2])) := ⟨rfl,rfl⟩

theorem shape_contract (r c : Nat) (ds : List Nat) :
    shape (r::c::ds) = r::c::(ds.reverse.dropWhile (· == 1)).reverse ∧
    dimensions .row 0 = [0,0] ∧ dimensions (.matrix r c) 0 = [r,c] ∧
    dimensions (.tensor ds) 0 = ds := ⟨rfl,rfl,rfl,rfl⟩

theorem resolved_lookup (k : String) (d a : Args) (hk : k ≠ "defaults") :
    getVar k (withDefaults d a) = (a.lookup k).getD (getVar k d) := by
  simpa [withDefaults,hk] using first_defaults k [] a d rfl

end Mask
end Casper.BusLogical
