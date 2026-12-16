import CasperLean.Blocks.ComplexConvertModel
import CasperLean.Core.Ports

/-! Independent, all-history public contract for the represented typed circuit.
`SampleContract` contains no calls to the circuit, its runner, its transition,
the scalar conversion implementation or its output. The shift-register
invariant connects actual state evolution to that public numerical relation. -/

namespace Casper.ComplexConvert

/-- Vary only output width so the other vendor constraints stay satisfied. -/
theorem vendor_output_width_boundary :
    VendorDomain { maskDefault with nOut := 17 } ∧
    VendorDomain { maskDefault with nOut := 4096 } ∧
    ¬ VendorDomain { maskDefault with nOut := 4097 } := by decide

def splitterPort : Channel → Port
  | .real => ⟨.split, 1⟩
  | .imaginary => ⟨.split, 2⟩

def converterPort : Channel → Port
  | .real => ⟨.convertRe, 1⟩
  | .imaginary => ⟨.convertIm, 1⟩

/-- Each selector actually consumed by the interpreter has the unique driver
recorded in the pinned six-edge graph. The external snapshot check separately
compares that graph with SLX XML; this theorem connects the two Lean views. -/
theorem executable_routing_matches_graph :
    incoming ⟨.split, 1⟩ = [⟨.input, 1⟩] ∧
    incoming ⟨.convertRe, 1⟩ = [splitterPort sourceRouting.toRealConverter] ∧
    incoming ⟨.convertIm, 1⟩ = [splitterPort sourceRouting.toImaginaryConverter] ∧
    incoming ⟨.join, 1⟩ = [converterPort sourceRouting.toHighOutput] ∧
    incoming ⟨.join, 2⟩ = [converterPort sourceRouting.toLowOutput] ∧
    incoming ⟨.output, 1⟩ = [⟨.join, 1⟩] := by decide

theorem lane_state_invariant {α : Type} (latency : Nat) (zero : α)
    (input : Nat → α) (time : Nat) : ∀ i : Fin latency,
    laneStateAt latency zero input time i =
      if time + i.val < latency then zero else input (time + i.val - latency) := by
  induction time with
  | zero =>
      intro i
      simp [laneStateAt, laneInitial, i.isLt]
  | succ time ih =>
      intro i
      simp only [laneStateAt, laneNext]
      split
      next h =>
        have heq : time + (i.val + 1) = time + 1 + i.val := by omega
        simpa only [heq] using ih ⟨i.val + 1, h⟩
      next h =>
        have hi := i.isLt
        have hfill : ¬ time + 1 + i.val < latency := by omega
        have hindex : time + 1 + i.val - latency = time := by omega
        simp [hfill, hindex]

theorem lane_output_exact {α : Type} (latency : Nat) (zero : α)
    (input : Nat → α) (time : Nat) :
    laneOutput latency zero input time =
      if latency ≤ time then input (time - latency) else zero := by
  by_cases h : 0 < latency
  · simp only [laneOutput, laneRead, dite_eq_left h, lane_state_invariant, Nat.add_zero]
    by_cases ht : latency ≤ time
    · have hn : ¬ time < latency := by omega
      simp [ht, hn]
    · have hn : time < latency := by omega
      simp [ht, hn]
  · have hz : latency = 0 := by omega
    subst latency
    simp [laneOutput, laneRead]

theorem state_is_child_composition (g : Circuit)
    (input : Nat → Word g.inputType.width) (time : Nat) :
    stateAt g input time =
      (laneStateAt g.configuration.latency (initialToken g.configuration.nOut)
          (fun t => (convertedInputs g t (input t)).1) time,
       laneStateAt g.configuration.latency (initialToken g.configuration.nOut)
          (fun t => (convertedInputs g t (input t)).2) time) := by
  induction time with
  | zero => rfl
  | succ time ih =>
      simp only [stateAt, transition, ih, laneStateAt]

/-- The central execution bridge: the generated source routing applies the
same complete event delay to the real and imaginary child results. -/
theorem output_exact (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (time : Nat) :
    outputAt (sourceCircuit c ty) input time =
      if c.latency ≤ time then
        convertedInputs (sourceCircuit c ty) (time - c.latency) (input (time - c.latency))
      else (initialToken c.nOut, initialToken c.nOut) := by
  unfold outputAt
  rw [state_is_child_composition]
  change
    (laneOutput c.latency (initialToken c.nOut)
        (fun t => (convertedInputs (sourceCircuit c ty) t (input t)).1) time,
     laneOutput c.latency (initialToken c.nOut)
        (fun t => (convertedInputs (sourceCircuit c ty) t (input t)).2) time) = _
  rw [lane_output_exact, lane_output_exact]
  split <;> rfl

/-- Independent source integers, computed from the public input bus format.
Incoming signedness and binary point are not part of this expression because
the child reinterprets both extracted halves as signed at the parent bpIn. -/
def sourceIntegers (nIn width : Nat) (word : Word width) : Int × Int :=
  (signedDecode nIn ((word.val / pow2 (width - nIn)) % pow2 nIn),
   signedDecode nIn (word.val % pow2 nIn))

/-- A one-event public numerical specification. This relation never calls
`convertWord`, `convertBits`, `convertedInputs`, `transition` or a runner. -/
def EventContract (c : Configuration) (width event : Nat) (input : Word width)
    (out : Output c.nOut) : Prop :=
  out.1.origin = some event ∧ out.2.origin = some event ∧
  ScalarContract c.quantization c.overflow c.nOut c.bpIn c.bpOut
    (sourceIntegers c.nIn width input).1 out.1.word.val ∧
  ScalarContract c.quantization c.overflow c.nOut c.bpIn c.bpOut
    (sourceIntegers c.nIn width input).2 out.2.word.val

/-- Independent complete sample contract. Startup physically emits zeros in
this primitive model and carries no input identity. Every later sample has
exactly one source event shared by the two component values. -/
def SampleContract (c : Configuration) (width : Nat)
    (input : Nat → Word width) (time : Nat) (out : Output c.nOut) : Prop :=
  if c.latency ≤ time then
    EventContract c width (time - c.latency) (input (time - c.latency)) out
  else out.1.word.val = 0 ∧ out.2.word.val = 0 ∧
    out.1.origin = none ∧ out.2.origin = none

theorem conversion_child_contract (c : Configuration) (hc : Valid c)
    (ty : InputType) (time : Nat) (input : Word ty.width) :
    EventContract c ty.width time input
      (convertedInputs (sourceCircuit c ty) time input) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact convertBits_contract _ _ _ hc.2 _ _ _
  · exact convertBits_contract _ _ _ hc.2 _ _ _

/-- All three quantizers, all three overflow selections, all positive input/output
widths, all integer binary points, all latencies and arbitrary unbounded
input histories. The slice-fit premise is the supported input interface. -/
theorem complete_contract (c : Configuration) (hc : Valid c) (ty : InputType)
    (_hslice : c.nIn ≤ ty.width) (input : Nat → Word ty.width) (time : Nat) :
    SampleContract c ty.width input time (outputAt (sourceCircuit c ty) input time) := by
  rw [output_exact]
  unfold SampleContract
  split
  next h => exact conversion_child_contract c hc ty (time - c.latency) (input (time - c.latency))
  next h => simp [initialToken, zeroWord]

/-- Generation is total as a validator and does not erase malformed widths. -/
theorem generate_exact (c : Configuration) (ty : InputType) :
    generate c ty = some (sourceCircuit c ty) ↔ Valid c ∧ c.nIn ≤ ty.width := by
  unfold generate sourceCircuit
  split <;> simp_all

theorem generate_rejected (c : Configuration) (ty : InputType) :
    generate c ty = none ↔ ¬ (Valid c ∧ c.nIn ≤ ty.width) := by
  unfold generate
  split <;> simp_all

/-- An accepted generated circuit has the complete independent contract. -/
theorem generated_contract (c : Configuration) (ty : InputType) (g : Circuit)
    (hg : generate c ty = some g) (input : Nat → Word g.inputType.width) (time : Nat) :
    SampleContract g.configuration g.inputType.width input time (outputAt g input time) := by
  unfold generate at hg
  split at hg
  next h =>
    have he : sourceCircuit c ty = g := by simpa [sourceCircuit] using hg
    subst g
    exact complete_contract c h.1 ty h.2 input time
  next h => simp at hg

theorem pack_output_shape (width : Nat) (out : Output width) :
    (packOutput width out).width = width + width ∧
    (packOutput width out).signed = false ∧
    (packOutput width out).binaryPoint = 0 := ⟨rfl, rfl, rfl⟩

theorem pack_output_bound (width : Nat) (out : Output width) :
    (packOutput width out).bits < pow2 (width + width) := by
  have hr := out.1.word.isLt
  have hi := out.2.word.isLt
  have hm := Nat.mul_le_mul_right (pow2 width) (Nat.succ_le_of_lt hr)
  have hp : pow2 (width + width) = pow2 width * pow2 width := by
    exact Nat.pow_add _ _ _
  simp only [Nat.succ_mul] at hm
  simp only [packOutput]
  rw [hp]
  omega

theorem pack_low_half (width : Nat) (out : Output width) :
    (packOutput width out).bits % pow2 width = out.2.word.val := by
  simp [packOutput, Nat.add_mod, Nat.mod_eq_of_lt out.2.word.isLt]

theorem pack_high_half (width : Nat) (out : Output width) :
    (packOutput width out).bits / pow2 width = out.1.word.val := by
  change (out.1.word.val * pow2 width + out.2.word.val) / pow2 width = out.1.word.val
  rw [Nat.mul_comm out.1.word.val (pow2 width), Nat.mul_add_div (pow2_pos width)]
  simp [Nat.div_eq_of_lt out.2.word.isLt]

/-- Ghost identity is proved from the actual pipeline state, not inferred
from the equality of two payloads. It is not an extra hardware output. -/
theorem output_event (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (time : Nat) :
    (outputAt (sourceCircuit c ty) input time).1.origin =
      (if c.latency ≤ time then some (time - c.latency) else none) ∧
    (outputAt (sourceCircuit c ty) input time).2.origin =
      (if c.latency ≤ time then some (time - c.latency) else none) := by
  rw [output_exact]
  split <;> exact ⟨rfl, rfl⟩

theorem delivery (c : Configuration) (hc : Valid c) (ty : InputType)
    (input : Nat → Word ty.width) (event : Nat) :
    EventContract c ty.width event (input event)
      (outputAt (sourceCircuit c ty) input (event + c.latency)) := by
  rw [output_exact]
  have h : c.latency ≤ event + c.latency := by omega
  simpa only [ite_eq_left h, Nat.add_sub_cancel] using
    conversion_child_contract c hc ty event (input event)

theorem startup (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (time : Nat) (h : time < c.latency) :
    outputAt (sourceCircuit c ty) input time = (initialToken c.nOut, initialToken c.nOut) := by
  rw [output_exact]
  exact ite_eq_right (by omega)

theorem zero_latency (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (h : c.latency = 0) (time : Nat) :
    outputAt (sourceCircuit c ty) input time = convertedInputs (sourceCircuit c ty) time (input time) := by
  simp [output_exact, h]

theorem no_loss (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (event : Nat) :
    (outputAt (sourceCircuit c ty) input (event + c.latency)).1.origin = some event ∧
    (outputAt (sourceCircuit c ty) input (event + c.latency)).2.origin = some event := by
  simpa using output_event c ty input (event + c.latency)

theorem no_duplication (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (t u event : Nat)
    (ht : (outputAt (sourceCircuit c ty) input t).1.origin = some event)
    (hu : (outputAt (sourceCircuit c ty) input u).1.origin = some event) : t = u := by
  rw [(output_event c ty input t).1] at ht
  rw [(output_event c ty input u).1] at hu
  split at ht <;> split at hu <;> simp_all <;> omega

theorem strict_event_order (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (a b : Nat) (h : a < b) :
    a + c.latency < b + c.latency ∧
    (outputAt (sourceCircuit c ty) input (a + c.latency)).1.origin = some a ∧
    (outputAt (sourceCircuit c ty) input (b + c.latency)).1.origin = some b := by
  exact ⟨by omega, (no_loss c ty input a).1, (no_loss c ty input b).1⟩

theorem component_alignment (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (time : Nat) :
    (outputAt (sourceCircuit c ty) input time).1.origin =
    (outputAt (sourceCircuit c ty) input time).2.origin := by
  rw [(output_event c ty input time).1, (output_event c ty input time).2]

/-- Exact event/time bijection, including the exclusion of startup samples.
It is stronger than injectivity of payloads, which need not be distinct. -/
theorem event_iff_delivery_time (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (time event : Nat) :
    (outputAt (sourceCircuit c ty) input time).1.origin = some event ↔
      time = event + c.latency := by
  rw [(output_event c ty input time).1]
  by_cases h : c.latency ≤ time
  · simp only [ite_eq_left h, Option.some.injEq]
    omega
  · have hne : time ≠ event + c.latency := by omega
    simp [h, hne]

theorem state_cell_exact (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (time : Nat) (i : Fin c.latency) :
    ((stateAt (sourceCircuit c ty) input time).1 i,
      (stateAt (sourceCircuit c ty) input time).2 i) =
      if time + i.val < c.latency then (initialToken c.nOut, initialToken c.nOut)
      else convertedInputs (sourceCircuit c ty) (time + i.val - c.latency)
        (input (time + i.val - c.latency)) := by
  rw [state_is_child_composition]
  simp only [lane_state_invariant]
  split <;> rfl

/-- Independently specified contents of every actual register cell. -/
def StateCellContract (c : Configuration) (width : Nat)
    (input : Nat → Word width) (time index : Nat) (cell : Output c.nOut) : Prop :=
  if time + index < c.latency then
    cell.1.word.val = 0 ∧ cell.2.word.val = 0 ∧
      cell.1.origin = none ∧ cell.2.origin = none
  else EventContract c width (time + index - c.latency)
    (input (time + index - c.latency)) cell

theorem state_contract (c : Configuration) (hc : Valid c) (ty : InputType)
    (input : Nat → Word ty.width) (time : Nat) (i : Fin c.latency) :
    StateCellContract c ty.width input time i.val
      ((stateAt (sourceCircuit c ty) input time).1 i,
       (stateAt (sourceCircuit c ty) input time).2 i) := by
  rw [state_cell_exact]
  unfold StateCellContract
  split
  next h => simp [initialToken, zeroWord]
  next h => exact conversion_child_contract c hc ty _ _

/-- The expected 2N-bit interface splits into exactly adjacent halves. -/
theorem intended_packed_input (width : Nat) (input : Word (width + width)) :
    (splitWord width (width + width) input).1.val = input.val / pow2 width ∧
    (splitWord width (width + width) input).2.val = input.val % pow2 width ∧
    input.val = (splitWord width (width + width) input).1.val * pow2 width +
      (splitWord width (width + width) input).2.val := by
  have hp : pow2 (width + width) = pow2 width * pow2 width := Nat.pow_add _ _ _
  have hi : input.val < pow2 width * pow2 width := by
    calc input.val < pow2 (width + width) := input.isLt
         _ = pow2 width * pow2 width := hp
  have hq : input.val / pow2 width < pow2 width :=
    (Nat.div_lt_iff_lt_mul (pow2_pos width)).mpr hi
  simp only [splitWord, Nat.add_sub_cancel, Nat.mod_eq_of_lt hq]
  refine ⟨True.intro, True.intro, ?_⟩
  have h := Nat.mod_add_div input.val (pow2 width)
  simpa only [Nat.add_comm, Nat.mul_comm] using h.symm

theorem run_prefix_length (g : Circuit) (input : Nat → Word g.inputType.width) (T : Nat) :
    (runPrefix g input T).length = T := by simp [runPrefix]

theorem run_prefix_sample (g : Circuit) (input : Nat → Word g.inputType.width)
    (T t : Nat) (h : t < T) :
    (runPrefix g input T)[t]'(by simpa [run_prefix_length] using h) =
      packOutput g.configuration.nOut (outputAt g input t) := by
  simp [runPrefix]

theorem prefix_consistency (g : Circuit) (input : Nat → Word g.inputType.width)
    (T U t : Nat) (hT : t < T) (hU : t < U) :
    (runPrefix g input T)[t]'(by simpa [run_prefix_length] using hT) =
    (runPrefix g input U)[t]'(by simpa [run_prefix_length] using hU) := by
  simp [runPrefix]

theorem productive_zero_history (c : Configuration) (hc : Valid c) (ty : InputType)
    (event : Nat) :
    EventContract c ty.width event (zeroWord ty.width)
      (outputAt (sourceCircuit c ty) (fun _ => zeroWord ty.width) (event + c.latency)) :=
  delivery c hc ty (fun _ => zeroWord ty.width) event

/-- Every event in a finite input prefix drains inside the prefix extended
by exactly L sample periods. The total input supplies those sample periods. -/
theorem finite_prefix_drain (c : Configuration) (hc : Valid c) (ty : InputType)
    (input : Nat → Word ty.width) (T event : Nat) (h : event < T) :
    event + c.latency < T + c.latency ∧
    EventContract c ty.width event (input event)
      (outputAt (sourceCircuit c ty) input (event + c.latency)) :=
  ⟨by omega, delivery c hc ty input event⟩

/-- The complete family suite, with all environmental premises visible.
There is no child-correctness, output-behavior, fairness or oracle premise. -/
theorem family_contract (c : Configuration) (hc : Valid c) (ty : InputType)
    (hslice : c.nIn ≤ ty.width) (input : Nat → Word ty.width) :
    generate c ty = some (sourceCircuit c ty) ∧
    (∀ time, SampleContract c ty.width input time
      (outputAt (sourceCircuit c ty) input time)) ∧
    (∀ time (i : Fin c.latency), StateCellContract c ty.width input time i.val
      ((stateAt (sourceCircuit c ty) input time).1 i,
       (stateAt (sourceCircuit c ty) input time).2 i)) ∧
    (∀ horizon, (runPrefix (sourceCircuit c ty) input horizon).length = horizon) ∧
    (∀ time, (packOutput c.nOut (outputAt (sourceCircuit c ty) input time)).bits <
      pow2 (c.nOut + c.nOut)) ∧
    (∀ time event, (outputAt (sourceCircuit c ty) input time).1.origin = some event ↔
      time = event + c.latency) := by
  exact ⟨(generate_exact c ty).mpr ⟨hc, hslice⟩,
    complete_contract c hc ty hslice input,
    state_contract c hc ty input,
    run_prefix_length (sourceCircuit c ty) input,
    fun time => pack_output_bound c.nOut _,
    event_iff_delivery_time c ty input⟩


/-! ## Initializer on evaluated callback arguments -/

structure Inputs where
  ni : Value
  bi : Value
  no : Value
  bo : Value
  q : Value
  o : Value
  delay : Value

def callback (i : Inputs) : Args :=
  [("n_bits_in",i.ni),("bin_pt_in",i.bi),("n_bits_out",i.no),("bin_pt_out",i.bo),
   ("quantization",i.q),("overflow",i.o),("latency",i.delay)]

def evaluated (c : Configuration) : Inputs :=
  ⟨number c.nIn,number c.bpIn,number c.nOut,number c.bpOut,
   text c.quantization.sourceName,text c.overflow.sourceName,number c.latency⟩

def readArgs (a : Args) : Inputs :=
  let raw := serialize (("defaults",emptyCell)::a)
  ⟨getVar "n_bits_in" raw,getVar "bin_pt_in" raw,getVar "n_bits_out" raw,getVar "bin_pt_out" raw,
   getVar "quantization" raw,getVar "overflow" raw,getVar "latency" raw⟩

def stateArgs (a : Args) : Args := ("defaults",emptyCell)::("draw_version",number 2)::a

def integer : Value → Option Int
  | .array c [1,1] [(.finite x,.finite y)] =>
    if c ≠ .char ∧ x.den = 1 ∧ y = 0 then some x.num else none
  | _ => none

def readQuant (v : Value) : Option Quant :=
  if sameValues v (text "Truncate") then some .truncate
  else if sameValues v (text "Round  (unbiased: +/- Inf)") then some .roundAway
  else if sameValues v (text "Round  (unbiased: Even Values)") then some .roundEven
  else none

def readOverflow (v : Value) : Option Overflow :=
  if sameValues v (text "Wrap") then some .wrap
  else if sameValues v (text "Saturate") then some .saturate
  else if sameValues v (text "Error") then some .flagError
  else none

inductive Reject where
  | selection (id message : String)
  | nonIntegral
  | domain (error : ModelError)

/-- MATLAB validates the switches. The integral and range tests delimit
the typed model and do not claim additional MATLAB exceptions. -/
def validate (i : Inputs) : Except Reject Configuration :=
  match readQuant i.q with
  | none => .error (.selection "casper:complex_convert:Quantization" "Unknown quantization selection.")
  | some q => match readOverflow i.o with
    | none => .error (.selection "casper:complex_convert:Overflow" "Unknown overflow selection.")
    | some o => match integer i.ni, integer i.bi, integer i.no, integer i.bo, integer i.delay with
      | some ni, some bi, some no, some bo, some l =>
        match (RawConfiguration.mk ni no l bi bo q.sourceName o.sourceName).resolve with
        | .ok c => .ok c
        | .error e => .error (.domain e)
      | _,_,_,_,_ => .error .nonIntegral

inductive Action where
  | linkInactive
  | dumbdown
  | unmask
  | set (block : String) (fields : List (String × String))
  | annotate (value : String)
  | save (args : Args)

def munge (lib : Bool) (a : Args) : List Action :=
  if lib then [] else
    let m := getVar "munge" (serialize a)
    .linkInactive :: (if sameValues m (text "dumbdown") then [.dumbdown]
      else if sameValues m (text "unmask") then [.unmask] else [])

def setters (c : Configuration) : List (String × String) :=
  let p := converterParameters c
  [("n_bits",toString p.nBits),("bin_pt",toString p.binaryPoint),("quantization",p.quantization),
   ("overflow",p.overflow),("latency",toString p.latency)]

def annotation (c : Configuration) : String :=
  toString c.nIn ++ "_" ++ toString c.bpIn ++ " ==> " ++ toString c.nOut ++ "_" ++
    toString c.bpOut ++ "\n" ++ c.quantization.annotationName ++ ", " ++
    c.overflow.annotationName ++ "\nlatency = " ++ toString c.latency

def redraw (lib : Bool) (a : Args) (c : Configuration) : List Action :=
  munge lib a ++ [.set "convert_re" (setters c), .set "convert_im" (setters c),
    .set "c_to_ri" [("n_bits",toString c.nIn)], .set "c_to_ri" [("bin_pt",toString c.bpIn)],
    .annotate (annotation c), .save (stateArgs a)]

inductive InitResult where
  | maskMismatch
  | rejected (reason : Reject)
  | validationFailed (error : EmptyError)
  | cacheHit
  | drawn (config : Configuration) (actions : List Action) (save : SaveResult)

def sourceInit (maskType : String) (fs : Fields) (h : Hash) (lib : Bool) (old : Cache)
    (a : Args) : InitResult :=
  if maskType ≠ "complex_convert" then .maskMismatch
  else match validate (readArgs a) with
    | .error e => .rejected e
    | .ok c => match sameState fs h old (stateArgs a) with
      | .error e => .validationFailed e
      | .ok true => .cacheHit
      | .ok false => .drawn c (redraw lib a c) (saveState fs h lib old ⟨none,stateArgs a,none⟩)

theorem callback_exact (i : Inputs) (c : Configuration) (a : Args) :
    callback i = [("n_bits_in",i.ni),("bin_pt_in",i.bi),("n_bits_out",i.no),("bin_pt_out",i.bo),
      ("quantization",i.q),("overflow",i.o),("latency",i.delay)] ∧
    evaluated c = ⟨number c.nIn,number c.bpIn,number c.nOut,number c.bpOut,
      text c.quantization.sourceName,text c.overflow.sourceName,number c.latency⟩ ∧
    stateArgs a = ("defaults",.cell [0,0] [])::("draw_version",scalar .double 2)::a ∧
    readArgs a = (let r := serialize (("defaults",.cell [0,0] [])::a)
      Inputs.mk (getVar "n_bits_in" r) (getVar "bin_pt_in" r) (getVar "n_bits_out" r)
        (getVar "bin_pt_out" r) (getVar "quantization" r) (getVar "overflow" r) (getVar "latency" r)) :=
  ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 2000000 in
theorem read_callback (i : Inputs) : readArgs (callback i) = i := by cases i; rfl

theorem integer_exact (v : Value) :
    integer v = match v with
    | .array c [1,1] [(.finite x,.finite y)] =>
      if c ≠ .char ∧ x.den = 1 ∧ y = 0 then some x.num else none
    | _ => none := rfl

theorem integer_number (n : Int) : integer (number n) = some n := rfl

theorem selections_exact (v : Value) :
    readQuant v = (if sameValues v (text "Truncate") then some .truncate
      else if sameValues v (text "Round  (unbiased: +/- Inf)") then some .roundAway
      else if sameValues v (text "Round  (unbiased: Even Values)") then some .roundEven else none) ∧
    readOverflow v = (if sameValues v (text "Wrap") then some .wrap
      else if sameValues v (text "Saturate") then some .saturate
      else if sameValues v (text "Error") then some .flagError else none) := ⟨rfl,rfl⟩

theorem read_quant (q : Quant) : readQuant (text q.sourceName) = some q := by cases q <;> decide
theorem read_overflow (o : Overflow) : readOverflow (text o.sourceName) = some o := by cases o <;> decide

theorem typed_roundtrip (c : Configuration) (hc : Valid c) :
    validate (readArgs (callback (evaluated c))) = .ok c := by
  rw [read_callback]
  simp only [validate,evaluated,read_quant,read_overflow,integer_number]
  have he := resolve_roundtrip c hc
  unfold Configuration.toRaw at he
  rw [he]

theorem source_mask_check_priority (m : String) (fs : Fields) (h : Hash) (lib : Bool)
    (old : Cache) (a : Args) (hm : m ≠ "complex_convert") :
    sourceInit m fs h lib old a = .maskMismatch := by simp [sourceInit, hm]

theorem rejection_before_cache (fs : Fields) (h : Hash) (lib : Bool) (old : Cache)
    (a : Args) (e : Reject) (hr : validate (readArgs a) = .error e) :
    sourceInit "complex_convert" fs h lib old a = .rejected e := by simp [sourceInit,hr]

theorem bad_quantization (fs : Fields) (h : Hash) (lib : Bool) (old : Cache)
    (a : Args) (hq : readQuant (readArgs a).q = none) :
    sourceInit "complex_convert" fs h lib old a =
      .rejected (.selection "casper:complex_convert:Quantization" "Unknown quantization selection.") :=
  rejection_before_cache fs h lib old a _ (by simp [validate,hq])

theorem bad_overflow (fs : Fields) (h : Hash) (lib : Bool) (old : Cache)
    (a : Args) (q : Quant) (hq : readQuant (readArgs a).q = some q)
    (ho : readOverflow (readArgs a).o = none) :
    sourceInit "complex_convert" fs h lib old a =
      .rejected (.selection "casper:complex_convert:Overflow" "Unknown overflow selection.") :=
  rejection_before_cache fs h lib old a _ (by simp [validate,hq,ho])

theorem munge_exact (lib : Bool) (a : Args) :
    munge lib a = (if lib then [] else
      let m := getVar "munge" (serialize a)
      .linkInactive :: (if sameValues m (text "dumbdown") then [.dumbdown]
        else if sameValues m (text "unmask") then [.unmask] else [])) := rfl

theorem redraw_exact (lib : Bool) (a : Args) (c : Configuration) :
    setters c = [("n_bits",toString c.nOut),("bin_pt",toString c.bpOut),
      ("quantization",c.quantization.sourceName),("overflow",c.overflow.childName),
      ("latency",toString c.latency)] ∧
    redraw lib a c = munge lib a ++ [.set "convert_re" (setters c),.set "convert_im" (setters c),
      .set "c_to_ri" [("n_bits",toString c.nIn)],.set "c_to_ri" [("bin_pt",toString c.bpIn)],
      .annotate (toString c.nIn ++ "_" ++ toString c.bpIn ++ " ==> " ++ toString c.nOut ++ "_" ++
        toString c.bpOut ++ "\n" ++ c.quantization.annotationName ++ ", " ++
        c.overflow.annotationName ++ "\nlatency = " ++ toString c.latency),
      .save (stateArgs a)] := ⟨rfl,rfl⟩

theorem validated_init (fs : Fields) (h : Hash) (lib : Bool) (old : Cache)
    (a : Args) (c : Configuration) (hc : validate (readArgs a) = .ok c) :
    sourceInit "complex_convert" fs h lib old a =
      (match sameState fs h old (stateArgs a) with
       | .error e => .validationFailed e
       | .ok true => .cacheHit
       | .ok false => .drawn c (redraw lib a c)
         (.write ⟨some (storedData h lib (rowCell (stateArgs a)) (stateArgs a)),true⟩)) := by
  simp [sourceInit,hc,ordinary_save]

/-- CASPER-238 for every valid caller, hash, previous state and library status. -/
theorem error_selection_contract (fs : Fields) (h : Hash) (lib : Bool) (old : Cache)
    (c : Configuration) (hc : Valid c) (ho : c.overflow = .flagError) :
    let a := callback (evaluated c)
    c.toRaw.overflow = "Error" ∧ c.toRaw.resolve = .ok c ∧
    (converterParameters c).overflow = "Flag as error" ∧
    setters c = [("n_bits",toString c.nOut),("bin_pt",toString c.bpOut),
      ("quantization",c.quantization.sourceName),("overflow","Flag as error"),("latency",toString c.latency)] ∧
    annotation c = toString c.nIn ++ "_" ++ toString c.bpIn ++ " ==> " ++ toString c.nOut ++ "_" ++
      toString c.bpOut ++ "\n" ++ c.quantization.annotationName ++ ", error\nlatency = " ++ toString c.latency ∧
    sourceInit "complex_convert" fs h lib old a =
      (match sameState fs h old (stateArgs a) with
       | .error e => .validationFailed e
       | .ok true => .cacheHit
       | .ok false => .drawn c (redraw lib a c)
         (.write ⟨some (storedData h lib (rowCell (stateArgs a)) (stateArgs a)),true⟩)) := by
  refine ⟨?_,resolve_roundtrip c hc,?_,?_,?_,validated_init fs h lib old _ c (typed_roundtrip c hc)⟩
  all_goals simp [Configuration.toRaw, converterParameters, setters, annotation, ho,
    Overflow.sourceName, Overflow.childName, Overflow.annotationName, String.append_assoc]

def libraryCache : Cache :=
  ⟨some ⟨none,scalar .uint32 22935100,none,
    ("defaults",emptyCell)::callback (evaluated maskDefault),false⟩,true⟩

theorem legacy_miss (h : Hash) (a : Args) :
    libraryCache.data.any (fun s => matchKey h s a) = false := rfl


theorem typed_validation_exact (i : Inputs) :
    validate i = (match readQuant i.q with
    | none => .error (.selection "casper:complex_convert:Quantization" "Unknown quantization selection.")
    | some q => match readOverflow i.o with
      | none => .error (.selection "casper:complex_convert:Overflow" "Unknown overflow selection.")
      | some o => match integer i.ni, integer i.bi, integer i.no, integer i.bo, integer i.delay with
        | some ni, some bi, some no, some bo, some l =>
          match (RawConfiguration.mk ni no l bi bo q.sourceName o.sourceName).resolve with
          | .ok c => .ok c
          | .error e => .error (.domain e)
        | _,_,_,_,_ => .error .nonIntegral) := rfl

theorem legacy_redraw (fs : Fields) (h : Hash) (lib : Bool) (c : Configuration) (hc : Valid c)
    (hv : validateEmpty fs (stateArgs (callback (evaluated c))) = none) :
    let a := callback (evaluated c)
    sourceInit "complex_convert" fs h lib libraryCache a = .drawn c (redraw lib a c)
      (.write ⟨some (storedData h lib (rowCell (stateArgs a)) (stateArgs a)),true⟩) := by
  dsimp only
  rw [validated_init fs h lib libraryCache _ c (typed_roundtrip c hc)]
  simp only [sameState,hv,legacy_miss]

theorem wiring_exact {α : Type} (x y : α) :
    sourceRouting = ⟨.real,.imaginary,.real,.imaginary⟩ ∧
    selectChannel (x,y) .real = x ∧ selectChannel (x,y) .imaginary = y ∧
    splitterPort .real = ⟨.split,1⟩ ∧ splitterPort .imaginary = ⟨.split,2⟩ ∧
    converterPort .real = ⟨.convertRe,1⟩ ∧ converterPort .imaginary = ⟨.convertIm,1⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The checked observation distinguishes errors from every word, including zero.
It reports the condition at the event's delivery index. -/
def outOfRange (c : Configuration) (x : Int) : Bool :=
  let z := requantize c.quantization x c.bpIn c.bpOut
  let half : Int := pow2 (c.nOut - 1)
  decide (z < -half ∨ half ≤ z)

def checkedOutput (c : Configuration) (ty : InputType) (input : Nat → Word ty.width)
    (t : Nat) : Option PublicWord :=
  let lanes := sourceIntegers c.nIn ty.width (input (t - c.latency))
  if c.overflow = .flagError ∧ c.latency ≤ t ∧
      (outOfRange c lanes.1 || outOfRange c lanes.2) then none
  else some (packOutput c.nOut (outputAt (sourceCircuit c ty) input t))

theorem checked_delivery (c : Configuration) (ty : InputType) (input : Nat → Word ty.width)
    (e : Nat) :
    let lanes := sourceIntegers c.nIn ty.width (input e)
    checkedOutput c ty input (e + c.latency) = none ↔ c.overflow = .flagError ∧
      (¬InSignedRange c.nOut (requantize c.quantization lanes.1 c.bpIn c.bpOut) ∨
       ¬InSignedRange c.nOut (requantize c.quantization lanes.2 c.bpIn c.bpOut)) := by
  simp [checkedOutput, outOfRange, InSignedRange]
  omega

theorem checked_bits (c : Configuration) (ty : InputType) (input : Nat → Word ty.width)
    (t : Nat) (hr : checkedOutput c ty input t ≠ none) :
    checkedOutput c ty input t = some (packOutput c.nOut (outputAt (sourceCircuit c ty) input t)) := by
  simp only [checkedOutput] at *
  split <;> simp_all

theorem checked_startup (c : Configuration) (ty : InputType) (input : Nat → Word ty.width)
    (t : Nat) (ht : t < c.latency) :
    checkedOutput c ty input t = some ⟨c.nOut+c.nOut,false,0,0⟩ := by
  simp [checkedOutput, Nat.not_le.mpr ht, startup c ty input t ht, packOutput, initialToken, zeroWord]


theorem entries_refl (xs : List Number) : xs.isEqv xs (entryEqual true) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.isEqv, ih, entryEqual]

theorem snapshot_refl (v : Value) : sameValues v v = true := by
  refine Value.rec (motive_1 := fun x => sameValues x x = true)
    (motive_2 := fun xs => compareCells true true xs xs = true) ?_ ?_ rfl ?_ v
  · intro c s xs
    rw [(equality_arrays c c s s xs xs).2.2]
    simp [entries_refl]
  · intro s xs ih
    change (decide (s = s) && compareCells true true xs xs) = true
    simp [ih]
  · intro x xs hx hxs
    change (sameValues x x && compareCells true true xs xs) = true
    rw [hx,hxs]; rfl

theorem save_roundtrip (fs : Fields) (h : Hash) (a : Args) (hv : validateEmpty fs a = none) :
    sameState fs h ⟨some (storedData h false (rowCell a) a),true⟩ a = .ok true ∧
    sameState fs h ⟨some (storedData h true (rowCell a) a),true⟩ a = .ok false := by
  have hv3 := (numeric_singleton .double .double 3).2.1
  have hs := (numeric_singleton .uint32 .uint32 (h (rowCell a))).2.1
  simp only [sameState, hv, storedData, Bool.false_eq_true, ↓reduceIte, Option.any_some, matchKey,
    snapshot_refl, number, hv3, hs]
  exact ⟨rfl,rfl⟩

theorem legacy_fields :
    libraryCache = ⟨some ⟨none,scalar .uint32 22935100,none,
      [("defaults",.cell [0,0] []),("n_bits_in",number 8),("bin_pt_in",number 7),
       ("n_bits_out",number 8),("bin_pt_out",number 7),("quantization",text "Truncate"),
       ("overflow",text "Wrap"),("latency",number 3)],false⟩,true⟩ := rfl

end Casper.ComplexConvert

namespace Casper.ComplexConvert.Simulink
open Casper.Simulink

def inputs (ty : InputType) : Ports :=
  single { w := ty.width, arith := if ty.signed then .signed else .unsigned, bp := ty.binaryPoint }

def outputs (c : Configuration) : Ports := single (packed (c.nOut + c.nOut))

def encode (ty : InputType) (x : Stream (inputs ty)) (t : Nat) : Word ty.width :=
  ((x t).data ()).toFin

def decode (c : Configuration) (marker : Nat → Bool) (y : Output c.nOut) :
    PortFrame (outputs c) :=
  ⟨fun _ => BitVec.ofNat _ (packOutput c.nOut y).bits, (y.1.origin.map marker).getD false⟩

def block (c : Configuration) (ty : InputType) : SimulinkBlock (inputs ty) (outputs c) :=
  ⟨fun x t => decode c (pulses x) (outputAt (sourceCircuit c ty) (encode ty x) t)⟩

theorem spec (c : Configuration) (hc : Valid c) (ty : InputType) (hw : c.nIn ≤ ty.width)
    (x : Stream (inputs ty)) (t : Nat) :
    ∃ y, SampleContract c ty.width (encode ty x) t y ∧
      (block c ty).run x t = decode c (pulses x) y ∧
      (((block c ty).run x t).data ()).toNat = (packOutput c.nOut y).bits := by
  have h := family_contract c hc ty hw (encode ty x)
  refine ⟨_, h.2.1 t, rfl, ?_⟩
  exact Nat.mod_eq_of_lt (h.2.2.2.2.1 t)

theorem sync (c : Configuration) (ty : InputType) :
    SyncContract (block c ty) c.latency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change (decode c (pulses x) (outputAt (sourceCircuit c ty) (encode ty x) t)).sync = _
  rw [output_exact, shift]
  split <;> rfl

end Casper.ComplexConvert.Simulink
