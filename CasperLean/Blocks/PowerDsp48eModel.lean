import CasperLean.Blocks.PowerDsp48eArithmetic

/-!
Executable, clocked register model of the static SID108 drawing. This is a
dedicated DSP48E interpreter, not `Netlist.run` or the repository recursive
evaluator. Every state field is a source-selected data register (A/B pairs
share identical clock controls). Event labels are ghost instrumentation.
-/

namespace Casper.PowerDsp48e

structure Config where
  width : Nat := 18
  inputWidth : Nat := 36
  deriving DecidableEq, Repr

/-- The xBlock guard limits both B conversions. Input range is a separate
child condition, since the function does not receive the inherited width. -/
def Supported (c : Config) : Prop :=
  0 < c.width ∧ c.width ≤ 18 ∧ c.width ≤ c.inputWidth

inductive ConfigError
  | invalidEdit | nonPositiveWidth | exceedsDspWidth | inputSliceTooNarrow
  deriving DecidableEq, Repr

/-- The positive constraint from mask_integer precedes PowerDsp48eBitWidth. -/
def guardWidth (w : Int) : Except ConfigError Nat :=
  if w ≤ 0 then .error .nonPositiveWidth
  else if 18 < w then .error .exceedsDspWidth
  else .ok w.toNat

/-- Classes at the validateattributes / double boundary. A finite scalar
records the exact value *after* conversion, without rounding it to an integer. -/
inductive WidthEdit
  | numeric (value : Rat)
  | logical (value : Bool)
  | nonNumeric | nonScalar | nonReal | nonFinite

def validateEdit : WidthEdit → Except ConfigError Nat
  | .numeric q => if q.den = 1 then guardWidth q.num else .error .invalidEdit
  | .logical b => guardWidth (if b then 1 else 0)
  | _ => .error .invalidEdit

theorem guard_valid (w : Int) (k : Nat) :
    guardWidth w = .ok k ↔ 0 < w ∧ w ≤ 18 ∧ w = k := by
  unfold guardWidth
  split_ifs <;> simp <;> omega

theorem edit_valid (e : WidthEdit) (w : Nat) :
    validateEdit e = .ok w ↔ 0 < w ∧ w ≤ 18 ∧
      (e = .numeric w ∨ (e = .logical true ∧ w = 1)) := by
  cases e with
  | numeric q =>
    simp only [validateEdit, WidthEdit.numeric.injEq, reduceCtorEq, false_and, or_false]
    constructor
    · intro h
      split at h
      · obtain ⟨hp, hu, he⟩ := (guard_valid _ _).mp h
        exact ⟨by omega, by omega, by
          rw [← Rat.coe_int_num_of_den_eq_one (q := q) (by assumption), he]
          simp⟩
      · contradiction
    · rintro ⟨hp, hu, rfl⟩
      simp [guard_valid, hp, hu]
  | logical b =>
    cases b <;> simp [validateEdit, guard_valid]
    omega
  | _ => simp [validateEdit]

theorem invalid_edits (q : Rat) (hf : q.den ≠ 1) :
    validateEdit (.numeric q) = .error .invalidEdit ∧
    validateEdit .nonNumeric = .error .invalidEdit ∧
    validateEdit .nonScalar = .error .invalidEdit ∧
    validateEdit .nonReal = .error .invalidEdit ∧
    validateEdit .nonFinite = .error .invalidEdit ∧
    validateEdit (.logical false) = .error .nonPositiveWidth ∧
    validateEdit (.logical true) = .ok 1 := by
  simp [validateEdit, hf, guardWidth]

theorem integer_edit (w : Int) : validateEdit (.numeric w) = guardWidth w := by
  simp [validateEdit]

def checked (w n : Int) : Except ConfigError Config :=
  match guardWidth w with
  | .error err => .error err
  | .ok k => if n < k then .error .inputSliceTooNarrow else .ok ⟨k, n.toNat⟩

theorem too_wide_rejected (w n : Int) (h : 18 < w) :
    validateEdit (.numeric w) = .error .exceedsDspWidth ∧
    checked w n = .error .exceedsDspWidth := by
  simp [checked, integer_edit, guardWidth, h, show ¬ w ≤ 0 by omega]

theorem configuration_coverage (w n : Int) :
    (w ≤ 0 ∧ checked w n = .error .nonPositiveWidth) ∨
    (0 < w ∧ 18 < w ∧ checked w n = .error .exceedsDspWidth) ∨
    (0 < w ∧ w ≤ 18 ∧ n < w ∧ checked w n = .error .inputSliceTooNarrow) ∨
    (0 < w ∧ w ≤ 18 ∧ w ≤ n ∧ checked w n = .ok ⟨w.toNat, n.toNat⟩) := by
  by_cases h0 : w ≤ 0
  · exact Or.inl ⟨h0, by simp [checked, guardWidth, h0]⟩
  by_cases h18 : 18 < w
  · exact Or.inr (Or.inl ⟨by omega, h18, (too_wide_rejected w n h18).2⟩)
  have he : (w.toNat : Int) = w := by omega
  by_cases hn : n < w
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hn,
      by simp [checked, guardWidth, h0, h18, he, hn]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega,
      by simp [checked, guardWidth, h0, h18, he, hn]⟩))

theorem checked_valid (w n : Int) (c : Config) :
    checked w n = .ok c ↔
      0 < w ∧ w ≤ 18 ∧ w ≤ n ∧ c = ⟨w.toNat, n.toNat⟩ := by
  rcases configuration_coverage w n with ⟨h, he⟩ | ⟨_, h, he⟩ |
    ⟨_, _, h, he⟩ | ⟨hp, hu, hn, he⟩
  · simp [he, show ¬ 0 < w by omega]
  · simp [he, show ¬ w ≤ 18 by omega]
  · simp [he, show ¬ w ≤ n by omega]
  · simp [he, hp, hu, hn, eq_comm]

theorem checked_supported {w n : Int} {c : Config}
    (h : checked w n = .ok c) : Supported c := by
  rcases (checked_valid w n c).mp h with ⟨hw, h18, hn, rfl⟩
  unfold Supported
  dsimp only
  omega

theorem supported_checked (c : Config) (h : Supported c) :
    checked c.width c.inputWidth = .ok c := by
  rcases c with ⟨w,n⟩
  dsimp only [Supported] at h
  apply (checked_valid _ _ _).mpr
  dsimp only
  exact ⟨by omega, by omega, by omega, by simp⟩

theorem default_supported : Supported ({} : Config) := by unfold Supported; decide

/-- Inherited signedness and binary point are discarded by the source slices.
The word is deliberately allowed to be noncanonical; slicing selects its bits. -/
structure Input where
  raw : Nat
  signedMetadata : Bool := false
  binaryPoint : Int := 0
  deriving DecidableEq, Repr

structure Operands where
  origin : Nat
  a : Int
  b : Int
  deriving DecidableEq, Repr

structure Product where
  origin : Nat
  value : Int
  deriving DecidableEq, Repr

structure Accumulator where
  realOrigin : Nat
  imagOrigin : Nat
  value : Int
  deriving DecidableEq, Repr

structure Output where
  bits : Int
  width : Nat
  binaryPoint : Nat
  signedMetadata : Bool := false
  realOrigin : Nat
  imagOrigin : Nat
  deriving DecidableEq, Repr

def realOperands (c : Config) (t : Nat) (x : Input) : Operands :=
  let r := realLane c.inputWidth c.width x.raw
  ⟨t, convertA r, convertB r⟩

def imagOperands (c : Config) (t : Nat) (x : Input) : Operands :=
  let i := imagLane c.width x.raw
  ⟨t, convertA i, convertB i⟩

def multiply (x : Operands) : Product := ⟨x.origin, dspProduct x.a x.b⟩

def accumulate (r i : Product) : Accumulator :=
  ⟨r.origin, i.origin, dspAdd r.value i.value⟩

def joinProducts : Option Product → Option Product → Option Accumulator
  | some r, some i => some (accumulate r i)
  | _, _ => none

def formatOutput (c : Config) (a : Accumulator) : Output :=
  ⟨outputBits c.width a.value, 2*c.width, 2*(c.width-1), false,
    a.realOrigin, a.imagOrigin⟩

/-- The two extra real A/B registers align its product with the imaginary
PCOUT register. The first DSP's ordinary P port is terminated. -/
structure State where
  realAB1 : Option Operands
  realAB2 : Option Operands
  realM : Option Product
  imagAB1 : Option Operands
  imagM : Option Product
  imagP : Option Product
  realP : Option Accumulator
  deriving DecidableEq, Repr

/-- `none` is missing modeled information, not a physical valid signal or a
claim that silicon registers start as unknown rather than reset zero. -/
def initial : State := ⟨none, none, none, none, none, none, none⟩

def step (c : Config) (t : Nat) (x : Option Input) (s : State) : State :=
  { realAB1 := x.map (realOperands c t)
    realAB2 := s.realAB1
    realM := s.realAB2.map multiply
    imagAB1 := x.map (imagOperands c t)
    imagM := s.imagAB1.map multiply
    imagP := s.imagM
    realP := joinProducts s.realM s.imagP }

def state (c : Config) (input : Nat → Option Input) : Nat → State
  | 0 => initial
  | t+1 => step c t (input t) (state c input t)

def observe (c : Config) (s : State) : Option Output := s.realP.map (formatOutput c)

def sample (c : Config) (input : Nat → Option Input) (t : Nat) : Option Output :=
  observe c (state c input t)

def run (c : Config) (input : Nat → Option Input) (horizon : Nat) : List (Option Output) :=
  (List.range horizon).map (sample c input)

/-- Arithmetic expression independent of the register implementation. -/
def specifiedOutput (c : Config) (origin : Nat) (x : Input) : Output :=
  ⟨specificationValue c.width (realLane c.inputWidth c.width x.raw)
      (imagLane c.width x.raw),
    2*c.width, 2*(c.width-1), false, origin, origin⟩

def specification (c : Config) (input : Nat → Option Input) (t : Nat) : Option Output :=
  if 4 ≤ t then (input (t-4)).map (specifiedOutput c (t-4)) else none

def history {α : Type} (delay : Nat) (f : Nat → Input → α)
    (input : Nat → Option Input) (t : Nat) : Option α :=
  if delay ≤ t then (input (t-delay)).map (f (t-delay)) else none

/-- A closed-form register invariant. This is used only for internal state;
the public `specification` above has independent arithmetic. -/
def pipelineState (c : Config) (input : Nat → Option Input) (t : Nat) : State :=
  { realAB1 := history 1 (realOperands c) input t
    realAB2 := history 2 (realOperands c) input t
    realM := history 3 (fun k x => multiply (realOperands c k x)) input t
    imagAB1 := history 1 (imagOperands c) input t
    imagM := history 2 (fun k x => multiply (imagOperands c k x)) input t
    imagP := history 3 (fun k x => multiply (imagOperands c k x)) input t
    realP := history 4 (fun k x => accumulate (multiply (realOperands c k x))
      (multiply (imagOperands c k x))) input t }

theorem state_initial (c : Config) (input : Nat → Option Input) :
    state c input 0 = initial := rfl

theorem state_step (c : Config) (input : Nat → Option Input) (t : Nat) :
    state c input (t+1) = step c t (input t) (state c input t) := rfl

theorem history_succ {α : Type} (d t : Nat) (f : Nat → Input → α)
    (input : Nat → Option Input) :
    history (d+1) f input (t+1) = history d f input t := by
  simp only [history, Nat.add_le_add_iff_right, Nat.add_sub_add_right]

theorem history_one {α : Type} (t : Nat) (f : Nat → Input → α)
    (input : Nat → Option Input) :
    history 1 f input (t+1) = (input t).map (f t) := by
  simp [history]

theorem history_zero {α : Type} (t : Nat) (f : Nat → Input → α)
    (input : Nat → Option Input) :
    history 0 f input t = (input t).map (f t) := by
  simp [history]

theorem map_history {α β : Type} (d t : Nat) (g : α → β)
    (f : Nat → Input → α) (input : Nat → Option Input) :
    (history d f input t).map g = history d (fun k x => g (f k x)) input t := by
  simp only [history]
  split_ifs <;> simp [Option.map_map, Function.comp_def]

theorem join_history (d t : Nat) (f g : Nat → Input → Product)
    (input : Nat → Option Input) :
    joinProducts (history d f input t) (history d g input t) =
      history d (fun k x => accumulate (f k x) (g k x)) input t := by
  unfold history
  split_ifs
  · cases input (t-d) <;> rfl
  · rfl

theorem pipeline_step (c : Config) (input : Nat → Option Input) (t : Nat) :
    step c t (input t) (pipelineState c input t) = pipelineState c input (t+1) := by
  simp only [step, pipelineState, history_succ, history_zero, map_history, join_history]

theorem state_pipeline (c : Config) (input : Nat → Option Input) (t : Nat) :
    state c input t = pipelineState c input t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [state_step, ih, pipeline_step]


/-- Byte-pinned source node inventory; SourceBlock identities exclude icon/layout data. -/
def sourceNodes : List (String × String × String) := [
  ("108:1","c","Inport"),
  ("108:2","Constant1","xbsIndex_r4/Constant"),
  ("108:3","Constant2","xbsIndex_r4/Constant"),
  ("108:4","Constant3","xbsIndex_r4/Constant"),
  ("108:5","Constant4","xbsIndex_r4/Constant"),
  ("108:6","Constant5","xbsIndex_r4/Constant"),
  ("108:7","Constant6","xbsIndex_r4/Constant"),
  ("108:8","Constant7","xbsIndex_r4/Constant"),
  ("108:9","Constant8","xbsIndex_r4/Constant"),
  ("108:10","Convert","xbsIndex_r4/Convert"),
  ("108:11","Convert2","xbsIndex_r4/Convert"),
  ("108:12","Convert3","xbsIndex_r4/Convert"),
  ("108:13","Convert4","xbsIndex_r4/Convert"),
  ("108:14","DSP48E_0","xbsIndex_r4/DSP48E"),
  ("108:15","DSP48E_1","xbsIndex_r4/DSP48E"),
  ("108:16","Terminator","Terminator"),
  ("108:17","reinterp_imag","xbsIndex_r4/Reinterpret"),
  ("108:18","reinterp_power","xbsIndex_r4/Reinterpret"),
  ("108:19","reinterp_real","xbsIndex_r4/Reinterpret"),
  ("108:20","slice_imag","xbsIndex_r4/Slice"),
  ("108:21","slice_power","xbsIndex_r4/Slice"),
  ("108:22","slice_real","xbsIndex_r4/Slice"),
  ("108:23","p","Outport")
]

/-- Complete directed data/control wiring from the SLX member. -/
def sourceWires : List (String × String) := [
  ("108:18#out:1","108:23#in:1"),
  ("108:17#out:1","108:11#in:1"),
  ("108:17#out:1","108:13#in:1"),
  ("108:19#out:1","108:12#in:1"),
  ("108:19#out:1","108:10#in:1"),
  ("108:15#out:1","108:21#in:1"),
  ("108:21#out:1","108:18#in:1"),
  ("108:8#out:1","108:14#in:6"),
  ("108:9#out:1","108:14#in:5"),
  ("108:2#out:1","108:14#in:4"),
  ("108:7#out:1","108:14#in:3"),
  ("108:13#out:1","108:14#in:2"),
  ("108:11#out:1","108:14#in:1"),
  ("108:12#out:1","108:15#in:2"),
  ("108:1#out:1","108:20#in:1"),
  ("108:1#out:1","108:22#in:1"),
  ("108:22#out:1","108:19#in:1"),
  ("108:20#out:1","108:17#in:1"),
  ("108:5#out:1","108:15#in:7"),
  ("108:6#out:1","108:15#in:6"),
  ("108:3#out:1","108:15#in:5"),
  ("108:4#out:1","108:15#in:4"),
  ("108:14#out:2","108:15#in:3"),
  ("108:14#out:1","108:16#in:1"),
  ("108:10#out:1","108:15#in:1")
]

/-- One input, one output, two DSPs, eight constants and no public control port.
The only cascade is the first DSP PCOUT into the second DSP PCIN. -/
theorem source_structure :
    sourceNodes.length = 23 ∧ sourceWires.length = 25 ∧
    sourceNodes.filter (fun x => x.2.2 == "Inport") = [("108:1", "c", "Inport")] ∧
    sourceNodes.filter (fun x => x.2.2 == "Outport") = [("108:23", "p", "Outport")] ∧
    ("108:14#out:2", "108:15#in:3") ∈ sourceWires ∧
    ("108:14#out:1", "108:16#in:1") ∈ sourceWires := by decide

/-- Resolved primitive settings. Slices return unsigned integers. Constants,
slices and reinterprets are combinational. The A and B paths use signed
integer Truncate/Wrap converts. The DSP has a direct signed multiplier,
registered controls and ONE48 mode, with no external enables or resets. -/
inductive Child
  | input (port : Nat)
  | constant (bits value : Nat) (isSigned : Bool)
  | convert (bits point latency : Nat) (isSigned : Bool)
  | dsp (a b p depthA depthB depthM depthP : Nat) (pcin pcout : Bool)
  | terminate
  | reinterpret (bits point : Nat) (isSigned : Bool)
  | slice (bits : Nat) (fromMSB : Bool)
  | output (port bits point : Nat) (isSigned : Bool)

abbrev Node := (String × String × String) × Child
abbrev Wire := String × String

def settings (w : Nat) : List Child :=
  let control := fun bits value => Child.constant bits value false
  let cast := fun bits => Child.convert bits 0 0 true
  let dsp := fun depth cascade => Child.dsp 25 18 48 depth depth 1 1 cascade (!cascade)
  [.input 1, control 4 0, control 4 0, control 7 21, control 3 0, control 1 0,
   control 7 5, control 3 0, control 1 0, cast 30, cast 30, cast 18, cast 18,
   dsp 1 false, dsp 2 true, .terminate, .reinterpret w 0 true,
   .reinterpret (2*w) (2*(w-1)) false, .reinterpret w 0 true, .slice w false,
   .slice (2*w) false, .slice w true, .output 1 (2*w) (2*(w-1)) false]

def savedNodes (w : Nat) : List Node := sourceNodes.zip (settings w)

/-- Specification indexed by the saved SIDs, independently of the zip. -/
def requiredNodes (w : Nat) : List Node := [
  (("108:1","c","Inport"), .input 1),
  (("108:2","Constant1","xbsIndex_r4/Constant"), .constant 4 0 false),
  (("108:3","Constant2","xbsIndex_r4/Constant"), .constant 4 0 false),
  (("108:4","Constant3","xbsIndex_r4/Constant"), .constant 7 21 false),
  (("108:5","Constant4","xbsIndex_r4/Constant"), .constant 3 0 false),
  (("108:6","Constant5","xbsIndex_r4/Constant"), .constant 1 0 false),
  (("108:7","Constant6","xbsIndex_r4/Constant"), .constant 7 5 false),
  (("108:8","Constant7","xbsIndex_r4/Constant"), .constant 3 0 false),
  (("108:9","Constant8","xbsIndex_r4/Constant"), .constant 1 0 false),
  (("108:10","Convert","xbsIndex_r4/Convert"), .convert 30 0 0 true),
  (("108:11","Convert2","xbsIndex_r4/Convert"), .convert 30 0 0 true),
  (("108:12","Convert3","xbsIndex_r4/Convert"), .convert 18 0 0 true),
  (("108:13","Convert4","xbsIndex_r4/Convert"), .convert 18 0 0 true),
  (("108:14","DSP48E_0","xbsIndex_r4/DSP48E"), .dsp 25 18 48 1 1 1 1 false true),
  (("108:15","DSP48E_1","xbsIndex_r4/DSP48E"), .dsp 25 18 48 2 2 1 1 true false),
  (("108:16","Terminator","Terminator"), .terminate),
  (("108:17","reinterp_imag","xbsIndex_r4/Reinterpret"), .reinterpret w 0 true),
  (("108:18","reinterp_power","xbsIndex_r4/Reinterpret"), .reinterpret (2*w) (2*(w-1)) false),
  (("108:19","reinterp_real","xbsIndex_r4/Reinterpret"), .reinterpret w 0 true),
  (("108:20","slice_imag","xbsIndex_r4/Slice"), .slice w false),
  (("108:21","slice_power","xbsIndex_r4/Slice"), .slice (2*w) false),
  (("108:22","slice_real","xbsIndex_r4/Slice"), .slice w true),
  (("108:23","p","Outport"), .output 1 (2*w) (2*(w-1)) false)
]

def link (src port dst slot : Nat) : Wire :=
  (s!"108:{src}#out:{port}", s!"108:{dst}#in:{slot}")

/-- Every sink pin in XML order, including fanout, controls, PCIN and p. -/
def requiredWires : List Wire := [
  link 18 1 23 1, link 17 1 11 1, link 17 1 13 1, link 19 1 12 1,
  link 19 1 10 1, link 15 1 21 1, link 21 1 18 1,
  link 8 1 14 6, link 9 1 14 5, link 2 1 14 4, link 7 1 14 3,
  link 13 1 14 2, link 11 1 14 1, link 12 1 15 2,
  link 1 1 20 1, link 1 1 22 1, link 22 1 19 1, link 20 1 17 1,
  link 5 1 15 7, link 6 1 15 6, link 3 1 15 5, link 4 1 15 4,
  link 14 2 15 3, link 14 1 16 1, link 10 1 15 1]

theorem saved_graph_exact (w : Nat) :
    (settings w).length = 23 ∧ savedNodes w = requiredNodes w ∧
    sourceWires = requiredWires := by
  exact ⟨rfl, rfl, rfl⟩

/-- The xBlock function leaves ordinary P of DSP0 unused. The saved
drawing supplies the otherwise absent Terminator and its one wire. -/
def generatedNodes (w : Nat) := (savedNodes w).filter (fun x => x.1.1 != "108:16")
def generatedWires := sourceWires.filter (fun x => x.2 != "108:16#in:1")

structure Drawing where
  width : Nat
  nodes : List Node
  wires : List Wire

def generate (e : WidthEdit) : Except ConfigError Drawing :=
  match validateEdit e with
  | .error err => .error err
  | .ok w => .ok ⟨w, generatedNodes w, generatedWires⟩

/-- Delete just the 16th node and the 24th connection from the specification. -/
def requiredDrawing (w : Nat) : Drawing :=
  ⟨w, (requiredNodes w).take 15 ++ (requiredNodes w).drop 16,
      requiredWires.take 23 ++ requiredWires.drop 24⟩

theorem generated_graph_exact (w : Nat) :
    (generatedNodes w).length = 22 ∧ generatedWires.length = 24 ∧
    (⟨w, generatedNodes w, generatedWires⟩ : Drawing) = requiredDrawing w := by
  exact ⟨rfl, rfl, rfl⟩

theorem generate_rejects (e : WidthEdit) (err : ConfigError)
    (h : validateEdit e = .error err) : generate e = .error err := by
  simp [generate, h]

theorem generate_valid (e : WidthEdit) (d : Drawing) :
    generate e = .ok d ↔ 0 < d.width ∧ d.width ≤ 18 ∧
      (e = .numeric d.width ∨ (e = .logical true ∧ d.width = 1)) ∧
      d = requiredDrawing d.width := by
  constructor
  · intro h
    unfold generate at h
    cases he : validateEdit e with
    | error err => rw [he] at h; contradiction
    | ok w =>
      rw [he] at h
      cases h
      obtain ⟨hp, hu, hw⟩ := (edit_valid e w).mp he
      exact ⟨hp, hu, hw, (generated_graph_exact w).2.2⟩
  · rintro ⟨hp, hu, hw, hd⟩
    have hv := (edit_valid e d.width).mpr ⟨hp, hu, hw⟩
    unfold generate
    rw [hv]
    exact congrArg Except.ok ((generated_graph_exact d.width).2.2.trans hd.symm)

end Casper.PowerDsp48e
