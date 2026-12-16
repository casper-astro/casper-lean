import Std

/-!
Exact finite-word CORDIC arithmetic for the saved `finedelay_fstop_prog_cordic`
block.  The pinned `casper_library_delays.slx` contains the quadrant mapper,
rotation elements, and quadrant correction in systems 198, 198_2, 198_6,
198_172, and 198_158.  The second lane is a duplicate under system 199.

Every coefficient is an explicit finite word.  MATLAB evaluation of pi, atan,
and 1/1.646760 and the vendor conversion of those constants are external
correspondence boundaries.  In particular this model does not replace the
finite arithmetic with an ideal sine/cosine function.  Positive source stage
counts select a finite list of angle words; the total empty-list model is
also defined but does not assert that a zero-stage source mask can execute.
-/
namespace Casper.Blocks.FineDelayFstopProgCordic.Arithmetic

structure Config where
  width : Nat
  binaryPoint : Int
  gain : BitVec width
  positiveHalfPi : BitVec width
  negativeHalfPi : BitVec width
  angles : List (BitVec width)

def stageCount (c : Config) : Nat := c.angles.length

/-- The raw source has positive scalar integer stages.  Width-zero and
empty-list arithmetic remain total model boundaries, not vendor-legality
claims.  No numerical properties of the finite constants are assumed. -/
def PositiveModel (c : Config) : Prop := 0 < c.width ∧ 0 < stageCount c

structure State (width : Nat) where
  x : BitVec width
  y : BitVec width
  z : BitVec width
  deriving DecidableEq, Repr

/-- Signed arithmetic right shift with truncation toward negative infinity.
The shift is applied to the signed interpretation, before the destination
word wraps.  A binary point is metadata and does not change this word rule. -/
def shifted {width : Nat} (x : BitVec width) (j : Nat) : Int :=
  x.toInt / Int.ofNat (2 ^ j)

def negateWord {width : Nat} (x : BitVec width) : BitVec width :=
  BitVec.ofInt width (-x.toInt)

/-- Simultaneous x/y/z update of the source's three AddSub blocks.  Each
right-hand side reads the old state.  The source sign slice selects the
negative residual branch; a zero residual takes the other branch. -/
def processingElement {width : Nat} (j : Nat) (epsilon : BitVec width)
    (s : State width) : State width :=
  if s.z.toInt < 0 then
    ⟨BitVec.ofInt width (s.x.toInt + shifted s.y j),
     BitVec.ofInt width (s.y.toInt - shifted s.x j),
     BitVec.ofInt width (s.z.toInt + epsilon.toInt)⟩
  else
    ⟨BitVec.ofInt width (s.x.toInt - shifted s.y j),
     BitVec.ofInt width (s.y.toInt + shifted s.x j),
     BitVec.ofInt width (s.z.toInt - epsilon.toInt)⟩

/-- Independent local word equations.  This relation neither calls the
processing element nor assumes its correctness. -/
def StepRelation {width : Nat} (j : Nat) (epsilon : BitVec width)
    (s t : State width) : Prop :=
  if s.z.toInt < 0 then
    t.x = BitVec.ofInt width
      (s.x.toInt + s.y.toInt / Int.ofNat (2 ^ j)) ∧
    t.y = BitVec.ofInt width
      (s.y.toInt - s.x.toInt / Int.ofNat (2 ^ j)) ∧
    t.z = BitVec.ofInt width (s.z.toInt + epsilon.toInt)
  else
    t.x = BitVec.ofInt width
      (s.x.toInt - s.y.toInt / Int.ofNat (2 ^ j)) ∧
    t.y = BitVec.ofInt width
      (s.y.toInt + s.x.toInt / Int.ofNat (2 ^ j)) ∧
    t.z = BitVec.ofInt width (s.z.toInt - epsilon.toInt)

theorem processingElement_satisfies {width : Nat} (j : Nat)
    (epsilon : BitVec width) (s : State width) :
    StepRelation j epsilon s (processingElement j epsilon s) := by
  by_cases h : s.z.toInt < 0 <;>
    simp [StepRelation, processingElement, shifted, h]

theorem processingElement_unique {width : Nat} (j : Nat)
    (epsilon : BitVec width) (s t : State width)
    (h : StepRelation j epsilon s t) :
    t = processingElement j epsilon s := by
  cases s with
  | mk x y z =>
    cases t with
    | mk tx ty tz =>
      by_cases hz : z.toInt < 0
      all_goals
        simp only [StepRelation, hz, ite_true, ite_false] at h
        rcases h with ⟨hx, hy, he⟩
        simp only [processingElement, hz, ite_true, ite_false, shifted, hx, hy, he]

/-- The executable stage loop is structural recursion over the stored
coefficient list.  It accepts arbitrary finite lengths without a fixed
enumeration or a bound on the number of iterations. -/
def execStages {width : Nat} (j : Nat) (angles : List (BitVec width))
    (s : State width) : State width :=
  match angles with
  | [] => s
  | epsilon :: rest =>
    execStages (j + 1) rest (processingElement j epsilon s)

def stageFunctions {width : Nat} (j : Nat) (angles : List (BitVec width)) :
    List (State width → State width) :=
  match angles with
  | [] => []
  | epsilon :: rest => processingElement j epsilon :: stageFunctions (j + 1) rest

theorem stageFunctions_length {width : Nat} (j : Nat)
    (angles : List (BitVec width)) : (stageFunctions j angles).length = angles.length := by
  induction angles generalizing j with
  | nil => rfl
  | cons epsilon rest ih => simp [stageFunctions, ih]

theorem stageFunctions_fold {width : Nat} (j : Nat)
    (angles : List (BitVec width)) (s : State width) :
    (stageFunctions j angles).foldl (fun state f => f state) s =
      execStages j angles s := by
  induction angles generalizing j s with
  | nil => rfl
  | cons epsilon rest ih =>
    exact ih (j + 1) (processingElement j epsilon s)

/-- Independent small-step specification of a finite iteration history. -/
inductive IterationRelation {width : Nat} :
    Nat → List (BitVec width) → State width → State width → Prop where
  | done (j : Nat) (s : State width) : IterationRelation j [] s s
  | next {j : Nat} {epsilon : BitVec width} {rest : List (BitVec width)}
      {s middle result : State width}
      (localStep : StepRelation j epsilon s middle)
      (laterSteps : IterationRelation (j + 1) rest middle result) :
      IterationRelation j (epsilon :: rest) s result

theorem execStages_satisfies {width : Nat} (j : Nat)
    (angles : List (BitVec width)) (s : State width) :
    IterationRelation j angles s (execStages j angles s) := by
  induction angles generalizing j s with
  | nil => exact .done j s
  | cons epsilon rest ih =>
    exact .next (processingElement_satisfies j epsilon s)
      (ih (j + 1) (processingElement j epsilon s))

theorem iteration_unique {width : Nat} {j : Nat}
    {angles : List (BitVec width)} {s result : State width}
    (h : IterationRelation j angles s result) :
    result = execStages j angles s := by
  induction h with
  | done => rfl
  | @next j epsilon rest s middle result hs hr ih =>
    have hm := processingElement_unique j epsilon s middle hs
    rw [hm] at ih
    exact ih

theorem stages_exact_contract {width : Nat} (j : Nat)
    (angles : List (BitVec width)) (s result : State width) :
    IterationRelation j angles s result ↔ result = execStages j angles s := by
  constructor
  · exact iteration_unique
  · intro h
    subst result
    exact execStages_satisfies j angles s

/-- Extending an iteration prefix preserves its computed intermediate state.
This proves consistency of all finite stage prefixes, including arbitrary
large stage counts. -/
theorem execStages_append {width : Nat} (j : Nat)
    (front suffix : List (BitVec width)) (s : State width) :
    execStages j (front ++ suffix) s =
      execStages (j + front.length) suffix (execStages j front s) := by
  induction front generalizing j s with
  | nil => simp [execStages]
  | cons epsilon rest ih =>
    simp only [List.cons_append, execStages, List.length_cons]
    rw [ih]
    simp [Nat.add_comm, Nat.add_left_comm]

def outsideQuadrant (c : Config) (z : BitVec c.width) : Prop :=
  c.positiveHalfPi.toInt < z.toInt ∨ z.toInt < c.negativeHalfPi.toInt

instance (c : Config) (z : BitVec c.width) : Decidable (outsideQuadrant c z) :=
  inferInstanceAs (Decidable
    (c.positiveHalfPi.toInt < z.toInt ∨ z.toInt < c.negativeHalfPi.toInt))

/-- The comparisons use separate positive and negative resolved constants;
the correcting adder always adds or subtracts the positive constant. -/
def mappedAngle (c : Config) (z : BitVec c.width) : BitVec c.width :=
  if outsideQuadrant c z then
    if z.toInt < 0 then BitVec.ofInt c.width (z.toInt + c.positiveHalfPi.toInt)
    else BitVec.ofInt c.width (z.toInt - c.positiveHalfPi.toInt)
  else z

def initialState (c : Config) (z : BitVec c.width) : State c.width :=
  ⟨c.gain, 0, mappedAngle c z⟩

def correctedPair (c : Config) (z : BitVec c.width) (s : State c.width) :
    BitVec c.width × BitVec c.width :=
  if outsideQuadrant c z then
    if z.toInt < 0 then (s.y, negateWord s.x)
    else (negateWord s.y, s.x)
  else (s.x, s.y)

def evaluate (c : Config) (z : BitVec c.width) :
    BitVec c.width × BitVec c.width :=
  correctedPair c z (execStages 0 c.angles (initialState c z))

/-- Declarative mapping equation, independent of mappedAngle. -/
def MappingRelation (c : Config) (z mapped : BitVec c.width) : Prop :=
  mapped =
    if c.positiveHalfPi.toInt < z.toInt ∨ z.toInt < c.negativeHalfPi.toInt then
      if z.toInt < 0 then BitVec.ofInt c.width (z.toInt + c.positiveHalfPi.toInt)
      else BitVec.ofInt c.width (z.toInt - c.positiveHalfPi.toInt)
    else z

/-- Declarative final wiring equation, independent of correctedPair. -/
def CorrectionRelation (c : Config) (z : BitVec c.width) (s : State c.width)
    (output : BitVec c.width × BitVec c.width) : Prop :=
  output =
    if c.positiveHalfPi.toInt < z.toInt ∨ z.toInt < c.negativeHalfPi.toInt then
      if z.toInt < 0 then (s.y, BitVec.ofInt c.width (-s.x.toInt))
      else (BitVec.ofInt c.width (-s.y.toInt), s.x)
    else (s.x, s.y)

/-- Full arithmetic contract: a correctly mapped angle, a finite history
satisfying every signed/truncated/wrapped iteration equation, and the source
quadrant-correction wiring.  No executable entry point appears here. -/
def EvaluationContract (c : Config) (z : BitVec c.width)
    (output : BitVec c.width × BitVec c.width) : Prop :=
  ∃ mapped final,
    MappingRelation c z mapped ∧
    IterationRelation 0 c.angles ⟨c.gain, 0, mapped⟩ final ∧
    CorrectionRelation c z final output

theorem mappedAngle_satisfies (c : Config) (z : BitVec c.width) :
    MappingRelation c z (mappedAngle c z) := by
  rfl

theorem correctedPair_satisfies (c : Config) (z : BitVec c.width)
    (s : State c.width) :
    CorrectionRelation c z s (correctedPair c z s) := by
  rfl

theorem evaluate_satisfies (c : Config) (z : BitVec c.width) :
    EvaluationContract c z (evaluate c z) := by
  refine ⟨mappedAngle c z, execStages 0 c.angles (initialState c z),
    mappedAngle_satisfies c z, ?_, ?_⟩
  · exact execStages_satisfies 0 c.angles (initialState c z)
  · exact correctedPair_satisfies c z _

theorem evaluation_unique (c : Config) (z : BitVec c.width)
    (output : BitVec c.width × BitVec c.width)
    (h : EvaluationContract c z output) : output = evaluate c z := by
  rcases h with ⟨mapped, final, hm, hs, ho⟩
  have hm' : mapped = mappedAngle c z := hm
  subst mapped
  have hs' : final = execStages 0 c.angles (initialState c z) :=
    iteration_unique hs
  subst final
  exact ho

/-- Principal arithmetic theorem.  It quantifies over every finite resolved
coefficient list, every width/binary point, and every input word.  Positive
source configurations are a subset; no child-correctness assumption is used. -/
theorem evaluate_exact_contract (c : Config) (z : BitVec c.width)
    (output : BitVec c.width × BitVec c.width) :
    EvaluationContract c z output ↔ output = evaluate c z := by
  constructor
  · exact evaluation_unique c z output
  · intro h
    subst output
    exact evaluate_satisfies c z

theorem arithmetic_total (c : Config) (z : BitVec c.width) :
    ∃ output, EvaluationContract c z output :=
  ⟨evaluate c z, evaluate_satisfies c z⟩

/-- A concrete finite coefficient family witnesses every positive width and
stage count.  It witnesses satisfiable model inputs, not vendor evaluation
of transcendental constants. -/
def zeroResolvedConfig (width stages : Nat) : Config :=
  ⟨width, 0, 0, 0, 0, List.replicate stages 0⟩

theorem positive_configuration_witness (width stages : Nat)
    (hw : 0 < width) (hs : 0 < stages) :
    PositiveModel (zeroResolvedConfig width stages) ∧
    stageCount (zeroResolvedConfig width stages) = stages ∧
    EvaluationContract (zeroResolvedConfig width stages) 0
      (evaluate (zeroResolvedConfig width stages) 0) := by
  refine ⟨?_, ?_, evaluate_satisfies _ _⟩
  · simpa [PositiveModel, zeroResolvedConfig, stageCount] using And.intro hw hs
  · simp [zeroResolvedConfig, stageCount]

theorem positive_threshold_equality (c : Config)
    (horder : c.negativeHalfPi.toInt ≤ c.positiveHalfPi.toInt) :
    mappedAngle c c.positiveHalfPi = c.positiveHalfPi := by
  have h : ¬ outsideQuadrant c c.positiveHalfPi := by
    unfold outsideQuadrant
    omega
  simp [mappedAngle, h]

theorem negative_threshold_equality (c : Config)
    (horder : c.negativeHalfPi.toInt ≤ c.positiveHalfPi.toInt) :
    mappedAngle c c.negativeHalfPi = c.negativeHalfPi := by
  have h : ¬ outsideQuadrant c c.negativeHalfPi := by
    unfold outsideQuadrant
    omega
  simp [mappedAngle, h]

theorem negative_quadrant_wiring (c : Config) (z : BitVec c.width)
    (s : State c.width) (hout : outsideQuadrant c z) (hneg : z.toInt < 0) :
    correctedPair c z s = (s.y, negateWord s.x) := by
  simp [correctedPair, hout, hneg]

theorem nonnegative_quadrant_wiring (c : Config) (z : BitVec c.width)
    (s : State c.width) (hout : outsideQuadrant c z) (hneg : ¬ z.toInt < 0) :
    correctedPair c z s = (negateWord s.y, s.x) := by
  simp [correctedPair, hout, hneg]

/-- Discriminates floor shift from rounding negative values toward zero. -/
theorem negative_shift_discriminator :
    shifted (BitVec.ofInt 8 (-3)) 1 = -2 := by decide

/-- Discriminates signed wrap from saturation at the positive boundary. -/
theorem signed_wrap_discriminator :
    (BitVec.ofInt 4 8).toInt = -8 := by decide

/-- Two's-complement minimum negation wraps back to the same word. -/
theorem minimum_negation_discriminator :
    negateWord (BitVec.ofInt 4 (-8)) = BitVec.ofInt 4 (-8) := by decide

/-- Zero residual uses the nonnegative direction; updates use old x and y. -/
theorem zero_residual_discriminator :
    processingElement 0 (BitVec.ofInt 8 1)
      ⟨BitVec.ofInt 8 1, BitVec.ofInt 8 2, BitVec.ofInt 8 0⟩ =
      ⟨BitVec.ofInt 8 (-1), BitVec.ofInt 8 3, BitVec.ofInt 8 (-1)⟩ := by decide

/-- A negative residual reverses all three rotation signs. -/
theorem negative_residual_discriminator :
    processingElement 0 (BitVec.ofInt 8 1)
      ⟨BitVec.ofInt 8 1, BitVec.ofInt 8 2, BitVec.ofInt 8 (-1)⟩ =
      ⟨BitVec.ofInt 8 3, BitVec.ofInt 8 1, BitVec.ofInt 8 0⟩ := by decide

end Casper.Blocks.FineDelayFstopProgCordic.Arithmetic
