import CasperLean.Blocks.BusMaddsubConfig

/-! Executable full-precision Mult, user-defined AddSub conversion, and bus
packing for the resolved bus_maddsub graph. The public arithmetic expression
uses the accepted mathematical quantizer specification and raw bit slices; it
does not call the multiply/add/pack nodes being verified. -/
namespace Casper.BusMaddsub

open Casper.CmultFamily

abbrev Word := Casper.BusMultFamily.Word
abbrev EvalError := Casper.BusMultFamily.EvalError

def decodeField (field : Casper.BusMultFamily.Field) (bits : Nat) : Int :=
  Casper.BusMultFamily.decodeFixed (field.arith == 1) field.width bits

def productPoint (lane : Lane) : Int := lane.fieldA.point + lane.fieldB.point

def sumPoint (lane : Lane) : Int := max (productPoint lane) lane.fieldC.point

def multiplyNode (lane : Lane) (a b : Nat) : Int :=
  decodeField lane.fieldA a * decodeField lane.fieldB b

def addNode (lane : Lane) (subtract : Bool) (product : Int) (c : Nat) :
    Except ArithmeticError Nat :=
  let point := sumPoint lane
  let left := product * (2 : Int) ^ (point - productPoint lane).toNat
  let right := decodeField lane.fieldC c * (2 : Int) ^ (point - lane.fieldC.point).toNat
  Casper.BusMultFamily.convertScalar lane.signedOut lane.quant lane.overflow
    lane.widthOut point lane.pointOut (if subtract then left - right else left + right)

/-- Independent exact fixed-point formula. Products retain their entire integer
value; binary-point alignment is exact. Only the final specified conversion can
round, truncate, wrap, saturate, or report an overflow error. -/
def arithmeticSpec (lane : Lane) (subtract : Bool) (a b c : Nat) :
    Except ArithmeticError Nat :=
  let aValue := Casper.BusMultFamily.decodeFixed (lane.fieldA.arith == 1) lane.fieldA.width a
  let bValue := Casper.BusMultFamily.decodeFixed (lane.fieldB.arith == 1) lane.fieldB.width b
  let cValue := Casper.BusMultFamily.decodeFixed (lane.fieldC.arith == 1) lane.fieldC.width c
  let common := max (lane.fieldA.point + lane.fieldB.point) lane.fieldC.point
  let abScaled := (aValue * bValue) *
    (2 : Int) ^ (common - (lane.fieldA.point + lane.fieldB.point)).toNat
  let cScaled := cValue * (2 : Int) ^ (common - lane.fieldC.point).toNat
  Casper.BusMultFamily.convertScalarSpec lane.signedOut lane.quant lane.overflow
    lane.widthOut common lane.pointOut
    (if subtract then abScaled + -cScaled else cScaled + abScaled)

theorem arithmetic_composition (lane : Lane) (subtract : Bool) (a b c : Nat) :
    addNode lane subtract (multiplyNode lane a b) c =
      arithmeticSpec lane subtract a b c := by
  simp only [addNode, multiplyNode, arithmeticSpec, decodeField, sumPoint,
    productPoint, Casper.BusMultFamily.convertScalar_eq_spec]
  cases subtract <;> simp [Int.sub_eq_add_neg, Int.add_comm]

theorem arithmetic_output_width (lane : Lane) (subtract : Bool) (product : Int)
    (c bits : Nat) (h : addNode lane subtract product c = .ok bits) :
    bits < 2 ^ lane.widthOut := by
  exact Casper.BusMultFamily.convertScalar_output_bounded _ _ _ _ _ _ _ _ h

theorem full_signed_product_headroom (lane : Lane) (a b : Nat)
    (ha : lane.fieldA.arith = 1) (hb : lane.fieldB.arith = 1)
    (wa : 0 < lane.fieldA.width) (wb : 0 < lane.fieldB.width) :
    signedLower (lane.fieldA.width + lane.fieldB.width) ≤ multiplyNode lane a b ∧
      multiplyNode lane a b ≤ signedUpper (lane.fieldA.width + lane.fieldB.width) := by
  simpa [multiplyNode, decodeField, Casper.BusMultFamily.decodeFixed, ha, hb,
    fixedMul] using fixedMul_headroom lane.fieldA.width lane.fieldB.width a b wa wb

theorem arithmetic_zero_productive (lane : Lane) (subtract : Bool)
    (width : 0 < lane.widthOut) :
    addNode lane subtract (multiplyNode lane 0 0) 0 = .ok 0 := by
  have decodeZero (f : Casper.BusMultFamily.Field) : decodeField f 0 = 0 := by
    simp [decodeField, Casper.BusMultFamily.decodeFixed, signedDecode]
  simp only [addNode, multiplyNode, decodeZero, Int.zero_mul, Int.zero_add,
    Int.sub_zero, ite_self]
  exact Casper.BusMultFamily.convertScalar_zero _ _ _ _ width _ _

def extract (bus : String) (lane : Nat) (field : Casper.BusMultFamily.Field)
    (word : Word) : Except EvalError Nat :=
  Casper.BusMultFamily.optionResult (Casper.BusMultFamily.slice field word)
    (.inputTooNarrow bus lane (field.offset + field.width) word.width)

def multiplyLane (lane : Lane) (words : Word × Word) : Except EvalError Int := do
  let a ← extract "a" lane.index lane.fieldA words.1
  let b ← extract "b" lane.index lane.fieldB words.2
  pure (multiplyNode lane a b)

def addLane (lane : Lane) (subtract : Bool) (product : Except EvalError Int)
    (word : Word) : Except EvalError Nat := do
  let p ← product
  let c ← extract "c" lane.index lane.fieldC word
  Casper.BusMultFamily.liftArithmetic lane.index (addNode lane subtract p c)

def replicateAB (r : Resolved) (input : Word × Word) : Word × Word :=
  (Casper.BusMultFamily.replicateWord r.replicationA input.1,
   Casper.BusMultFamily.replicateWord r.replicationB input.2)

def replicateC (r : Resolved) (input : Word) : Word :=
  Casper.BusMultFamily.replicateWord r.replicationC input

def multiplyFrame (r : Resolved) (input : Word × Word) : List (Except EvalError Int) :=
  r.lanes.map fun lane => multiplyLane lane input

def addFrame (r : Resolved) (products : List (Except EvalError Int)) (c : Word) :
    List (Except EvalError Nat) :=
  (r.lanes.zip products).map fun pair => addLane pair.1 r.subtract pair.2 c

def collectWords : List (Lane × Except EvalError Nat) → Except EvalError (List Word)
  | [] => .ok []
  | (lane, result) :: rest => do
      let bits ← result
      let words ← collectWords rest
      pure (⟨lane.widthOut, bits⟩ :: words)

def packFrame (r : Resolved) (values : List (Except EvalError Nat)) : Except EvalError Word := do
  let words ← collectWords (r.lanes.zip values)
  pure (Casper.BusMultFamily.packWords words)

def extractSpec (bus : String) (lane : Nat) (copies : Nat)
    (field : Casper.BusMultFamily.Field) (word : Word) : Except EvalError Nat :=
  Casper.BusMultFamily.optionResult (Casper.BusMultFamily.fieldSpec copies field word)
    (.inputTooNarrow bus lane (field.offset + field.width) (copies * word.width))

theorem extract_replication (bus : String) (lane copies : Nat)
    (field : Casper.BusMultFamily.Field) (word : Word) :
    extract bus lane field (Casper.BusMultFamily.replicateWord copies word) =
      extractSpec bus lane copies field word := by
  simp only [extract, extractSpec, Casper.BusMultFamily.replicateWord_contract,
    Casper.BusMultFamily.slice, Casper.BusMultFamily.fieldSpec]

def laneSpec (r : Resolved) (lane : Lane) (a b c : Word) : Except EvalError Nat := do
  let av ← extractSpec "a" lane.index r.replicationA lane.fieldA a
  let bv ← extractSpec "b" lane.index r.replicationB lane.fieldB b
  let cv ← extractSpec "c" lane.index r.replicationC lane.fieldC c
  Casper.BusMultFamily.liftArithmetic lane.index (arithmeticSpec lane r.subtract av bv cv)

def busSpec (r : Resolved) (a b c : Word) : Except EvalError Word := do
  let words ← collectWords (r.lanes.map fun lane => (lane, laneSpec r lane a b c))
  pure (Casper.BusMultFamily.packWordsSpec words)

theorem lane_composition (r : Resolved) (lane : Lane) (a b c : Word) :
    addLane lane r.subtract (multiplyLane lane (replicateAB r (a, b))) (replicateC r c) =
      laneSpec r lane a b c := by
  simp only [addLane, multiplyLane, replicateAB, replicateC, extract_replication,
    laneSpec]
  cases ha : extractSpec "a" lane.index r.replicationA lane.fieldA a <;>
    cases hb : extractSpec "b" lane.index r.replicationB lane.fieldB b <;>
    cases hc : extractSpec "c" lane.index r.replicationC lane.fieldC c <;>
    simp [ha, hb, hc, arithmetic_composition]

theorem zip_map (lanes : List Lane) (f : Lane → α) :
    lanes.zip (lanes.map f) = lanes.map (fun lane => (lane, f lane)) := by
  induction lanes with
  | nil => rfl
  | cons lane lanes ih => simp [ih]

theorem frame_composition (r : Resolved) (a b c : Word) :
    packFrame r (addFrame r (multiplyFrame r (replicateAB r (a, b))) (replicateC r c)) =
      busSpec r a b c := by
  simp only [multiplyFrame, addFrame, zip_map, List.map_map, Function.comp_def]
  simp only [lane_composition]
  simp only [packFrame, zip_map, busSpec,
    show Casper.BusMultFamily.packWords = Casper.BusMultFamily.packWordsSpec from
      funext Casper.BusMultFamily.packWords_contract]

theorem multiply_shape (r : Resolved) (words : Word × Word) :
    (multiplyFrame r words).length = r.lanes.length := by simp [multiplyFrame]

theorem add_shape (r : Resolved) (products : List (Except EvalError Int)) (c : Word)
    (shape : products.length = r.lanes.length) :
    (addFrame r products c).length = r.lanes.length := by simp [addFrame, shape]

theorem collect_width (pairs : List (Lane × Except EvalError Nat)) (words : List Word)
    (h : collectWords pairs = .ok words) :
    words.map Casper.BusMultFamily.Word.width = pairs.map (fun pair => pair.1.widthOut) := by
  induction pairs generalizing words with
  | nil => simp [collectWords] at h; cases h; rfl
  | cons pair rest ih =>
      rcases pair with ⟨lane, result⟩
      cases result with
      | error e => simp [collectWords] at h
      | ok bits =>
          cases hr : collectWords rest with
          | error e => simp [collectWords, hr] at h
          | ok ws =>
              simp [collectWords, hr] at h
              cases h
              simp [ih ws hr]

theorem pack_width_and_bound (r : Resolved) (values : List (Except EvalError Nat))
    (word : Word) (shape : values.length = r.lanes.length)
    (h : packFrame r values = .ok word) :
    word.width = (r.lanes.map Lane.widthOut).sum ∧ word.bits < 2 ^ word.width := by
  cases hc : collectWords (r.lanes.zip values) with
  | error e => simp [packFrame, hc] at h
  | ok words =>
      simp [packFrame, hc] at h
      cases h
      constructor
      · rw [Casper.BusMultFamily.packWords_width, collect_width _ words hc]
        have hz : (r.lanes.zip values).map (fun pair => pair.1.widthOut) =
            r.lanes.map Lane.widthOut := by
          have mapFst := List.map_fst_zip (show r.lanes.length ≤ values.length by omega)
          simpa only [List.map_map, Function.comp_def] using congrArg
            (List.map Lane.widthOut) mapFst
        rw [hz]
      · exact Casper.BusMultFamily.packWords_bounded words

end Casper.BusMaddsub
