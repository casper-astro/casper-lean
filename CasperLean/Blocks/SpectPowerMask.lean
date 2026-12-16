import CasperLean.Blocks.SpectPowerStructure

/-! Evaluated mask arguments. Integer-valued floats carry their exact stored value.
For integer classes the conversion to double happens *before* arithmetic.
Non-integral floats, nonfinite floats and failures of the initial scalar/real
class check have no integer result. The lane count bypasses mask_integer. -/
namespace Casper.SpectPower
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-- Integer to binary64, nearest with ties to even. The step is one until the
53-bit significand fills. Overflow is reported separately by finiteDouble. -/
def roundMagnitude (n : Nat) : Nat :=
  if n ≤ 2^53 then n else
    let step := 2 ^ (n.log2 - 52)
    let q := n / step
    let twice := 2 * (n % step)
    if twice < step ∨ (twice = step ∧ q % 2 = 0) then q * step else (q + 1) * step

def asDouble (z : Int) : Int :=
  let r := (roundMagnitude z.natAbs : Int)
  if z < 0 then -r else r

def finiteDouble (n : Nat) : Option Nat :=
  let r := roundMagnitude n
  if r < 2^1024 then some r else none

theorem double_exact (z : Int) (h : z.natAbs ≤ 2^53) : asDouble z = z := by
  simp [asDouble, roundMagnitude, h]
  split <;> omega

theorem double_ties :
    asDouble 9007199254740993 = 9007199254740992 ∧
    asDouble (-9007199254740995) = -9007199254740996 ∧
    asDouble 18446744073709551615 = 18446744073709551616 := by decide

inductive MaskValue where
  | logical (b : Bool)
  | integer (value : Int)
  | floatingInteger (stored : Int)
  | fractional | nonfinite | complex | nonscalar | nonnumeric

def maskInteger : MaskValue → Option Int
  | .logical b => some (if b then 1 else 0)
  | .integer z => some (asDouble z)
  | .floatingInteger z => some z
  | _ => none

theorem mask_integer_classes (z : Int) (b : Bool) :
    maskInteger (.integer z) = some (asDouble z) ∧
    maskInteger (.floatingInteger z) = some z ∧
    maskInteger (.logical b) = some (if b then 1 else 0) ∧
    maskInteger .fractional = none ∧ maskInteger .nonfinite = none ∧
    maskInteger .complex = none ∧ maskInteger .nonscalar = none ∧
    maskInteger .nonnumeric = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive ModeValue where
  | chars (s : String)
  | scalarString (s : String)
  | scalarCell (chars : String)
  | nontext
  | nonscalarComparison

/-- None means the first strcmp cannot be used as a scalar operand of &&. -/
def comparisonText : ModeValue → Option String
  | .chars s | .scalarString s | .scalarCell s => some s
  | .nontext => some ""
  | .nonscalarComparison => none

inductive MaskError where
  | width | comparison | dspLimit | add | mult
  deriving DecidableEq

def positiveWidth (v : MaskValue) : Except MaskError Int :=
  match maskInteger v with
  | some w => if 0 < w then .ok w else .error .width
  | none => .error .width

def checkedLatency (v : MaskValue) (e : MaskError) : Except MaskError Int :=
  match maskInteger v with
  | some d => if d < 0 then .error e else .ok d
  | none => .error e

/-- Independent entry to power_dsp48e.m. -/
def dspConstructor (width : MaskValue) : Except MaskError Int := do
  let w ← positiveWidth width
  if w > 18 then throw .dspLimit
  return w

/-- Independent entry to power_behav.m, with arguments in its call order. -/
def behavioralConstructor (width add mult : MaskValue) : Except MaskError (Int × Int × Int) := do
  let w ← positiveWidth width
  let a ← checkedLatency add .add
  let m ← checkedLatency mult .mult
  return (w, a, m)

/-- Dead arguments are never evaluated by the constructor and have no
integer representation requirement. We put zeros in their unused fields. -/
def evaluatedParent (width add mult : MaskValue) (mode : ModeValue) (n : Int) :
    Except MaskError Parameters := do
  let w ← positiveWidth width
  let some s := comparisonText mode | throw .comparison
  if s = "dsp48e" ∧ w > 18 then throw .dspLimit
  if s = "behavioral" then
    let a ← checkedLatency add .add
    let m ← checkedLatency mult .mult
    return ⟨w, a, m, s, n⟩
  return ⟨w, 0, 0, s, n⟩

theorem scalar_cell_strcmp (w a m : MaskValue) (s : String) (n : Int) :
    comparisonText (.chars s) = some s ∧ comparisonText (.scalarCell s) = some s ∧
    comparisonText (.scalarString s) = some s ∧ comparisonText .nontext = some "" ∧
    comparisonText .nonscalarComparison = none ∧
    evaluatedParent w a m (.scalarCell s) n = evaluatedParent w a m (.chars s) n ∧
    evaluatedParent w a m (.scalarString s) n = evaluatedParent w a m (.chars s) n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem evaluated_width_first (v a m : MaskValue) (mode : ModeValue) (n : Int)
    (h : positiveWidth v = .error .width) :
    evaluatedParent v a m mode n = .error .width ∧
    dspConstructor v = .error .width ∧ behavioralConstructor v a m = .error .width := by
  simp [evaluatedParent, dspConstructor, behavioralConstructor, h]; exact ⟨rfl, rfl, rfl⟩

theorem dsp_parent_and_child (v a m : MaskValue) (w n : Int) (s : ModeValue)
    (hw : positiveWidth v = .ok w) (hs : comparisonText s = some "dsp48e") :
    evaluatedParent v a m s n =
      (if w > 18 then .error .dspLimit else .ok ⟨w, 0, 0, "dsp48e", n⟩) ∧
    dspConstructor v = (if w > 18 then .error .dspLimit else .ok w) := by
  unfold evaluatedParent dspConstructor
  rw [hw]
  simp [hs, Except.bind, Bind.bind]
  split <;> exact ⟨rfl, rfl⟩

theorem behavioral_parent_and_child (v a m : MaskValue) (w n : Int) (s : ModeValue)
    (hw : positiveWidth v = .ok w) (hs : comparisonText s = some "behavioral") :
    evaluatedParent v a m s n =
      (behavioralConstructor v a m).map
        (fun (b, x, y) => ⟨b, x, y, "behavioral", n⟩) := by
  unfold evaluatedParent behavioralConstructor
  rw [hw]
  cases ha : checkedLatency a .add <;> cases hm : checkedLatency m .mult <;>
    simp [hs, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

theorem checked_latency_order (v a m : MaskValue) (w : Int) (hw : positiveWidth v = .ok w) :
    behavioralConstructor v a m =
      match maskInteger a, maskInteger m with
      | some x, some y =>
          if x < 0 then .error .add else if y < 0 then .error .mult else .ok (w, x, y)
      | some x, none => if x < 0 then .error .add else .error .mult
      | none, _ => .error .add := by
  cases ha : maskInteger a <;> cases hm : maskInteger m <;>
    simp [behavioralConstructor, hw, checkedLatency, ha, hm, Bind.bind, Except.bind,
      Pure.pure, Except.pure] <;> (repeat' split at *) <;> simp_all

theorem behavioral_constructor_exact (v a m : MaskValue) (w x y : Int) :
    behavioralConstructor v a m = .ok (w, x, y) ↔
      maskInteger v = some w ∧ 0 < w ∧ maskInteger a = some x ∧ 0 ≤ x ∧
      maskInteger m = some y ∧ 0 ≤ y := by
  cases hv : maskInteger v <;> cases ha : maskInteger a <;> cases hm : maskInteger m <;>
    simp [behavioralConstructor, positiveWidth, checkedLatency, hv, ha, hm, Bind.bind,
      Except.bind, Pure.pure, Except.pure] <;>
    (repeat' split at *) <;> simp_all <;> omega

theorem dsp_constructor_exact (v : MaskValue) (w : Int) :
    dspConstructor v = .ok w ↔ maskInteger v = some w ∧ 0 < w ∧ w ≤ 18 := by
  cases hv : maskInteger v <;>
    simp [dspConstructor, positiveWidth, hv, Bind.bind, Except.bind, Pure.pure,
      Except.pure, throw] <;>
    (repeat' split at *) <;> simp_all <;> omega

theorem typed_parent_supported (v a m : MaskValue) (mode : ModeValue) (n : Int)
    (p : Parameters) (h : evaluatedParent v a m mode n = .ok p) :
    resolveConfig p = .ok (generatedConfig p) ∧ p.nInputs = n ∧
      maskInteger v = some p.bitwidth ∧ comparisonText mode = some p.mode := by
  rw [resolveConfig_complete]
  cases hv : maskInteger v with
  | none => simp [evaluatedParent, positiveWidth, hv, Bind.bind, Except.bind] at h
  | some w =>
    by_cases hw : 0 < w
    · cases hs : comparisonText mode with
      | none => simp [evaluatedParent, positiveWidth, hv, hw, hs, Bind.bind, Except.bind] at h
      | some s =>
        by_cases hb : s = "behavioral"
        · subst s
          rw [behavioral_parent_and_child v a m w n mode (by simp [positiveWidth, hv, hw]) hs] at h
          cases hc : behavioralConstructor v a m with
          | error e => rw [hc] at h; contradiction
          | ok triple =>
            obtain ⟨b,x,y⟩ := triple
            have hargs := (behavioral_constructor_exact v a m b x y).mp hc
            rw [hc] at h
            cases h
            simp [Supported, hargs.2.1, hargs.2.2.2.1, hargs.2.2.2.2.2, Option.some.inj (hv.symm.trans hargs.1)]
        · by_cases hd : s = "dsp48e" ∧ w > 18
          · simp [evaluatedParent, positiveWidth, hv, hw, hs, hd, Bind.bind, Except.bind] at h
          · simp [evaluatedParent, positiveWidth, hv, hw, hs, hd, hb, Bind.bind, Except.bind,
              Pure.pure, Except.pure] at h
            subst p
            simp [Supported, hw, hb]
            intro he
            exact Int.le_of_not_gt (fun hu => hd ⟨he, hu⟩)
    · simp [evaluatedParent, positiveWidth, hv, hw, Bind.bind, Except.bind] at h

/-- Rounded MATLAB operands. None denotes overflow to infinity, not a
constructor validation error. Child delay parameters stay separate. -/
structure BehavioralRequest where
  componentPoint : Option Nat
  outputWidth : Option Nat
  outputPoint : Option Nat
  syncDelay : Option Nat
  deriving DecidableEq

def behavioralRequest (w a m : Nat) : BehavioralRequest :=
  let bp := finiteDouble (w - 1)
  ⟨bp, finiteDouble (w * 2), bp.bind (fun b => finiteDouble (2 * b)), finiteDouble (a + m)⟩

theorem rounded_parameters (w a m : Nat) :
    (behavioralRequest w a m).componentPoint = finiteDouble (w - 1) ∧
    (behavioralRequest w a m).outputWidth = finiteDouble (w * 2) ∧
    (behavioralRequest w a m).outputPoint =
      (finiteDouble (w - 1)).bind (fun b => finiteDouble (2 * b)) ∧
    (behavioralRequest w a m).syncDelay = finiteDouble (a + m) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem finite_small (n : Nat) (hn : n ≤ 2^53) : finiteDouble n = some n := by
  have h : n < 2^1024 := Nat.lt_of_le_of_lt hn (by decide)
  simp [finiteDouble, roundMagnitude, hn, h]

theorem exact_parameters (w a m : Nat) (hw : w ≤ 2^52) (hd : a + m ≤ 2^53) :
    behavioralRequest w a m =
      ⟨some (w - 1), some (2 * w), some (2 * (w - 1)), some (a + m)⟩ := by
  unfold behavioralRequest
  rw [finite_small _ (show w - 1 ≤ 2^53 by omega),
    finite_small _ (show w * 2 ≤ 2^53 by omega), finite_small _ hd]
  simp [finite_small _ (show 2 * (w - 1) ≤ 2^53 by omega), Nat.mul_comm w]

/-- Power-of-two scaling in the DSP child stays exact throughout its legal range. -/
theorem dsp_parameters_exact (w : Nat) (hu : w ≤ 18) :
    finiteDouble (2 * w) = some (2 * w) ∧
    (finiteDouble (w - 1)).bind (fun b => finiteDouble (2 * b)) = some (2 * (w - 1)) := by
  rw [finite_small (w - 1) (by omega)]
  exact ⟨finite_small _ (by omega), finite_small (2 * (w - 1)) (by omega)⟩

theorem sync_rounding_boundary :
    (behavioralRequest 18 9007199254740992 1).syncDelay = some 9007199254740992 := by decide

theorem invalid_mode_comparison (v a m : MaskValue) (w n : Int)
    (h : positiveWidth v = .ok w) :
    evaluatedParent v a m .nonscalarComparison n = .error .comparison := by
  unfold evaluatedParent
  rw [h]
  rfl

theorem unknown_mode_typed (v a m : MaskValue) (mode : ModeValue) (w n : Int)
    (s : String) (hw : positiveWidth v = .ok w) (hs : comparisonText mode = some s)
    (hd : s ≠ "dsp48e") (hb : s ≠ "behavioral") :
    evaluatedParent v a m mode n = .ok ⟨w, 0, 0, s, n⟩ := by
  simp [evaluatedParent, hw, hs, hd, hb, Bind.bind, Except.bind]; rfl

/-- The unvalidated colon bounds use the class of n_inputs. Unsigned
subtraction saturates at zero. Represented integer counts assume exactly
enumerable loop indices and names. -/
inductive LaneCount where
  | signedOrDouble (n : Int)
  | unsigned (n : Nat)

def portCount : LaneCount → Nat
  | .signedOrDouble n => ((n - 1) + 1).toNat
  | .unsigned n => (n - 1) + 1

def childIterations : LaneCount → Nat
  | .signedOrDouble n => n.toNat
  | .unsigned n => n

theorem count_partition (n : LaneCount) :
    (portCount n = childIterations n ∧ n ≠ .unsigned 0) ∨
    (n = .unsigned 0 ∧ portCount n = 1 ∧ childIterations n = 0) := by
  cases n with
  | signedOrDouble n => simp [portCount, childIterations]
  | unsigned n => cases n <;> simp [portCount, childIterations]

end Casper.SpectPower
