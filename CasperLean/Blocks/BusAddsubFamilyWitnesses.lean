import CasperLean.Blocks.BusAddsubFamilyConfigProofs
import CasperLean.Blocks.BusAddsubFamilyComposition

/-!
Productive source-order witnesses for each positive input width through flintmax. The width,
both latencies and all interface flags remain parameters. Constant physical
input words one yield the nonzero result two, with no assumed arithmetic or
output-correctness premise. Ghost identities additionally identify each source
clock despite the deliberately equal payloads.
-/
namespace Casper.BusAddsubFamily

/-- Input width is every positive natural, expressed as `w+1`; the extra output
bit preserves the nonzero addition witness even at one-bit inputs. -/
def widthProductiveParams (w lat pipe : Nat) (misc async pipelined : Bool) : Params :=
  { nBitsA := scalar (w + 1), binPtA := scalar 0, typeA := scalar 0,
    nBitsB := scalar (w + 1), binPtB := scalar 0, typeB := scalar 0,
    nBitsOut := scalar (w + 2), binPtOut := scalar 0, typeOut := scalar 0,
    overflow := scalar 0, complex := false, misc := misc, async := async,
    latency := lat, pipelineEnabled := pipelined, pipelineLatency := pipe }

def widthProductiveConfig (w lat pipe : Nat) (misc async pipelined : Bool) : Config :=
  { aFields := [⟨w + 1, 0, 0⟩], bFields := [⟨w + 1, 0, 0⟩],
    lanes := [⟨0, 0, ⟨w + 1, 0, 0⟩, ⟨w + 1, 0, 0⟩,
      ⟨w + 2, 0, 0⟩, false, false, 0⟩],
    latency := lat, pipeline := if pipelined then pipe else 0,
    misc := misc, async := async, floatingPoint := false,
    fractionWidth := 24, implementation := "fabric core", complex := false,
    pipelineEnabled := pipelined }

/-- Successful source resolution for positive width through flintmax, every natural
latency, and every choice of the three independent interface controls. -/
theorem width_productive_configuration (w lat pipe : Nat) (misc async pipelined : Bool)
    (bound : w + 1 ≤ 2^53) :
    resolveConfig (widthProductiveParams w lat pipe misc async pipelined) =
      .generated (widthProductiveConfig w lat pipe misc async pipelined) := by
  have hl : ¬ ((lat : Int) < 0) := by omega
  have hp : ¬ ((pipe : Int) < 0) := by omega
  have hi0 : (w : Int) + 1 ≠ 0 := by omega
  have hi : ¬ ((w : Int) + 1 ≤ 0) := by omega
  have hib : ¬ ((w : Int) + 1 < 0) := by omega
  have ho : ¬ ((w : Int) + 2 ≤ 0) := by omega
  have hob : ¬ ((w : Int) + 2 < 0) := by omega
  have hibeq : (((w : Int) + 1) == 0) = false := by
    have hn : ¬ ((((w : Int) + 1) == 0) = true) := by simpa using hi0
    cases he : (((w : Int) + 1) == 0) <;> simp_all
  have honat : ((w : Int) + 2).toNat = w + 2 := by
    rw [show (w : Int) + 2 = ((w + 2 : Nat) : Int) by omega]
    rfl
  cases pipelined <;>
    simp [resolveConfig, widthProductiveParams, widthProductiveConfig, floatSetup,
      prepare, draw, placeholder, setupError, selectorError, modeError, checkOffsets,
      scalar, aLengths, bLengths, outLengths, maximum, componentCount,
      lengthConflict, normalize, expandParameter, generate, childFields,
      childFieldsAux, makeLanes, selectSwitches, Except.pure, Except.bind,
      Except.map, pure, bind, hl, hp, hi, hib, ho, hob, hibeq, honat, Nat.not_lt.mpr bound]

/-- Word one is physically representable for each positive input width through flintmax. -/
theorem width_one_bound (w : Nat) : 1 < pow2 (w + 1) := by
  exact Nat.one_lt_two_pow' w

/-- The one-bit wider output always represents the nonzero answer two. -/
theorem width_two_bound (w : Nat) : 2 < pow2 (w + 2) := by
  have h := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (by omega : 1 < w + 2)
  simpa [pow2] using h

theorem width_decode_one (w : Nat) : decodeFixed ⟨w + 1, false, 0⟩ 1 = 1 := by
  have hm : 1 % pow2 (w + 1) = 1 := Nat.mod_eq_of_lt (width_one_bound w)
  simp [decodeFixed, unsignedWord, hm]

def widthProductiveLane (w : Nat) : FixedLane :=
  ⟨⟨w + 1, false, 0⟩, ⟨w + 1, false, 0⟩, ⟨w + 2, false, 0⟩,
    false, .truncate, .wrap⟩

/-- Concrete nonzero arithmetic at every positive size. Width bounds establish
that neither the operand interpretation nor the output encoding wraps. -/
theorem width_fixed_one_plus_one (w : Nat) :
    fixedEval (widthProductiveLane w) 1 1 = some 2 := by
  have hn : scaledNumerator (widthProductiveLane w) 1 1 = 2 := by
    simp [scaledNumerator, commonBp, exactNumerator, alignedA, alignedB,
      widthProductiveLane, width_decode_one, pow2]
  have hd : scaleDenominator (widthProductiveLane w) = 1 := rfl
  have hb := width_two_bound w
  have hm : (2 : Int) % (pow2 (w + 2) : Int) = 2 :=
    Int.emod_eq_of_lt (by decide) (by omega)
  unfold fixedEval
  rw [hn, hd]
  change some (wrapWord (w + 2) 2) = some 2
  simp [wrapWord, hm]

/-- The entire combinational bus path preserves this nonzero result, including
input Slice decoding and output MSB-first packing. -/
theorem width_productive_bus (w lat pipe : Nat) (misc async pipelined : Bool) :
    evalBus (compileCircuit (widthProductiveConfig w lat pipe misc async pipelined))
      (some 1, some 1) = some 2 := by
  have hi : 1 % 2 ^ (w + 1) = 1 := Nat.mod_eq_of_lt (width_one_bound w)
  have ho : 2 % 2 ^ (w + 2) = 2 := Nat.mod_eq_of_lt (width_two_bound w)
  have hsum := width_fixed_one_plus_one w
  simp only [widthProductiveLane] at hsum
  simp [evalBus, compileCircuit, widthProductiveConfig, evalLane, fieldWord,
    laneArithmetic, fixedFormat, arithmeticEval, Circuit.outWidths, arithmeticWidth,
    Packing.width, Packing.collect, Packing.pack, hi, ho, hsum]

/-- Present physical inputs, continuously admitted. Misc carries clock labels
so the independent sideband can be distinguished from the constant payload. -/
def productiveOneInputs : Inputs :=
  { a := fun _ => some 1,
    b := fun _ => some 1,
    misc := fun t => some t,
    enable := fun _ => true }

theorem width_productive_inputs (w t : Nat) :
    productiveOneInputs.a t = some 1 ∧ productiveOneInputs.b t = some 1 ∧
      1 < 2 ^ (w + 1) := ⟨rfl, rfl, width_one_bound w⟩

theorem width_productive_enable (w lat pipe : Nat) (misc async pipelined : Bool) :
    circuitEnable (compileCircuit (widthProductiveConfig w lat pipe misc async pipelined))
      productiveOneInputs = fun _ => true := by
  cases async <;> rfl

theorem width_productive_nonempty (w lat pipe : Nat) (misc async pipelined : Bool) :
    (compileCircuit (widthProductiveConfig w lat pipe misc async pipelined)).lanes ≠ [] := by
  simp [compileCircuit, widthProductiveConfig]

/-- Every source clock produces the present, nonzero word two after the actual
source latency L+2P. P is the effective latency, zero when pipelines are disabled. -/
theorem width_productive_delivery (w lat pipe s : Nat) (misc async pipelined : Bool) :
    (runCircuit (compileCircuit (widthProductiveConfig w lat pipe misc async pipelined))
      productiveOneInputs (s + (lat + 2 * (if pipelined then pipe else 0)))).data = some 2 := by
  have h := runCircuit_continuous_delivery
    (compileCircuit (widthProductiveConfig w lat pipe misc async pipelined))
    productiveOneInputs s (width_productive_nonempty w lat pipe misc async pipelined)
    (width_productive_enable w lat pipe misc async pipelined)
  exact h.trans (width_productive_bus w lat pipe misc async pipelined)

/-- Repeated equal payloads do not make the identity witness vacuous: the ghost
at each delivery time identifies that exact source clock. -/
theorem width_productive_origin (w lat pipe s : Nat) (misc async pipelined : Bool) :
    dataOrigin (compileCircuit (widthProductiveConfig w lat pipe misc async pipelined))
      productiveOneInputs (s + (lat + 2 * (if pipelined then pipe else 0))) = some s := by
  exact (aligned_delivery _ _ s (width_productive_nonempty w lat pipe misc async pipelined)
    (by rw [width_productive_enable])).1

/-- A single theorem jointly exposes genuine generation, nonzero output and
exact source identity for every positive width and every latency/control choice. -/
theorem every_positive_width_productive (w lat pipe s : Nat) (misc async pipelined : Bool)
    (bound : w + 1 ≤ 2^53) :
    resolveConfig (widthProductiveParams w lat pipe misc async pipelined) =
        .generated (widthProductiveConfig w lat pipe misc async pipelined) ∧
      (runCircuit (compileCircuit (widthProductiveConfig w lat pipe misc async pipelined))
        productiveOneInputs (s + (lat + 2 * (if pipelined then pipe else 0)))).data = some 2 ∧
      dataOrigin (compileCircuit (widthProductiveConfig w lat pipe misc async pipelined))
        productiveOneInputs (s + (lat + 2 * (if pipelined then pipe else 0))) = some s :=
  ⟨width_productive_configuration w lat pipe misc async pipelined bound,
    width_productive_delivery w lat pipe s misc async pipelined,
    width_productive_origin w lat pipe s misc async pipelined⟩

end Casper.BusAddsubFamily
