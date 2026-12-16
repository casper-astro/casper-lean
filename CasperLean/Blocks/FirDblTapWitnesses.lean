/-
  Useful-operation witnesses and distinguishing executable traces for the
  complete fir_dbl_tap model. These are kernel-reduced Lean executions, not
  MATLAB, vendor, HDL, or silicon simulation claims.
-/
import CasperLean.Blocks.FirDblTapStructure
import CasperLean.Blocks.FirDblTapArithmeticBounds

namespace Casper.FirDblTap

def arithmeticPort : PairLane → Port | .real => .real | .imag => .imag
def forwardedPort : Lane → Port
  | .a => .a_out | .b => .b_out | .c => .c_out | .d => .d_out

theorem arithmetic_port_circuit (cfg : Config) (p : PairLane) :
    circuit cfg (arithmeticPort p) = pairExpr cfg p := by cases p <;> rfl

theorem forwarded_port_circuit (cfg : Config) (lane : Lane) :
    circuit cfg (forwardedPort lane) = .pipe 1 (.input lane) := by cases lane <;> rfl

/-- A present input on every clock is a legal modeled history for every mode. -/
def presentHistory (word : Word) : Inputs := fun _ _ => some word

/-- Unconditional useful-operation witness for every resolved configuration and
    every input clock, including zero latencies and all arithmetic choices. -/
theorem circuit_productive_history (cfg : Config) (p : PairLane) (n : Nat) (word : Word) :
    ∃ tok, execute cfg (presentHistory word) (arithmeticPort p)
      (n + totalLatency cfg) = some tok ∧
      tok.origins = [⟨pairLeft p, n⟩, ⟨pairRight p, n⟩] := by
  refine ⟨⟨mulSpec (multPrecision cfg.resolution p) (coeff cfg)
    (addSpec (cfg.resolution.subtract p) (addPrecision cfg.resolution p) word word),
    [⟨pairLeft p, n⟩, ⟨pairRight p, n⟩]⟩, ?_, rfl⟩
  unfold execute
  rw [arithmetic_port_circuit]
  exact productive_pair cfg (presentHistory word) p n word word rfl rfl

theorem forwarded_origins (inputs : Inputs) (lane : Lane) (t : Nat) (tok : Token)
    (h : eval inputs (.pipe 1 (.input lane)) t = some tok) :
    0 < t ∧ tok.origins = [⟨lane, t - 1⟩] := by
  rw [forward_contract] at h
  by_cases ht : t = 0
  · simp [forwardSpec, ht] at h
  · refine ⟨by omega, ?_⟩
    cases hx : inputs lane (t - 1) with
    | none => simp [forwardSpec, ht, hx] at h
    | some word =>
      simp [forwardSpec, ht, hx] at h
      subst tok
      rfl

theorem forwarded_output_origins (cfg : Config) (inputs : Inputs) (lane : Lane)
    (t : Nat) (tok : Token)
    (h : execute cfg inputs (forwardedPort lane) t = some tok) :
    0 < t ∧ tok.origins = [⟨lane, t - 1⟩] := by
  unfold execute at h
  rw [forwarded_port_circuit] at h
  exact forwarded_origins inputs lane t tok h

/-- Forward fanout is one delivery per clock within the selected output path. -/
theorem forwarded_no_duplication (cfg : Config) (inputs : Inputs) (lane : Lane)
    (t₁ t₂ : Nat) (tok₁ tok₂ : Token)
    (h₁ : execute cfg inputs (forwardedPort lane) t₁ = some tok₁)
    (h₂ : execute cfg inputs (forwardedPort lane) t₂ = some tok₂)
    (sameOrigins : tok₁.origins = tok₂.origins) : t₁ = t₂ := by
  obtain ⟨hl₁, ho₁⟩ := forwarded_output_origins cfg inputs lane t₁ tok₁ h₁
  obtain ⟨hl₂, ho₂⟩ := forwarded_output_origins cfg inputs lane t₂ tok₂ h₂
  rw [ho₁, ho₂] at sameOrigins
  have hc : t₁ - 1 = t₂ - 1 := by
    simpa using congrArg (fun events : List Event => (events.map Event.clock).head?) sameOrigins
  omega

/-- One admitted event followed and preceded by arbitrary-length modeled gaps. -/
def singleEventHistory (n : Nat) (word : Word) : Inputs :=
  fun _ t => if t = n then some word else none

/-- Once admitted, a delayed pair is delivered even when both current input
    lanes are absent. There is no spurious output-side/current-input gate. -/
theorem delayed_pair_survives_current_gap (cfg : Config) (p : PairLane) (n : Nat)
    (word : Word) (hL : 0 < totalLatency cfg) :
    singleEventHistory n word (pairLeft p) (n + totalLatency cfg) = none ∧
    singleEventHistory n word (pairRight p) (n + totalLatency cfg) = none ∧
    ∃ tok, execute cfg (singleEventHistory n word) (arithmeticPort p)
      (n + totalLatency cfg) = some tok := by
  have hne : n + totalLatency cfg ≠ n := by omega
  have hne0 : totalLatency cfg ≠ 0 := by omega
  refine ⟨by simp [singleEventHistory, hne0], by simp [singleEventHistory, hne0], ?_⟩
  refine ⟨⟨mulSpec (multPrecision cfg.resolution p) (coeff cfg)
    (addSpec (cfg.resolution.subtract p) (addPrecision cfg.resolution p) word word),
    [⟨pairLeft p, n⟩, ⟨pairRight p, n⟩]⟩, ?_⟩
  unfold execute
  rw [arithmetic_port_circuit]
  exact productive_pair cfg (singleEventHistory n word) p n word word
    (by simp [singleEventHistory]) (by simp [singleEventHistory])

/-- Concrete template choices for regression witnesses; not vendor defaults. -/
def witnessResolution : Resolution :=
  { coefficientSigned := true
    coefficientQuant := .truncate
    coefficientOverflow := .wrap
    subtract := fun _ => false
    addMode := fun _ => .full
    multMode := fun _ => .full
    multSigned := fun _ => true }

def witnessConfig (addLatency multLatency : Nat) : Config :=
  { factor := ⟨-2, 1⟩
    coeffWidth := 8
    coeffBinPt := 0
    addLatency := addLatency
    multLatency := multLatency
    resolution := witnessResolution }

def witnessWord (bits : Nat) : Word := ⟨⟨8, true, 0⟩, bits⟩

def routedWitnessInputs : Inputs :=
  fun lane _ => some (witnessWord (match lane with
    | .a => 1 | .b => 2 | .c => 3 | .d => 4))

/-- Actual negative-coefficient execution distinguishes a+c from b+d. -/
theorem negative_routed_values_witness :
    (publicOutput (witnessConfig 1 2) routedWitnessInputs .real 3).map decode = some (-8) ∧
    (publicOutput (witnessConfig 1 2) routedWitnessInputs .imag 3).map decode = some (-12) := by
  decide

/-- Source forwarding is a separate one-clock path, not arithmetic-latency alignment. -/
theorem forwarding_misalignment_witness :
    (publicOutput (witnessConfig 1 2) routedWitnessInputs .a_out 1).map decode = some 1 ∧
    (publicOutput (witnessConfig 1 2) routedWitnessInputs .b_out 1).map decode = some 2 ∧
    (publicOutput (witnessConfig 1 2) routedWitnessInputs .c_out 1).map decode = some 3 ∧
    (publicOutput (witnessConfig 1 2) routedWitnessInputs .d_out 1).map decode = some 4 ∧
    publicOutput (witnessConfig 1 2) routedWitnessInputs .real 0 = none ∧
    publicOutput (witnessConfig 1 2) routedWitnessInputs .real 1 = none ∧
    publicOutput (witnessConfig 1 2) routedWitnessInputs .real 2 = none := by
  decide

/-- Both configurable zero delays are honored; fixed Register forwarding remains one clock. -/
theorem zero_latency_arithmetic_witness :
    (publicOutput (witnessConfig 0 0) routedWitnessInputs .real 0).map decode = some (-8) ∧
    (publicOutput (witnessConfig 0 0) routedWitnessInputs .imag 0).map decode = some (-12) ∧
    publicOutput (witnessConfig 0 0) routedWitnessInputs .a_out 0 = none := by
  decide

def routedPulseInputs : Inputs :=
  fun lane t => if t = 0 then routedWitnessInputs lane 0 else none

/-- Concrete delayed delivery through current gaps, followed by the correctly delayed gap. -/
theorem current_gap_regression_witness :
    routedPulseInputs .a 3 = none ∧ routedPulseInputs .c 3 = none ∧
    (publicOutput (witnessConfig 1 2) routedPulseInputs .real 3).map decode = some (-8) ∧
    (publicOutput (witnessConfig 1 2) routedPulseInputs .imag 3).map decode = some (-12) ∧
    publicOutput (witnessConfig 1 2) routedPulseInputs .real 4 = none := by
  decide

/-- Concrete output origins distinguish payload arithmetic from lane provenance. -/
theorem routed_origin_witness :
    (execute (witnessConfig 1 2) routedWitnessInputs .real 3).map Token.origins =
      some [⟨.a, 0⟩, ⟨.c, 0⟩] ∧
    (execute (witnessConfig 1 2) routedWitnessInputs .imag 3).map Token.origins =
      some [⟨.b, 0⟩, ⟨.d, 0⟩] := by
  decide


/-- All nonzero widths reaching fir_coeff_words in the split case must pass
    both validations, even if UserData already contains this very mask. -/
theorem wide_before_hit (hash : HashFn) (m : TapMask) (r : Resolution) (hi lo : Int)
    (splitFeed : selectFeed m.factor = .split hi lo) (nz : m.width.number ≠ some 0) :
    let s := saveTap hash false m
    runTap hash s m r ⟨"fir_dbl_tap", .ok, false, .none⟩ =
      if m.width.number.any (fun n => 0 < n && n ≤ 4096) then
        if m.bp.number.isNone then (.invalidPoint, s) else (.unchanged, s)
      else (.invalidWidth, s) := by
  dsimp only
  rw [run_priority, preparation_contract, splitFeed, ite_eq_right nz]
  have hit := (save_contract hash m).2.2.1
  simp only [ite_true]
  cases m.width.number.any (fun n => 0 < n && n ≤ 4096) <;> cases m.bp.number.isNone <;>
    simp [afterValidation, hit]

theorem word_boundaries :
    selectFeed (.int64 (-9223372036854775808)) = .asDouble ∧
    selectFeed (.int64 9223372036854775807) = .split 2147483647 4294967295 ∧
    selectFeed (.uint64 18446744073709551615) = .split 4294967295 4294967295 ∧
    selectFeed (.uint64 9007199254740992) = .asDouble ∧
    selectFeed (.int64 (-9007199254740993)) = .split 8587837439 4294967295 ∧
    selectFeed (.uint64 9007199254740993) = .split 2097152 1 := by decide

theorem validation_boundaries (hi lo : Int) :
    let f := Feed.split hi lo
    validateFeed f none none = .invalidWidth ∧
    validateFeed f (some (-1)) (some 0) = .invalidWidth ∧
    validateFeed f (some 4097) (some 0) = .invalidWidth ∧
    validateFeed f (some 1) none = .invalidPoint ∧
    validateFeed f (some 4096) (some (-17)) = .draw f ∧
    validateFeed .direct (some 4097) none = .draw .direct ∧
    validateFeed .asDouble none none = .draw .asDouble :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Every valid draw exposes the same two independent masks all the way
    through both actual source sinks. No equality between the delays is assumed. -/
theorem fixed_draw_delivery (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution)
    (lib : Bool) (a b w : Nat) (bp : Int)
    (ha : m.addLatency.number = some a) (hb : m.multLatency.number = some b)
    (hw : m.width.number = some w) (hp : m.bp.number = some bp) (pos : 0 < w)
    (den : (scalarValue m.factor).den ≠ 0)
    (bounds : ∀ hi lo, selectFeed m.factor = .split hi lo →
      -9223372036854775808 ≤ (scalarValue m.factor).num ∧
      (scalarValue m.factor).num < 18446744073709551616)
    (widthLimit : ∀ hi lo, selectFeed m.factor = .split hi lo → w ≤ 4096)
    (miss : cacheHit hash s m = false) :
    ∃ cfg : Config,
      runTap hash s m r ⟨"fir_dbl_tap", .ok, lib, .none⟩ =
        (.drawn (generatedNodes (selectFeed m.factor)) (generatedWires (selectFeed m.factor))
          (some (.built cfg)), saveTap hash lib m) ∧
      cfg.factor = scalarValue m.factor ∧ coeffFormat cfg = ⟨w,true,bp⟩ ∧
      cfg.addLatency = a ∧ cfg.multLatency = b ∧
      ∀ (inputs : Inputs) (n : Nat),
        execute cfg inputs .real (n + (a+b)) = pairSpecAt cfg inputs .real n ∧
        execute cfg inputs .imag (n + (a+b)) = pairSpecAt cfg inputs .imag n := by
  have valid : prepare (maskArgs m) = .draw (selectFeed m.factor) := by
    rw [preparation_contract, hw, hp]
    have hn : w ≠ 0 := by omega
    cases h : selectFeed m.factor with
    | direct | asDouble => simp [hn]
    | split hi lo =>
      have limit := widthLimit hi lo h
      simp [pos, hn, show (w : Int) ≤ 4096 by omega]
  rw [build_on_miss hash s m r lib _ valid miss, fixed_mask_latencies m r a b w bp ha hb hw hp pos den bounds]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro inputs n
  exact ⟨arithmetic_delivery _ inputs .real n, arithmetic_delivery _ inputs .imag n⟩

/-- Compatibility projection for a redraw after successful validation.
    A failed resolution never creates modeled live ports. -/
theorem adapter_redraw (raw : Raw) (r : Resolution) (why : Unresolved) :
    initializePlan true false raw r = .resolved (resolve raw r) ∧
    planPorts (.unresolved why) = ([],[]) := ⟨rfl,rfl⟩

/-- The common coefficient vertex always represents the input of Mult on
    port 1, independent of both inherited operation and precision choices. -/
theorem coefficient_operand (cfg : Config) (p : PairLane) :
    pairExpr cfg p = .pipe cfg.multLatency
      (.mul (multPrecision cfg.resolution p)
        (.constant (encode ⟨cfg.coeffWidth,cfg.resolution.coefficientSigned,cfg.coeffBinPt⟩
          cfg.resolution.coefficientOverflow
          (factorCode ⟨cfg.coeffWidth,cfg.resolution.coefficientSigned,cfg.coeffBinPt⟩
            cfg.resolution.coefficientQuant cfg.factor)))
        (.pipe cfg.addLatency (.add (cfg.resolution.subtract p) (addPrecision cfg.resolution p)
          (.input (pairLeft p)) (.input (pairRight p))))) := rfl

/-- State is expired on an interrupted draw even when the previous snapshot
    and the legacy hash both match the next call. -/
theorem retry_after_interruption (hash : HashFn) (s : Saved) (m : TapMask)
    (r : Resolution) (lib : Bool) (f : Feed) (valid : prepare (maskArgs m) = .draw f) :
    let failed := redraw hash s m r lib .children (some f)
    runTap hash failed.2 m r ⟨"fir_dbl_tap", .ok, lib, .none⟩ =
      (.drawn (generatedNodes f) (generatedWires f) (sourcePlan m f r), saveTap hash lib m) :=
  build_on_miss hash (expire s) m r lib f valid (expired_misses hash s m).1

theorem full_geometry (x y : Word) (p : Int) :
    alignedWidth x p =
      x.format.width + (p - x.format.bp).toNat + (if x.format.signed then 0 else 1) ∧
    fullAddFormat x y =
      ⟨1 + max (alignedWidth x (max x.format.bp y.format.bp))
        (alignedWidth y (max x.format.bp y.format.bp)), true, max x.format.bp y.format.bp⟩ ∧
    fullMulFormat x y = ⟨x.format.width + y.format.width + 2, true, x.format.bp + y.format.bp⟩ :=
  ⟨rfl,rfl,rfl⟩

end Casper.FirDblTap
