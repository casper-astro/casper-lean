import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.CaddsubDsp48eStructure

/-! Independent clock-history contract.  The public arithmetic specification
does not invoke the execution functions, the graph evaluator, or the datapath.
The history formula does not invoke stateAt, step, or an execution trace. -/
namespace Casper.CaddsubDsp48e
open Casper.HW

def zeroOutput (c : Config) : TV × TV :=
  (⟨{ w := c.output.width, arith := .signed, bp := c.output.bp }, 0⟩,
   ⟨{ w := c.output.width, arith := .signed, bp := c.output.bp }, 0⟩)

def startup (c : Config) : Result := some ⟨none, .ok (zeroOutput c)⟩

def numerical (c : Config) (x : Input) : Except String (TV × TV) :=
  arithmeticSpec c.subtract c.output c.tmpBp x.aRe x.aIm x.bRe x.bIm

/-- Public specification: initialized zero fill followed by exactly one tagged
arithmetic result for the input event `2 + cast_latency` clocks earlier. -/
def specification (c : Config) (ins : InputHistory) (t : Nat) : Result :=
  if totalLatency c ≤ t then
    (ins (t - totalLatency c)).map fun x =>
      { origin := some (t - totalLatency c), value := numerical c x }
  else startup c

theorem boot_correct (c : Config) : boot c = startup c := by
  simp [boot, castOutput, mapTagged, dspZero, castPair_zero, startup, zeroOutput, outputTy]

theorem admitted_arithmetic (c : Config) (x : Option Input) (s : Nat) :
    castOutput c (mapTagged (alu c) (admit c x s)) =
      x.map (fun x => ⟨some s, numerical c x⟩) := by
  cases x with
  | none => rfl
  | some x =>
    change some (Tagged.mk (some s)
      (datapath c.subtract c.output c.tmpBp x.aRe x.aIm x.bRe x.bIm)) =
      some (Tagged.mk (some s)
        (arithmeticSpec c.subtract c.output c.tmpBp x.aRe x.aIm x.bRe x.bIm))
    rw [datapath_correct]

theorem p_register_history (c : Config) (ins : InputHistory) (t : Nat) :
    (stateAt c ins t).pRegister =
      if t < 2 then dspZero
      else mapTagged (alu c) (admit c (ins (t - 2)) (t - 2)) := by
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero =>
      simp [stateAt, initial, step, mapTagged, inputZero, dspZero, alu, dspTwo24_zero]
    | succ t => simp [stateAt, step]

theorem raw_execute_history (c : Config) (ins : InputHistory) (t : Nat) :
    execute c ins t =
      if t < totalLatency c then boot c
      else castOutput c (mapTagged (alu c)
        (admit c (ins (t - totalLatency c)) (t - totalLatency c))) := by
  unfold execute output
  by_cases hl : c.latency = 0
  · simp only [dite_eq_left hl]
    rw [p_register_history]
    by_cases ht : t < 2 <;> simp [totalLatency, hl, ht, boot]
  · simp only [dite_eq_right hl]
    rw [cast_register_history]
    by_cases ht : t ≤ c.latency - 1
    · have htotal : t < totalLatency c := by unfold totalLatency; omega
      simp [ht, htotal]
    · simp only [ht, ↓reduceIte]
      rw [p_register_history]
      by_cases hp : t - 1 - (c.latency - 1) < 2
      · have htotal : t < totalLatency c := by unfold totalLatency; omega
        simp [hp, htotal, boot]
      · have htotal : ¬t < totalLatency c := by unfold totalLatency; omega
        have hindex : t - 1 - (c.latency - 1) - 2 = t - totalLatency c := by
          unfold totalLatency
          omega
        simp [hp, htotal, hindex]

/-- Main refinement: executable simultaneous register transitions, including
both packed lanes and every rounding/overflow choice, implement an independent
input-history specification at every natural clock and for arbitrary histories. -/
theorem execute_correct (c : Config) (ins : InputHistory) (t : Nat) :
    execute c ins t = specification c ins t := by
  rw [raw_execute_history]
  unfold specification
  by_cases h : totalLatency c ≤ t
  · simp only [h, show ¬t < totalLatency c by omega, ↓reduceIte]
    exact admitted_arithmetic c _ _
  · simp only [h, show t < totalLatency c by omega, ↓reduceIte]
    exact boot_correct c

theorem run_correct (c : Config) (ins : InputHistory) (T : Nat) :
    run c ins T = (List.range (T + 1)).toArray.map (specification c ins) := by
  simp [run, execute_correct]

theorem public_run_correct (c : Config) (ports : Array (Array (Option TV))) (T : Nat) :
    runPorts c ports T =
      #[(List.range (T + 1)).toArray.map (fun t => portValue false (specification c (gather ports) t)),
        (List.range (T + 1)).toArray.map (fun t => portValue true (specification c (gather ports) t))] := by
  simp [runPorts, run_correct, Array.map_map, Function.comp_def]

/-- All successful resolved integer configurations receive the entire history
contract. The premise selects the checked configuration, not desired behavior. -/
theorem resolved_contract (p : Params) (c : Config) (h : resolve p = .ok c)
    (ins : InputHistory) (T : Nat) :
    Supported p ∧ 0 < c.output.width ∧ c.output.width ≤ 24 ∧
    (totalLatency c : Int) = 2 + p.castLatency ∧
    run c ins T = (List.range (T + 1)).toArray.map (specification c ins) := by
  obtain ⟨hs, hc⟩ := (resolve_success_iff p c).mp h
  subst c
  obtain ⟨hp, hu⟩ := supported_width p hs
  exact ⟨hs, hp, hu, supported_latency p hs, run_correct _ _ _⟩

theorem startup_fill (c : Config) (ins : InputHistory) (t : Nat)
    (h : t < totalLatency c) : execute c ins t = startup c := by
  rw [execute_correct]
  simp [specification, show ¬totalLatency c ≤ t by omega]

/-- A present or absent event has exactly the same delay; presence of the
current input does not gate an older already registered result. -/
theorem exact_latency (c : Config) (ins : InputHistory) (s : Nat) :
    execute c ins (s + totalLatency c) =
      (ins s).map (fun x => ⟨some s, numerical c x⟩) := by
  rw [execute_correct]
  simp [specification]

def origin (r : Result) : Option Nat := r.bind fun x => x.origin

theorem event_origin (c : Config) (ins : InputHistory) (t : Nat) :
    origin (execute c ins t) =
      if totalLatency c ≤ t then
        (ins (t - totalLatency c)).map (fun _ => t - totalLatency c)
      else none := by
  rw [execute_correct]
  unfold specification
  split <;> simp [origin, startup, Option.bind_map]
  cases ins (t - totalLatency c) <;> rfl

theorem event_origin_iff (c : Config) (ins : InputHistory) (t s : Nat) :
    origin (execute c ins t) = some s ↔
      t = s + totalLatency c ∧ ∃ x, ins s = some x := by
  rw [event_origin]
  by_cases h : totalLatency c ≤ t
  · simp only [h, ↓reduceIte]
    cases hi : ins (t - totalLatency c) with
    | none =>
      simp only [Option.map_none, reduceCtorEq, false_iff, not_and]
      intro ht
      rintro ⟨x, hx⟩
      have hs : s = t - totalLatency c := by omega
      subst s
      simp [hi] at hx
    | some x =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro hs
        refine ⟨by omega, x, ?_⟩
        simpa [hs] using hi
      · rintro ⟨ht, _⟩
        omega
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro ht
    omega

/-- Every admitted event is produced exactly once; errors remain explicitly
tagged arithmetic outcomes. Useful successful delivery is witnessed below. -/
theorem no_loss_no_duplication (c : Config) (ins : InputHistory) (s : Nat)
    (x : Input) (h : ins s = some x) :
    origin (execute c ins (s + totalLatency c)) = some s ∧
    ∀ t, origin (execute c ins t) = some s → t = s + totalLatency c := by
  constructor
  · exact (event_origin_iff c ins _ s).mpr ⟨rfl, x, h⟩
  · intro t ht
    exact ((event_origin_iff c ins t s).mp ht).1

theorem strict_event_order (c : Config) (ins : InputHistory) (s₁ s₂ t₁ t₂ : Nat)
    (h₁ : origin (execute c ins t₁) = some s₁)
    (h₂ : origin (execute c ins t₂) = some s₂) (h : s₁ < s₂) : t₁ < t₂ := by
  have ht₁ := ((event_origin_iff c ins t₁ s₁).mp h₁).1
  have ht₂ := ((event_origin_iff c ins t₂ s₂).mp h₂).1
  omega

theorem prefix_consistent (c : Config) (ins : InputHistory) (T U t : Nat)
    (hT : t ≤ T) (hU : t ≤ U) :
    (run c ins T)[t]? = (run c ins U)[t]? := by
  simp [run, show t < T + 1 by omega, show t < U + 1 by omega]

theorem input_prefix_consistent (c : Config) (a b : InputHistory) (t : Nat)
    (h : ∀ s ≤ t, a s = b s) : execute c a t = execute c b t := by
  rw [execute_correct, execute_correct]
  unfold specification
  split <;> simp [h (t - totalLatency c) (by omega)]

theorem drain (c : Config) (ins : InputHistory) (K t : Nat)
    (hstop : ∀ s, K ≤ s → ins s = none) (ht : K + totalLatency c ≤ t) :
    execute c ins t = none := by
  rw [execute_correct]
  simp [specification, show totalLatency c ≤ t by omega,
    hstop (t - totalLatency c) (by omega)]

def zeroInput (c : Config) : Input :=
  { aRe := ⟨{ w := c.inputWidthA, arith := .signed, bp := c.inputBpA }, 0⟩,
    aIm := ⟨{ w := c.inputWidthA, arith := .signed, bp := c.inputBpA }, 0⟩,
    bRe := ⟨{ w := c.inputWidthB, arith := .signed, bp := c.inputBpB }, 0⟩,
    bIm := ⟨{ w := c.inputWidthB, arith := .signed, bp := c.inputBpB }, 0⟩ }

theorem numerical_zero (c : Config) : numerical c (zeroInput c) = .ok (zeroOutput c) := by
  unfold numerical
  rw [← datapath_correct]
  simpa [zeroInput, zeroOutput, outputTy] using
    datapath_zero c.subtract c.output c.tmpBp
      { w := c.inputWidthA, arith := .signed, bp := c.inputBpA }
      { w := c.inputWidthA, arith := .signed, bp := c.inputBpA }
      { w := c.inputWidthB, arith := .signed, bp := c.inputBpB }
      { w := c.inputWidthB, arith := .signed, bp := c.inputBpB }

/-- Every configuration has an unbounded productive witness, including all
three rounding/overflow modes and every latency. Legal configurations use
their declared input widths/BPs and canonical signed zero words. -/
theorem productive_zero_history (c : Config) (s : Nat) :
    execute c (fun _ => some (zeroInput c)) (s + totalLatency c) =
      some ⟨some s, .ok (zeroOutput c)⟩ := by
  rw [exact_latency]
  simp [numerical_zero]

/-- Identical payloads do not conceal distinct input events. -/
theorem equal_payload_distinct_origins (c : Config) (s : Nat) :
    origin (execute c (fun _ => some (zeroInput c)) (s + totalLatency c)) = some s ∧
    origin (execute c (fun _ => some (zeroInput c)) (s + 1 + totalLatency c)) = some (s + 1) := by
  simp [productive_zero_history, origin]

/-- A gap at the current cycle cannot suppress an older complete event. -/
theorem current_gap_does_not_stall (c : Config) (x : Input) :
    execute c (fun t => if t = 0 then some x else none) (totalLatency c) =
      some ⟨some 0, numerical c x⟩ := by
  simpa using exact_latency c (fun t => if t = 0 then some x else none) 0

open Casper.Fixed

/-- A canonical signed component at its declared format. -/
def Declared (w b : Int) (v : TV) : Prop :=
  v.ty = { w := w.toNat, bp := b, arith := .signed } ∧ v.bits < 2^w.toNat

/-- Exact integers in units of the finer input LSB. -/
def exactLane (p : Params) (a b : TV) : Int :=
  let f := max p.binPtA p.binPtB
  let x := a.val * 2^(f - p.binPtA).toNat
  let y := b.val * 2^(f - p.binPtB).toNat
  if p.mode = "Subtraction" then x - y else x + y

theorem full_precision_headroom (p : Params) (h : Supported p) (hf : p.fullPrecision = "on") :
    let f := max p.binPtA p.binPtB
    let w := max (p.nBitsA - p.binPtA) (p.nBitsB - p.binPtB) + f + 1
    outputWidth p = w ∧ outputBp p = f ∧ 2 ≤ w ∧ w ≤ 24 ∧
    temporaryBp p = f + (24 - w) ∧ f ≤ temporaryBp p := by
  have hv := h.1
  have hw := h.2.1
  unfold InputsValid at hv
  simp [outputWidth, outputBp, temporaryBp, hf, integerBits, fractionalBits] at hw ⊢
  omega

private theorem shifted_range (z : Int) (i shift limit : Nat)
    (hz : -2^i ≤ z ∧ z < 2^i) (h : i + shift ≤ limit) :
    -2^limit ≤ z * 2^shift ∧ z * 2^shift < 2^limit := by
  have hb : (2 : Int)^i * 2^shift ≤ 2^limit := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) h
  have hs : (0 : Int) < 2^shift := by positivity
  have hl := mul_le_mul_of_nonneg_right hz.1 hs.le
  rw [neg_mul] at hl
  exact ⟨le_trans (neg_le_neg hb) hl, lt_of_lt_of_le (mul_lt_mul_of_pos_right hz.2 hs) hb⟩

private theorem component_exact (v : TV) (w bp f tmp : Int) (n : Nat)
    (hv : Declared w bp v) (hw : 1 ≤ w) (hb : bp ≤ f) (ht : f ≤ tmp)
    (hn : 2 ≤ n) (hsize : w + (f - bp) + 1 ≤ n)
    (hpad : n + (tmp - f).toNat = 24) :
    let x := v.val * 2^(f - bp).toNat
    (-2^(n-2) ≤ x ∧ x < 2^(n-2)) ∧
    ofBits true 24 (realign tmp v) = x * 2^(tmp - f).toNat := by
  obtain ⟨hty, hwrd⟩ := hv
  have hz : -2^(w.toNat-1) ≤ v.val ∧ v.val < 2^(w.toNat-1) := by
    simpa [TV.val, hty] using ofBits_signed_bounds w.toNat v.bits (by omega) hwrd
  have hr := shifted_range v.val _ (f-bp).toNat (n-2) hz (by omega)
  refine ⟨hr, ?_⟩
  have hr' := shifted_range _ _ (tmp-f).toNat 23 hr (by omega)
  rw [realign, toBits_fit_wrap, requant, hty, ite_eq_left (show tmp ≥ bp by omega)]
  rw [show (tmp - bp).toNat = (f - bp).toNat + (tmp - f).toNat by omega, pow_add, ← mul_assoc]
  exact ofBits_toBits_signed 24 _ (by decide) hr'.1 hr'.2

private theorem remove_padding (q : Rounding) (z tmp f : Int) (ht : f ≤ tmp) :
    requant q.quant (z * 2^(tmp - f).toNat) tmp f = z := by
  rcases ht.eq_or_lt with h | h
  · simp [requant, h]
  have hd : (0 : Int) < 2^(tmp - f).toNat := by positivity
  rw [requant, ite_eq_right (not_le.mpr h), rounding_correct]
  cases q <;> simp [roundingSpec, Int.mul_ediv_cancel _ hd.ne', hd]

private theorem cast_exact (cfg : CastCfg) (z tmp : Int) (ht : cfg.bp ≤ tmp)
    (hn : 2 ≤ cfg.width) (hpad : cfg.width + (tmp - cfg.bp).toNat = 24)
    (hz : -2^(cfg.width-1) ≤ z ∧ z < 2^(cfg.width-1)) :
    cast cfg tmp (toBits 24 (z * 2^(tmp - cfg.bp).toNat)) =
      .ok ⟨outputTy cfg, toBits cfg.width z⟩ := by
  have hr := shifted_range z _ (tmp-cfg.bp).toNat 23 hz (by omega)
  rw [cast, ofBits_toBits_signed 24 _ (by decide) hr.1 hr.2, remove_padding _ _ _ _ ht]
  have hlo : lo true cfg.width ≤ z := hz.1
  have hhi : z ≤ hi true cfg.width := by simp [hi]; omega
  cases ho : cfg.overflow with
  | wrap => simp [checkedFit, ho, toBits_fit_wrap]
  | saturate => simp [checkedFit, ho, fit, min_eq_right hhi, max_eq_right hlo]
  | flagError => simp [checkedFit, ho, hlo, hhi]

/-- DSP lane operation and output conversion implement exact signed arithmetic,
including negative extrema, any alignment gap, and every popup choice. -/
theorem full_precision_lane (p : Params) (h : Supported p) (hf : p.fullPrecision = "on")
    (a b : TV) (ha : Declared p.nBitsA p.binPtA a) (hb : Declared p.nBitsB p.binPtB b) :
    let c := resolvedValues p
    let z := exactLane p a b
    (-2^(c.output.width-1) ≤ z ∧ z < 2^(c.output.width-1)) ∧
    cast c.output c.tmpBp (laneOp c.subtract (realign c.tmpBp a) (realign c.tmpBp b)) =
      .ok ⟨outputTy c.output, toBits c.output.width z⟩ := by
  have hv := h.1
  unfold InputsValid at hv
  obtain ⟨hw, hbp, hl, hu, ht, hp⟩ := full_precision_headroom p h hf
  let n := (outputWidth p).toNat
  let f := max p.binPtA p.binPtB
  have hn : 2 ≤ n := by unfold n; omega
  have hpad : n + (temporaryBp p - f).toNat = 24 := by unfold n f; omega
  obtain ⟨ra, ea⟩ := component_exact a _ _ f _ n ha hv.1 (le_max_left _ _) hp hn
    (by unfold n f; omega) hpad
  obtain ⟨rb, eb⟩ := component_exact b _ _ f _ n hb hv.2.1 (le_max_right _ _) hp hn
    (by unfold n f; omega) hpad
  have hz : -2^(n-1) ≤ exactLane p a b ∧ exactLane p a b < 2^(n-1) := by
    rw [show n-1 = n-2+1 by omega, pow_succ]
    unfold exactLane
    dsimp only
    unfold f at ra rb
    split <;> omega
  refine ⟨hz, ?_⟩
  have eq : laneOp (resolvedValues p).subtract (realign (temporaryBp p) a)
      (realign (temporaryBp p) b) =
      toBits 24 (exactLane p a b * 2^(temporaryBp p - outputBp p).toNat) := by
    rw [laneOp, ea, eb, hbp]
    simp only [resolvedValues, beq_iff_eq, exactLane, f]
    split <;> simp [sub_mul, add_mul]
  apply Eq.trans (congrArg (cast (resolvedValues p).output (temporaryBp p)) eq)
  exact cast_exact _ _ _ (by simpa only [resolvedValues, hbp] using hp) hn
    (by simpa only [resolvedValues, hbp] using hpad) hz

def DeclaredInput (p : Params) (x : Input) : Prop :=
  Declared p.nBitsA p.binPtA x.aRe ∧ Declared p.nBitsA p.binPtA x.aIm ∧
  Declared p.nBitsB p.binPtB x.bRe ∧ Declared p.nBitsB p.binPtB x.bIm

/-- End-to-end exactness on both signed lanes for every legal full-precision
configuration and every admitted event. No fitting or no-overflow hypothesis. -/
theorem full_precision_exact (p : Params) (c : Config) (hc : resolve p = .ok c)
    (hf : p.fullPrecision = "on") (ins : InputHistory) (s : Nat) (x : Input)
    (hx : ins s = some x) (hd : DeclaredInput p x) :
    generatedExecute c ins (s + 2 + p.castLatency.toNat) =
      .ok (some ⟨some s, .ok
        (⟨outputTy c.output, toBits c.output.width (exactLane p x.aRe x.bRe)⟩,
         ⟨outputTy c.output, toBits c.output.width (exactLane p x.aIm x.bIm)⟩)⟩) := by
  obtain ⟨hs, rfl⟩ := (resolve_success_iff p c).mp hc
  rw [generated_execute_correct, Nat.add_assoc, show 2 + p.castLatency.toNat =
    totalLatency (resolvedValues p) from rfl, exact_latency, hx, Option.map_some]
  unfold numerical
  rw [← datapath_correct]
  dsimp only [datapath]
  rw [dspTwo24_packed _ _ _ _ _ (realign_lt _ _) (realign_lt _ _) (realign_lt _ _) (realign_lt _ _)]
  rw [castPair_pack _ _ _ _ (laneOp_lt _ _ _) (laneOp_lt _ _ _)]
  rw [(full_precision_lane p hs hf _ _ hd.1 hd.2.2.1).2,
      (full_precision_lane p hs hf _ _ hd.2.1 hd.2.2.2).2]
  rfl

end Casper.CaddsubDsp48e

namespace Casper.CaddsubDsp48e
namespace Simulink
open Casper.Simulink Casper.HW

inductive Pin | aRe | aIm | bRe | bIm

def inputs (c : Config) : Ports :=
  ⟨Pin, fun
    | .aRe | .aIm => signedTy c.inputWidthA c.inputBpA
    | .bRe | .bIm => signedTy c.inputWidthB c.inputBpB, true⟩

def outputs (c : Config) : Ports := bus Bool (outputTy c.output)

def pins {c : Config} (x : Stream (inputs c)) : InputHistory :=
  fun t => some ⟨(x t).tv .aRe, (x t).tv .aIm, (x t).tv .bRe, (x t).tv .bIm⟩

/-- False selects real and true imaginary. Missing or failed conversions read as zero. -/
def frame (c : Config) (pulse : Nat → Bool) (y : Result) : PortFrame (outputs c) :=
  ⟨fun im => Bridge.unpack (outputTy c.output) ((portValue im y).toOption.join),
    ((origin y).map pulse).getD false⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (pulses x) (execute c (pins x) t)⟩

theorem spec (p : Params) (c : Config) (h : resolve p = .ok c) :
    Spec (block c) (fun x t => frame c (pulses x) (specification c (pins x) t)) := by
  intro x
  funext t
  have hr := (resolved_contract p c h (pins x) t).2.2.2.2
  have he := congrArg (fun a : Array Result => a[t]?) hr
  simp [run] at he
  exact congrArg (frame c (pulses x)) he

theorem sync (c : Config) : SyncContract (block c) (totalLatency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change (true && ((origin (execute c (pins x) t)).map (pulses x)).getD false) = _
  rw [event_origin]
  unfold shift
  split <;> simp [pins]

end Simulink
end Casper.CaddsubDsp48e
