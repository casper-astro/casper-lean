/- Exact dense packed-input arithmetic, latency, packing and productive histories. -/
import CasperLean.Blocks.CrossMultiplierContract

namespace Casper.Blocks.CrossMultiplier

open Casper.HW

abbrev BusHistory := Nat → Nat → Nat

def busWidth (c : Config) : Nat := 2*c.inputWidth*c.aggregation

/-- Every public input bus is supplied each clock. Extra ports are irrelevant. -/
def denseInputs (c : Config) (data : BusHistory) (sync : Nat → TV) : Inputs
  | 0, _ => none
  | 1, t => some (sync t)
  | i+2, t => some ⟨{w := busWidth c}, data i t⟩

def fieldWord (c : Config) (data : BusHistory) (i k t : Nat) : TV :=
  ⟨{w := 2*c.inputWidth},
    data i t / 2^(busWidth c-2*c.inputWidth*k-2*c.inputWidth) % 2^(2*c.inputWidth)⟩

/-- Source lane convention: lane zero is the most significant complex word. -/
def sourceComponent (c : Config) (data : BusHistory) (i k : Nat) (imag : Bool) (t : Nat) : TV :=
  ⟨{w := c.inputWidth, arith := .signed, bp := c.inputPoint},
    (fieldWord c data i k t).bits /
      2^(if imag then 0 else c.inputWidth) % 2^c.inputWidth⟩

theorem component_dense (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i k : Nat) (imag : Bool) (t : Nat) (hk : k < c.aggregation) :
    componentSpec c (denseInputs c data sync) i k imag t =
      some (sourceComponent c data i k imag t) := by
  have hw : 2*c.inputWidth*k+2*c.inputWidth ≤ busWidth c := by
    unfold busWidth
    nlinarith
  have hn : 2*c.inputWidth-c.inputWidth = c.inputWidth := by omega
  cases imag <;>
    simp [componentSpec, expandSpec, splitSpec, denseInputs, hw, sourceComponent,
      fieldWord, hn, show c.inputWidth ≤ 2*c.inputWidth by omega]

theorem source_component_fitted (c : Config) (data : BusHistory)
    (i k : Nat) (imag : Bool) (t : Nat) (hw : 0 < c.inputWidth) :
    SignedFitted (sourceComponent c data i k imag t) := by
  refine ⟨hw, rfl, rfl, ?_⟩
  exact Nat.mod_lt _ (by positivity)

def sourceSamples (c : Config) (data : BusHistory) (i j k : Nat) :
    Cmult4BitHdlConj.Samples
  | .a => sourceComponent c data i k false
  | .b => sourceComponent c data i k true
  | .c => sourceComponent c data j k false
  | .d => sourceComponent c data j k true

def delayedSamples (c : Config) (data : BusHistory) (i j k : Nat) :
    Cmult4BitHdlConj.Samples :=
  fun p => Cmult4BitHdlConj.delayedWord 1 (sourceSamples c data i j k p)

theorem delay_total (d : Nat) (s : Nat → TV) (t : Nat) :
    delaySpec d (fun u => some (s u)) t =
      some (Cmult4BitHdlConj.delayedWord d s t) := by
  simp only [delaySpec, Cmult4BitHdlConj.delayedWord,
    Cmult4BitHdlConj.zeroWord]
  split_ifs <;> rfl

theorem multiplier_inputs_dense (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j k : Nat) (hk : k < c.aggregation) :
    multiplierInputsSpec c (denseInputs c data sync) i j k =
      Cmult4BitHdlConj.totalInputs (delayedSamples c data i j k) := by
  have hc (a : Nat) (b : Bool) : componentSpec c (denseInputs c data sync) a k b =
      fun t => some (sourceComponent c data a k b t) := by
    funext t; exact component_dense c data sync a k b t hk
  funext p t
  match p with
  | 0 => rfl
  | 1 => simp [multiplierInputsSpec, fourInputs, Cmult4BitHdlConj.totalInputs,
      hc, delay_total, delayedSamples, sourceSamples]
  | 2 => simp [multiplierInputsSpec, fourInputs, Cmult4BitHdlConj.totalInputs,
      hc, delay_total, delayedSamples, sourceSamples]
  | 3 => simp [multiplierInputsSpec, fourInputs, Cmult4BitHdlConj.totalInputs,
      hc, delay_total, delayedSamples, sourceSamples]
  | 4 => simp [multiplierInputsSpec, fourInputs, Cmult4BitHdlConj.totalInputs,
      hc, delay_total, delayedSamples, sourceSamples]
  | _+5 => rfl

/-- Explicit all-clock dense value, including each separate register's fill. -/
def multiplierValue (c : Config) (data : BusHistory) (i j k : Nat) (imag : Bool) (t : Nat) : TV :=
  Cmult4BitHdlConj.delayedWord c.addLatency (fun s =>
    Cmult4BitHdl.sumWord imag
      (Cmult4BitHdlConj.delayedWord c.multLatency
        (Cmult4BitHdlConj.productAt (delayedSamples c data i j k)
          (Cmult4BitHdlConj.sumLeft imag)) s)
      (Cmult4BitHdlConj.delayedWord c.multLatency
        (Cmult4BitHdlConj.productAt (delayedSamples c data i j k)
          (Cmult4BitHdlConj.sumRight imag)) s)) t

theorem multiply_dense (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j k : Nat) (imag : Bool) (t : Nat) (hk : k < c.aggregation) :
    multiplyRun c (denseInputs c data sync) i j k imag t =
      some (multiplierValue c data i j k imag t) := by
  rw [multiply_correct, multiplySpec, multiplier_inputs_dense c data sync i j k hk]
  simpa only [multiplierValue, multiplierConfig] using
    Cmult4BitHdlConj.component_total (multiplierConfig c) (delayedSamples c data i j k) imag t

def arithmeticLatency (c : Config) : Nat := 1+c.multLatency+c.addLatency

def productValue (c : Config) (data : BusHistory) (i j k : Nat) (imag : Bool) (s : Nat) : TV :=
  if imag then
    Cmult4BitHdlConj.imagWord (sourceComponent c data i k false s)
      (sourceComponent c data i k true s) (sourceComponent c data j k false s)
      (sourceComponent c data j k true s)
  else
    Cmult4BitHdlConj.realWord (sourceComponent c data i k false s)
      (sourceComponent c data i k true s) (sourceComponent c data j k false s)
      (sourceComponent c data j k true s)

theorem multiplier_value_delivery (c : Config) (data : BusHistory)
    (i j k : Nat) (imag : Bool) (s : Nat) :
    multiplierValue c data i j k imag (s+arithmeticLatency c) =
      productValue c data i j k imag s := by
  have hl : Cmult4BitHdlConj.latency (multiplierConfig c) ≤ s+arithmeticLatency c := by
    simp only [Cmult4BitHdlConj.latency, multiplierConfig, arithmeticLatency]
    omega
  have ht : s+arithmeticLatency c-Cmult4BitHdlConj.latency (multiplierConfig c) = s+1 := by
    simp only [Cmult4BitHdlConj.latency, multiplierConfig, arithmeticLatency]
    omega
  have h := (Cmult4BitHdlConj.component_total (multiplierConfig c)
    (delayedSamples c data i j k) imag (s+arithmeticLatency c)).symm.trans
    (Cmult4BitHdlConj.component_delivery (multiplierConfig c)
      (delayedSamples c data i j k) imag (s+arithmeticLatency c) hl)
  have he := Option.some.inj h
  rw [ht] at he
  change multiplierValue c data i j k imag (s+arithmeticLatency c) =
    Cmult4BitHdlConj.componentAt (delayedSamples c data i j k) imag (s+1) at he
  rw [he]
  cases imag <;>
    simp [Cmult4BitHdlConj.componentAt_real,
      Cmult4BitHdlConj.componentAt_imag, productValue, delayedSamples, sourceSamples,
      Cmult4BitHdlConj.delayedWord]

theorem multiply_delivery (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j k : Nat) (imag : Bool) (s : Nat) (hk : k < c.aggregation) :
    multiplyRun c (denseInputs c data sync) i j k imag (s+arithmeticLatency c) =
      some (productValue c data i j k imag s) := by
  rw [multiply_dense c data sync i j k imag _ hk, multiplier_value_delivery]

def convertedWord (c : Config) (data : BusHistory) (i j k : Nat) (imag : Bool) (s : Nat) : TV :=
  Casper.ConvertOfFamily.Optional.dataValue c.convertConfig (productValue c data i j k imag s)

def conversionValue (c : Config) (data : BusHistory) (i j k : Nat) (imag : Bool) (t : Nat) : TV :=
  Cmult4BitHdlConj.delayedWord c.convLatency
    (fun u => Casper.ConvertOfFamily.Optional.dataValue c.convertConfig
      (multiplierValue c data i j k imag u)) t

theorem conversion_dense (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j k : Nat) (imag : Bool) (t : Nat) (hk : k < c.aggregation) (hw : 0 < c.outputWidth) :
    convertRun c (multiplyRun c (denseInputs c data sync) i j k imag) t =
      some (conversionValue c data i j k imag t) := by
  rw [convert_correct]
  simp only [convertSpec, show c.outputWidth ≠ 0 by omega, ↓reduceIte,
    multiply_dense c data sync i j k imag _ hk, Option.map_some]
  exact delay_total _ _ _

theorem conversion_value_delivery (c : Config) (data : BusHistory)
    (i j k : Nat) (imag : Bool) (s : Nat) :
    conversionValue c data i j k imag (s+c.latency) = convertedWord c data i j k imag s := by
  have hl : c.convLatency ≤ s+c.latency := by unfold Config.latency; omega
  have ht : s+c.latency-c.convLatency = s+arithmeticLatency c := by
    unfold Config.latency arithmeticLatency; omega
  simp only [conversionValue, Cmult4BitHdlConj.delayedWord, hl, ↓reduceIte, ht,
    multiplier_value_delivery, convertedWord]

theorem conversion_delivery (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j k : Nat) (imag : Bool) (s : Nat) (hk : k < c.aggregation) (hw : 0 < c.outputWidth) :
    convertRun c (multiplyRun c (denseInputs c data sync) i j k imag) (s+c.latency) =
      some (convertedWord c data i j k imag s) := by
  rw [conversion_dense c data sync i j k imag _ hk hw, conversion_value_delivery]

def joinedWord (re im : TV) : TV :=
  ⟨{w := re.ty.w+im.ty.w}, re.bits*2^im.ty.w+im.bits⟩

theorem joinedWord_exact (re im : TV) :
    joinedWord re im = ⟨{w := re.ty.w+im.ty.w}, re.bits*2^im.ty.w+im.bits⟩ := rfl

def laneValue (c : Config) (data : BusHistory) (i j k s : Nat) : TV :=
  joinedWord (convertedWord c data i j k false s) (convertedWord c data i j k true s)

def laneClockValue (c : Config) (data : BusHistory) (i j k t : Nat) : TV :=
  joinedWord (conversionValue c data i j k false t) (conversionValue c data i j k true t)

theorem lane_dense (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j k t : Nat) (hk : k < c.aggregation) (hw : 0 < c.outputWidth) :
    laneRun c (denseInputs c data sync) i j k t = some (laneClockValue c data i j k t) := by
  simp only [laneRun, combine_correct, combineSpec,
    conversion_dense c data sync i j k false _ hk hw,
    conversion_dense c data sync i j k true _ hk hw,
    laneClockValue, joinedWord_exact]
  rfl

theorem lane_delivery (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j k s : Nat) (hk : k < c.aggregation) (hw : 0 < c.outputWidth) :
    laneRun c (denseInputs c data sync) i j k (s+c.latency) = some (laneValue c data i j k s) := by
  rw [lane_dense c data sync i j k _ hk hw]
  simp only [laneClockValue, conversion_value_delivery, laneValue]

def busWord (values : List TV) : TV :=
  ⟨{w := (values.map (·.ty.w)).sum}, Casper.concat (values.map fun v => (v.bits,v.ty.w))⟩

theorem sequence_some (values : List TV) : (values.map some).mapM id = some values := by
  induction values with
  | nil => rfl
  | cons v vs ih => simp [List.mapM_cons, ih]

theorem pack_present (values : List TV) (hne : values ≠ []) :
    packRun (values.map some) = some (busWord values) := by
  rw [pack_correct]
  unfold packSpec
  rw [sequence_some]
  simp [hne, busWord]

def pairValue (c : Config) (data : BusHistory) (i j s : Nat) : TV :=
  busWord ((List.range c.aggregation).map fun k => laneValue c data i j k s)

def pairClockValue (c : Config) (data : BusHistory) (i j t : Nat) : TV :=
  busWord ((List.range c.aggregation).map fun k => laneClockValue c data i j k t)

theorem pair_dense (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j t : Nat) (ha : 0 < c.aggregation) (hw : 0 < c.outputWidth) :
    pairRun c (denseInputs c data sync) i j t = some (pairClockValue c data i j t) := by
  have hl : ((List.range c.aggregation).map fun k => laneRun c (denseInputs c data sync) i j k t) =
      (((List.range c.aggregation).map fun k => laneClockValue c data i j k t).map some) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    exact lane_dense c data sync i j k t (List.mem_range.mp hk) hw
  unfold pairRun
  rw [hl, pack_present]
  · rfl
  · intro he
    have hn := congrArg List.length he
    simp only [List.length_map, List.length_range, List.length_nil] at hn
    omega

/-- Every packed output event is delivered at exactly 1+M+A+C clocks. -/
theorem delivery (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j s : Nat) (ha : 0 < c.aggregation) (hw : 0 < c.outputWidth) :
    pairRun c (denseInputs c data sync) i j (s+c.latency) = some (pairValue c data i j s) := by
  rw [pair_dense c data sync i j _ ha hw]
  simp only [pairClockValue, laneClockValue, conversion_value_delivery, pairValue, laneValue]

/-- All public dense outputs, including startup, are specified without graph execution. -/
theorem dense_contract (c : Config) (data : BusHistory) (sync : Nat → TV) (t : Nat)
    (ha : 0 < c.aggregation) (hw : 0 < c.outputWidth) :
    execute c (denseInputs c data sync) t =
      (some (Cmult4BitHdlConj.delayedWord c.latency sync t),
       (pairs c.streams).map fun p => (p,some (pairClockValue c data p.1 p.2 t))) := by
  simp only [execute, pair_dense c data sync _ _ t ha hw, delay_correct]
  exact congrArg (fun x => (x, _)) (delay_total c.latency sync t)

theorem synchronized_delivery (c : Config) (data : BusHistory) (sync : Nat → TV) (s : Nat)
    (ha : 0 < c.aggregation) (hw : 0 < c.outputWidth) :
    execute c (denseInputs c data sync) (s+c.latency) =
      (some (sync s), (pairs c.streams).map fun p => (p,some (pairValue c data p.1 p.2 s))) := by
  simp only [execute, delivery c data sync _ _ s ha hw]
  exact congrArg (fun x => (x, _)) (delay_delivery c.latency sync s)

/-- Post-fill value and distinct source-event identity are established together. -/
theorem event_delivery (c : Config) (data : BusHistory) (sync : Nat → TV)
    (i j t s : Nat) (he : origin c t = some s)
    (ha : 0 < c.aggregation) (hw : 0 < c.outputWidth) :
    pairRun c (denseInputs c data sync) i j t = some (pairValue c data i j s) := by
  rw [(origin_iff c t s).1 he]
  exact delivery c data sync i j s ha hw

theorem product_numerics (c : Config) (data : BusHistory) (i j k s : Nat)
    (hw : 0 < c.inputWidth) :
    (productValue c data i j k false s).ty.w = 2*c.inputWidth+1 ∧
    (productValue c data i j k true s).ty.w = 2*c.inputWidth+1 ∧
    (productValue c data i j k false s).ty.bp = 2*c.inputPoint ∧
    (productValue c data i j k true s).ty.bp = 2*c.inputPoint ∧
    SignedFitted (productValue c data i j k false s) ∧
    SignedFitted (productValue c data i j k true s) ∧
    (productValue c data i j k false s).val =
      (sourceComponent c data i k false s).val*(sourceComponent c data j k false s).val +
      (sourceComponent c data i k true s).val*(sourceComponent c data j k true s).val ∧
    (productValue c data i j k true s).val =
      (sourceComponent c data i k true s).val*(sourceComponent c data j k false s).val -
      (sourceComponent c data i k false s).val*(sourceComponent c data j k true s).val := by
  have h := Cmult4BitHdlConj.signed_complex_exact
    (sourceComponent c data i k false s) (sourceComponent c data i k true s)
    (sourceComponent c data j k false s) (sourceComponent c data j k true s)
    (source_component_fitted c data i k false s hw) (source_component_fitted c data i k true s hw)
    (source_component_fitted c data j k false s hw) (source_component_fitted c data j k true s hw)
    rfl rfl
  simpa only [productValue, Bool.false_eq_true, ↓reduceIte, sourceComponent, two_mul] using h

/-- Exact quantization, wrap/saturation and final bits for every supported source mode. -/
theorem conversion_numerics (c : Config) (data : BusHistory) (i j k s : Nat) (imag : Bool) :
    (convertedWord c data i j k imag s).ty =
      {w := c.outputWidth, arith := .signed, bp := c.outputPoint} ∧
    (convertedWord c data i j k imag s).bits =
      Casper.Fixed.toBits c.outputWidth
        (Casper.Fixed.fit c.overflow.hardware true c.outputWidth
          (Casper.Fixed.requant c.quantization.toFixed
            (productValue c data i j k imag s).val
            (productValue c data i j k imag s).ty.bp c.outputPoint)) ∧
    (convertedWord c data i j k imag s).bits < 2^c.outputWidth := by
  refine ⟨rfl, rfl, ?_⟩
  exact Casper.Fixed.toBits_lt _ _

theorem lane_word_contract (c : Config) (data : BusHistory) (i j k s : Nat)
    (hw : 0 < c.outputWidth) :
    RiToCWord (convertedWord c data i j k false s) (convertedWord c data i j k true s)
      (laneValue c data i j k s) := by
  apply riToC_word_pack
  · exact ⟨hw, (conversion_numerics c data i j k s false).2.2⟩
  · exact ⟨hw, (conversion_numerics c data i j k s true).2.2⟩

theorem pair_word_contract (c : Config) (data : BusHistory) (i j s : Nat)
    (hw : 0 < c.outputWidth) :
    BusCreateWord ((List.range c.aggregation).map fun k => laneValue c data i j k s)
      (pairValue c data i j s) := by
  apply busCreate_word_pack
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
  have h := lane_word_contract c data i j k s hw
  refine ⟨?_, ?_⟩
  · change 0 < c.outputWidth+c.outputWidth
    omega
  · exact h.2.1

theorem pair_width (c : Config) (data : BusHistory) (i j s : Nat) :
    (pairValue c data i j s).ty.w = 2*c.outputWidth*c.aggregation := by
  simp [pairValue, busWord, laneValue, joinedWord, convertedWord,
    Casper.ConvertOfFamily.Optional.dataValue, Config.convertConfig, List.map_map,
    Function.comp_def, Nat.mul_comm, two_mul]

/-- Exact accepted bus_create child bridge for every present parent lane list. -/
theorem bus_create_child_bridge (c : Config) (data : BusHistory) (i j s fuel T t : Nat)
    (ha : 0 < c.aggregation) (ht : t ≤ T) :
    sample (Netlist.sem fuel (busCreate (c.aggregation : Int))
      ((List.range c.aggregation).toArray.map fun k =>
        tracePrefix T (fun _ => some (laneValue c data i j k s))) T) 0 t =
      some (pairValue c data i j s) := by
  have h := busCreate_sem_value c.aggregation (by omega) fuel T t
    ((List.range c.aggregation).toArray.map fun k =>
      tracePrefix T (fun _ => some (laneValue c data i j k s)))
    (fun k => laneValue c data i j k s) ht (by
      intro k hk
      simp [tracePrefix, hk, show t < T+1 by omega])
  simpa only [sample, pairValue, busWord, List.map_map, Function.comp_def] using h

/-- A canonical productive input exists for every positive dimension and every mode. -/
theorem useful_operation (c : Config) (ha : 0 < c.aggregation) (hw : 0 < c.outputWidth)
    (i j s : Nat) :
    ∃ inp : Inputs, pairRun c inp i j (s+c.latency) =
      some (pairValue c (fun _ _ => 0) i j s) := by
  exact ⟨denseInputs c (fun _ _ => 0) (fun _ => ⟨{w:=1,bool:=true},1⟩),
    delivery c _ _ i j s ha hw⟩

theorem witness_input_fits (c : Config) (i t : Nat) :
    ∃ v, denseInputs c (fun _ _ => 0) (fun _ => ⟨{w:=1,bool:=true},1⟩) (i+2) t = some v ∧
      v.ty.w = busWidth c ∧ v.bits < 2^(busWidth c) := by
  exact ⟨_, rfl, rfl, Nat.pow_pos (by omega)⟩

/-- Two streams, two lanes and nonzero latency at every arithmetic stage. -/
def witnessConfig : Config where
  streams := 2
  aggregation := 2
  inputWidth := 4
  inputPoint := 0
  outputWidth := 9
  outputPoint := 0
  multLatency := 1
  addLatency := 1
  convLatency := 1
  quantization := .truncate
  overflow := .wrap

/-- At clock zero the two buses encode [(1,2),(-2,1)] and [(3,4),(2,-3)]. -/
def witnessData : BusHistory := fun i t =>
  if t = 0 then if i = 0 then 4833 else 13357 else 0

def witnessSync (t : Nat) : TV := ⟨{w := 1, bool := true}, if t = 0 then 1 else 0⟩

theorem witness_legal : witnessConfig.Valid := by decide

theorem sign_and_lane_witness :
    (productValue witnessConfig witnessData 0 1 0 false 0).val = 11 ∧
    (productValue witnessConfig witnessData 0 1 0 true 0).val = 2 ∧
    (productValue witnessConfig witnessData 0 1 1 false 0).val = -7 ∧
    (productValue witnessConfig witnessData 0 1 1 true 0).val = -4 := by decide

theorem packed_order_witness :
    pairValue witnessConfig witnessData 0 1 0 = ⟨{w := 36},1477178364⟩ := by decide

/-- The preceding clock is fill, clock four carries event zero, and clock five event one. -/
theorem startup_and_delivery_witness :
    pairRun witnessConfig (denseInputs witnessConfig witnessData witnessSync) 0 1 3 =
      some ⟨{w := 36},0⟩ ∧
    pairRun witnessConfig (denseInputs witnessConfig witnessData witnessSync) 0 1 4 =
      some ⟨{w := 36},1477178364⟩ ∧
    pairRun witnessConfig (denseInputs witnessConfig witnessData witnessSync) 0 1 5 =
      some ⟨{w := 36},0⟩ := by
  constructor
  · rw [pair_dense witnessConfig witnessData witnessSync 0 1 3 (by decide) (by decide)]
    decide
  constructor
  · change pairRun witnessConfig _ 0 1 (0+witnessConfig.latency) = _
    rw [delivery witnessConfig witnessData witnessSync 0 1 0 (by decide) (by decide)]
    exact congrArg some packed_order_witness
  · change pairRun witnessConfig _ 0 1 (1+witnessConfig.latency) = _
    rw [delivery witnessConfig witnessData witnessSync 0 1 1 (by decide) (by decide)]
    decide

theorem sync_alignment_witness :
    (execute witnessConfig (denseInputs witnessConfig witnessData witnessSync) 3).1 =
      some ⟨{w := 1, bool := true},0⟩ ∧
    (execute witnessConfig (denseInputs witnessConfig witnessData witnessSync) 4).1 =
      some ⟨{w := 1, bool := true},1⟩ := by
  simp only [sync_contract, delaySpec, denseInputs]
  decide

/-- Positive ties at one half and three halves distinguish all three rounding options. -/
theorem rounding_witness :
    let c := {witnessConfig with aggregation := 1, inputPoint := 1, outputWidth := 4}
    (convertedWord {c with quantization := .truncate} (fun _ _ => 17) 0 1 0 false 0).bits = 0 ∧
    (convertedWord {c with quantization := .nearestAway} (fun _ _ => 17) 0 1 0 false 0).bits = 1 ∧
    (convertedWord {c with quantization := .nearestEven} (fun _ _ => 17) 0 1 0 false 0).bits = 0 ∧
    (convertedWord {c with quantization := .truncate}
      (fun i _ => if i=0 then 17 else 51) 0 1 0 false 0).bits = 1 ∧
    (convertedWord {c with quantization := .nearestEven}
      (fun i _ => if i=0 then 17 else 51) 0 1 0 false 0).bits = 2 := by decide

/-- Eighteen cannot fit a signed three-bit output; Wrap, Saturate and Error-hardware differ as stated. -/
theorem overflow_witness :
    let c := {witnessConfig with aggregation := 1, outputWidth := 3}
    (convertedWord {c with overflow := .wrap} (fun _ _ => 51) 0 1 0 false 0).val = 2 ∧
    (convertedWord {c with overflow := .saturate} (fun _ _ => 51) 0 1 0 false 0).val = 3 ∧
    (convertedWord {c with overflow := .flagError} (fun _ _ => 51) 0 1 0 false 0).val = 2 := by decide

/-- Equal payloads do not identify an event: two zeros retain distinct source clocks. -/
theorem repeated_payload_identity (c : Config) (sync : Nat → TV) (i j s u : Nat)
    (ha : 0 < c.aggregation) (hw : 0 < c.outputWidth) (hne : s ≠ u) :
    pairRun c (denseInputs c (fun _ _ => 0) sync) i j (s+c.latency) =
      pairRun c (denseInputs c (fun _ _ => 0) sync) i j (u+c.latency) ∧
    origin c (s+c.latency) = some s ∧ origin c (u+c.latency) = some u ∧
    s+c.latency ≠ u+c.latency := by
  rw [delivery c _ sync i j s ha hw, delivery c _ sync i j u ha hw]
  exact ⟨rfl, no_loss c s, no_loss c u, by omega⟩

/-- A present historical word remains stored, but absence now is not a stall command. -/
theorem missing_current_register_witness :
    let s : Stream := fun t => if t=0 then some ⟨{w := 4},7⟩ else none
    (Cmult4BitHdlConj.finiteState 1 s 1).getD 0 none = some ⟨{w := 4},7⟩ ∧
    delayRun 1 s 1 = none := by decide

def missingCurrentWitness : Inputs := fun p t =>
  if t = 4 then none else denseInputs witnessConfig witnessData witnessSync p t

/-- The same event zero is unavailable if the current optional sample is absent. -/
theorem missing_current_parent_witness :
    pairRun witnessConfig missingCurrentWitness 0 1 4 = none := by
  rw [pair_correct]
  decide

/-- End-to-end CASPER-212 all-fractional execution witnesses (`outputPoint = outputWidth`):
both `inputPoint = 0` (`.raw` detector) and `inputPoint = 2` (`.direct` detector) are valid,
productive in `convert_of`, and deliver exact packed outputs at latency `1+M+A+C`. -/
def allFractionalRawConfig : Config where
  streams := 2
  aggregation := 1
  inputWidth := 4
  inputPoint := 0
  outputWidth := 4
  outputPoint := 4
  multLatency := 1
  addLatency := 1
  convLatency := 1
  quantization := .truncate
  overflow := .saturate

def allFractionalDirectConfig : Config where
  streams := 2
  aggregation := 1
  inputWidth := 4
  inputPoint := 2
  outputWidth := 4
  outputPoint := 4
  multLatency := 1
  addLatency := 1
  convLatency := 1
  quantization := .nearestEven
  overflow := .wrap

theorem all_fractional_delivery_witness :
    allFractionalRawConfig.Valid ∧
    Casper.ConvertOfFamily.Productive allFractionalRawConfig.convertConfig ∧
    Casper.ConvertOfFamily.detector allFractionalRawConfig.convertConfig = .raw ∧
    allFractionalDirectConfig.Valid ∧
    Casper.ConvertOfFamily.Productive allFractionalDirectConfig.convertConfig ∧
    Casper.ConvertOfFamily.detector allFractionalDirectConfig.convertConfig = .direct ∧
    pairRun allFractionalRawConfig
      (denseInputs allFractionalRawConfig (fun _ _ => 17) witnessSync) 0 1 4 =
      some (pairValue allFractionalRawConfig (fun _ _ => 17) 0 1 0) ∧
    pairRun allFractionalDirectConfig
      (denseInputs allFractionalDirectConfig (fun _ _ => 17) witnessSync) 0 1 4 =
      some (pairValue allFractionalDirectConfig (fun _ _ => 17) 0 1 0) := by
  refine ⟨by decide, (conversion_productive allFractionalRawConfig (by decide)).1, by decide,
    by decide, (conversion_productive allFractionalDirectConfig (by decide)).1, by decide, ?_, ?_⟩
  · exact delivery allFractionalRawConfig (fun _ _ => 17) witnessSync 0 1 0 (by decide) (by decide)
  · exact delivery allFractionalDirectConfig (fun _ _ => 17) witnessSync 0 1 0 (by decide) (by decide)

end Casper.Blocks.CrossMultiplier
