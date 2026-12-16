import CasperLean.Blocks.FftBiplexFamilyContract

/-! Observable words, controls, source-event identities and conditional
frame delivery for the represented wrapper. The arbitrary-history theorem
does not turn arbitrary resyncs
into a natural-order FFT guarantee. -/

namespace Casper.Blocks.FftBiplexFamily

open Casper.HW Casper.BiplexCplxUnscrambler

theorem public_output_shape (c : Config) (environment : Environment c)
    (input : Nat → Input) (T : Nat) :
    (execute c environment input T).size = portCount c.source ∧
      ∀ port < portCount c.source,
        ((execute c environment input T)[port]?.getD #[]).size = T+1 := by
  have h := assembled_contract c
    (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) T
  exact ⟨h.1, h.2.1⟩

theorem public_data (c : Config) (environment : Environment c)
    (input : Nat → Input) (T t position : Nat) (ht : t ≤ T)
    (hp : position < 2*busCount c.source) :
    observe (execute c environment input T) (position+1) t =
      splitWord (outputWidth c.source) (position/2)
        ⟨coreType c, specifiedData c
          (BiplexCoreFamily.execute c.core environment (coreInput c.source input))
          (selectedHalf position) t⟩ := by
  have h := (assembled_contract c
    (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) T).2.2
      (position+1) (by unfold portCount; omega) t ht
  simpa [execute, publicSpecification, show position+1 ≤ 2*busCount c.source by omega] using h

theorem public_sync (c : Config) (environment : Environment c)
    (input : Nat → Input) (T t : Nat) (ht : t ≤ T) :
    observe (execute c environment input T) 0 t =
      some (syncTV (specifiedSync c
        (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) t)) := by
  have h := (assembled_contract c
    (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) T).2.2
      0 (by unfold portCount; omega) t ht
  simpa [execute, publicSpecification] using h

theorem public_valid (c : Config) (environment : Environment c)
    (input : Nat → Input) (ha : c.source.async = true)
    (T t : Nat) (ht : t ≤ T) :
    observe (execute c environment input T) (2*busCount c.source+2) t =
      some (syncTV (specifiedValid c
        (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) t)) := by
  have h := (assembled_contract c
    (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) T).2.2
      (2*busCount c.source+2) (by simp [portCount, ha]) t ht
  simpa [execute, publicSpecification, ha, show ¬ (2*busCount c.source+2 ≤ 2*busCount c.source) by omega,
    show 2*busCount c.source+2 ≠ 2*busCount c.source+1 by omega] using h

/-- Exact asynchronous validity latency from the core's public valid event.
This equation has no service premise and retains physical clock indexing. -/
theorem public_valid_delivery (c : Config) (environment : Environment c)
    (input : Nat → Input) (ha : c.source.async = true) (s T : Nat)
    (ht : s + Casper.BiplexCplxUnscrambler.Storage.validDelay
      (unscramblerParameters c.source) c.source.storageBram true + 2 ≤ T) :
    observe (execute c environment input T) (2*busCount c.source+2)
      (s + Casper.BiplexCplxUnscrambler.Storage.validDelay
        (unscramblerParameters c.source) c.source.storageBram true + 2) =
      some (syncTV (coreEnable
        (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) s)) := by
  rw [public_valid c environment input ha _ _ ht]
  apply congrArg (fun bit : Bool => some (syncTV bit))
  exact Casper.BiplexCplxUnscrambler.Storage.valid_event_identity
    (unscramblerParameters c.source)
    (by simp [unscramblerParameters, unscramblerRaw,
      Casper.BiplexCplxUnscrambler.normalized, ha])
    c.source.storageBram _ s

theorem synchronous_port_shape (c : Config) (environment : Environment c)
    (input : Nat → Input) (ha : c.source.async = false) (T : Nat) :
    (execute c environment input T).size = 2*busCount c.source+2 := by
  simpa [portCount, ha] using (public_output_shape c environment input T).1

/-- A successful output always has the unsigned, zero-binary-point metadata
written by the wrapper, even if the incoming child used other metadata. -/
theorem split_word_shape (width lane : Nat) (word value : TV)
    (h : splitWord width lane word = some value) :
    value.ty = { w := width } ∧ value.bits < 2^width ∧
      value.val = (value.bits : Int) := by
  unfold splitWord at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, Nat.mod_lt _ (Nat.pow_pos (by decide)), by
      simp [TV.val, Casper.Fixed.ofBits]⟩
  · contradiction

theorem split_word_presence (width lane : Nat) (word : TV) :
    (splitWord width lane word).isSome = decide ((lane+1)*width ≤ word.ty.w) := by
  by_cases h : (lane+1)*width ≤ word.ty.w <;> simp [splitWord, h]

theorem public_data_shape (c : Config) (environment : Environment c)
    (input : Nat → Input) (T t position : Nat) (ht : t ≤ T)
    (hp : position < 2*busCount c.source) (value : TV)
    (present : observe (execute c environment input T) (position+1) t = some value) :
    value.ty = { w := outputWidth c.source } ∧
      value.bits < 2 ^ outputWidth c.source ∧ value.val = (value.bits : Int) := by
  rw [public_data c environment input T t position ht hp] at present
  exact split_word_shape _ _ _ _ present

/-- A mismatched inherited floating child remains observable: a source splitter
lane requiring more bits than the actual core bus is absent in this model. -/
theorem undersized_core_lane_absent (c : Config) (environment : Environment c)
    (input : Nat → Input) (T t position : Nat) (ht : t ≤ T)
    (hp : position < 2*busCount c.source)
    (hw : (coreType c).w < (position/2+1)*outputWidth c.source) :
    observe (execute c environment input T) (position+1) t = none := by
  rw [public_data c environment input T t position ht hp]
  simp [splitWord, Nat.not_le.mpr hw]

theorem public_lane_presence (c : Config) (environment : Environment c)
    (input : Nat → Input) (T t position : Nat) (ht : t ≤ T) (hp : position < 2*busCount c.source) :
    (observe (execute c environment input T) (position+1) t).isSome =
      decide ((position/2+1)*outputWidth c.source ≤ (coreType c).w) := by
  rw [public_data c environment input T t position ht hp]
  exact split_word_presence _ _ _

def WidthCompatible (c : Config) : Prop :=
  (coreType c).w = busCount c.source * outputWidth c.source

theorem split_word_field (N width lane : Nat) (hl : lane < N) (word : TV)
    (hw : word.ty.w = N*width) :
    splitWord width lane word =
      some ⟨{ w := width }, Casper.field (List.replicate N width) word.bits lane⟩ := by
  have fits : (lane+1)*width ≤ word.ty.w := by
    rw [hw]
    exact Nat.mul_le_mul_right width (Nat.succ_le_of_lt hl)
  rw [splitWord, if_pos fits, ← Casper.sliceMSB_eq_field, hw]
  simp [Casper.sliceMSB, List.sum_replicate, List.take_replicate,
    Nat.min_eq_left (Nat.le_of_lt hl), List.getElem?_replicate, hl]

/-- Width-compatible resolved configurations produce every data lane at every
clock; startup bits still have the independent child memory meaning. -/
theorem public_data_field (c : Config) (environment : Environment c)
    (input : Nat → Input) (compatible : WidthCompatible c)
    (T t position : Nat) (ht : t ≤ T) (hp : position < 2*busCount c.source) :
    observe (execute c environment input T) (position+1) t =
      some ⟨{ w := outputWidth c.source },
        Casper.field (List.replicate (busCount c.source) (outputWidth c.source))
          (specifiedData c
            (BiplexCoreFamily.execute c.core environment (coreInput c.source input))
            (selectedHalf position) t) (position/2)⟩ := by
  rw [public_data c environment input T t position ht hp]
  exact split_word_field _ _ _ (by omega) _ compatible

theorem packing_recovers_input_event (c : Config) (input : Nat → Input)
    (t lane : Nat) (second : Bool) (hl : lane < busCount c.source) :
    Casper.field ((inputWords c.source (input t) second).map (·.ty.w))
      (packedWord c.source (input t) second).bits lane =
      (inputWord c.source (input t) (2*lane+parityOffset second)).bits := by
  have h := busCreate_word_pack (inputWords c.source (input t) second)
    (input_words_legal c (input t) second)
  have hk := h.2.2.1 lane (by simp [inputWords, hl])
  simpa [packedWord, inputWords, hl] using hk

/-- Parity and packed-lane coding is invertible before considering payloads. -/
theorem lane_codec (lane : Nat) (second : Bool) :
    selectedHalf (2*lane+parityOffset second) = second ∧
      (2*lane+parityOffset second)/2 = lane := by
  cases second <;> constructor <;> simp [selectedHalf, parityOffset] <;> omega

abbrev PackedEvent (lanes s : Nat) := Fin lanes × (Nat × Event s)

def routePackedEvent {lanes s : Nat} (event : PackedEvent lanes s) : PackedEvent lanes s :=
  (event.1, routeFrameEvent event.2)

theorem routePackedEvent_involutive {lanes s : Nat} (event : PackedEvent lanes s) :
    routePackedEvent (routePackedEvent event) = event := by
  cases event
  simp [routePackedEvent, routeFrameEvent_involutive]

/-- The packed lane and frame are retained. This is a bijection of identities,
so equal numeric payloads cannot conceal duplication, loss or a lane exchange. -/
theorem routePackedEvent_bijective (lanes s : Nat) :
    Function.Bijective (@routePackedEvent lanes s) := by
  constructor
  · intro a b h
    have he := congrArg (@routePackedEvent lanes s) h
    simpa only [routePackedEvent_involutive] using he
  · intro event
    exact ⟨routePackedEvent event, routePackedEvent_involutive event⟩

/-- The conditional frame bridge names the derived core-side service explicitly.
It proves the actual public sample, without asserting such service for arbitrary
root controls. Both reordered lanes use a common service window. -/
theorem core_serviced_public_event (c : Config) (environment : Environment c)
    (input : Nat → Input) (hn : 0 < (unscramblerParameters c.source).FFTSize)
    (s : Nat) (hsize : (unscramblerParameters c.source).FFTSize = s+1)
    (T marker frame lane : Nat) (hl : lane < busCount c.source) (event : Event s)
    (hr : ∀ t, marker ≤ t → t ≤ T →
      coreSync (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) t =
        syncImpulse marker t)
    (service : Service (unscramblerParameters c.source)
      (coreEnable (BiplexCoreFamily.execute c.core environment (coreInput c.source input))) marker T)
    (ht : Casper.BiplexCplxUnscrambler.Storage.outputFrameStart
      (unscramblerParameters c.source) c.source.storageBram marker +
      frame*2^(unscramblerParameters c.source).FFTSize + eventTime event ≤ T) :
    let trace := BiplexCoreFamily.execute c.core environment (coreInput c.source input)
    let time := Casper.BiplexCplxUnscrambler.Storage.outputFrameStart
      (unscramblerParameters c.source) c.source.storageBram marker +
      frame*2^(unscramblerParameters c.source).FFTSize + eventTime event
    observe (execute c environment input T) (2*lane+parityOffset event.lane+1) time =
      splitWord (outputWidth c.source) lane
        ⟨coreType c, sourceEventValue (unscramblerParameters c.source) marker frame
          (coreData trace false) (coreData trace true) (routeEvent event)⟩ := by
  dsimp only
  let trace := BiplexCoreFamily.execute c.core environment (coreInput c.source input)
  let time := Casper.BiplexCplxUnscrambler.Storage.outputFrameStart
    (unscramblerParameters c.source) c.source.storageBram marker +
    frame*2^(unscramblerParameters c.source).FFTSize + eventTime event
  have hp : 2*lane+parityOffset event.lane < 2*busCount c.source := by
    cases event.lane <;> simp [parityOffset] <;> omega
  have hv := public_data c environment input T time (2*lane+parityOffset event.lane) ht hp
  rw [(lane_codec lane event.lane).1, (lane_codec lane event.lane).2] at hv
  have ha := unscrambler_data c trace T time ht event.lane
  have hb := Casper.BiplexCplxUnscrambler.Storage.serviced_event_delivery
    (unscramblerParameters c.source) hn c.source.storageBram s hsize
    (childInputs c trace T) T marker frame (coreType c) (coreSync trace) (coreEnable trace)
    (coreData trace false) (coreData trace true) (child_inputs_legal c trace T) hr service event ht
  have he : specifiedData c trace event.lane time =
      sourceEventValue (unscramblerParameters c.source) marker frame
        (coreData trace false) (coreData trace true) (routeEvent event) :=
    congrArg TV.bits (Option.some.inj (ha.symm.trans hb))
  exact hv.trans (congrArg (fun bits => splitWord (outputWidth c.source) lane ⟨coreType c, bits⟩) he)

/-- A finite physical input history starting at a marker. Clocks before it are free. -/
def Window (marker T : Nat) (signal pattern : Nat → Bool) : Prop :=
  ∀ k, marker + k ≤ T → signal (marker + k) = pattern k

private theorem delayed_window {marker T : Nat} {signal pattern : Nat → Bool}
    (delay : Nat) (h : Window marker T signal pattern) :
    Window (marker + delay) T (FftStageNFamily.clockDelay delay signal false) pattern := by
  intro k hk
  rw [show marker + delay + k = marker + k + delay by omega]
  exact (Casper.ButterflyDirectFamily.pipeline_delivery delay signal false (marker+k)).trans (h k (by omega))

/-- After a reload, a continuously enabled depth-d counter first reports one
at offset d. A later root marker therefore does not need a power-up premise. -/
private theorem counter_window (depth marker T : Nat) (hd : 0 < depth)
    (rst en : Nat → Bool) (hr : Window marker T rst (syncImpulse 0))
    (he : Window marker T en (fun _ => true)) :
    Window (marker + depth) T
      (fun t => decide (FftStageNFamily.syncCounter depth rst en t = 1)) (syncImpulse 0) := by
  have count : ∀ k, marker+1+k ≤ T →
      FftStageNFamily.syncCounter depth rst en (marker+1+k) = depth-k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have reset := hr 0 (by omega)
      have enabled : en marker = true := by simpa using he 0 (by omega)
      simp [FftStageNFamily.syncCounter, show rst marker = true by simpa [syncImpulse] using reset, enabled]
    | succ k ih =>
      intro hk
      have r : rst (marker+1+k) = false := by
        have h := hr (k+1) (by omega)
        rw [show marker + (k + 1) = marker + 1 + k by omega] at h
        simpa [syncImpulse] using h
      have e : en (marker+1+k) = true := by
        have h := he (k+1) (by omega)
        rw [show marker + (k + 1) = marker + 1 + k by omega] at h
        exact h
      rw [show marker+1+(k+1) = (marker+1+k)+1 by omega,
        FftStageNFamily.syncCounter, r, Bool.false_and, if_neg (by decide : false ≠ true), if_pos e, ih (by omega)] <;> omega
  intro k hk
  have n := count (depth-1+k) (by omega)
  rw [show marker+1+(depth-1+k) = marker+depth+k by omega] at n
  change decide (FftStageNFamily.syncCounter depth rst en (marker+depth+k) = 1) = decide (k = 0)
  rw [n]
  by_cases hz : k = 0
  · subst k
    simp [show depth - (depth-1) = 1 by omega]
  · simp [hz, show depth - (depth-1+k) ≠ 1 by omega]

def counterMarker (stage : BiplexCoreFamily.StageConfig) (marker : Nat) : Nat :=
  marker + (stage.fan + stage.bram) + FftStageNFamily.syncMuxLatency stage

def frontMarker (stage : BiplexCoreFamily.StageConfig) (marker : Nat) : Nat :=
  counterMarker stage marker + stage.depth + (if stage.source.async then stage.fan+stage.bram else 0)

private theorem front_windows (stage : BiplexCoreFamily.StageConfig)
    (input : Nat → FftStageNFamily.Input) (marker T : Nat)
    (hr : Window marker T (fun t => (input t).sync) (syncImpulse 0))
    (he : Window marker T (FftStageNFamily.inputEnable stage input) (fun _ => true)) :
    Window (frontMarker stage marker) T (FftStageNFamily.syncToButterfly stage input) (syncImpulse 0) ∧
    Window (frontMarker stage marker) T (FftStageNFamily.enableToButterfly stage input) (fun _ => true) := by
  let m := counterMarker stage marker
  have reset : Window m T (FftStageNFamily.syncToDelay stage input) (syncImpulse 0) :=
    delayed_window (FftStageNFamily.syncMuxLatency stage) (delayed_window (stage.fan+stage.bram) hr)
  have en : Window m T (FftStageNFamily.muxEnable stage input) (fun _ => true) := by
    by_cases ha : stage.source.async = true
    · simpa only [m, counterMarker, FftStageNFamily.syncMuxLatency, FftStageNFamily.muxEnable,
        FftStageNFamily.frontEnable, if_pos ha] using
        delayed_window stage.mux (delayed_window (stage.fan+stage.bram) he)
    · simp [Window, FftStageNFamily.muxEnable, if_neg ha]
  have due := counter_window stage.depth m T stage.positiveDepth _ _ reset en
  have active : Window (m+stage.depth) T (FftStageNFamily.muxEnable stage input) (fun _ => true) := by
    intro k hk
    simpa only [Nat.add_assoc] using en (stage.depth+k) (by omega)
  by_cases ha : stage.source.async = true
  · have gated : Window (m+stage.depth) T
        (fun t => FftStageNFamily.asyncDue (FftStageNFamily.syncCounter stage.depth
          (FftStageNFamily.syncToDelay stage input) (FftStageNFamily.muxEnable stage input))
          (FftStageNFamily.syncToDelay stage input) (FftStageNFamily.muxEnable stage input) t &&
          FftStageNFamily.muxEnable stage input t) (syncImpulse 0) := by
      intro k hk
      have pos := stage.positiveDepth
      have prev := en (stage.depth + k - 1) (by omega)
      have now := due k hk
      dsimp only
      rw [FftStageNFamily.async_due_history, active k hk, Bool.and_true]
      rw [show m + stage.depth + k = m + (stage.depth + k - 1) + 1 by omega] at now ⊢
      rw [FftStageNFamily.asyncDueSpec, prev, Bool.true_and, ← FftStageNFamily.sync_history_contract]
      exact now
    constructor
    · simpa only [frontMarker, FftStageNFamily.syncToButterfly, if_pos ha, m] using
        delayed_window (stage.fan+stage.bram) gated
    · simpa only [frontMarker, FftStageNFamily.enableToButterfly, if_pos ha, m] using
        delayed_window (stage.fan+stage.bram) active
  · constructor
    · simpa only [frontMarker, FftStageNFamily.syncToButterfly, if_neg ha, Nat.add_zero, m] using due
    · simp [Window, FftStageNFamily.enableToButterfly, if_neg ha]

/-- Stage and cascade markers use the control latency, including the twiddle.
A retained fixed-point pipeline can have a different numerical latency. -/
def stageMarker (stage : BiplexCoreFamily.StageConfig)
    (coeff : BiplexCoreFamily.StageCoefficients stage) (marker : Nat) : Nat :=
  frontMarker stage marker + Casper.ButterflyDirectFamily.twiddleLatency stage.butterfly coeff +
    Casper.ButterflyDirectFamily.controlTailCycles stage.butterfly

def cascadeMarker : {stages : List BiplexCoreFamily.StageConfig} →
    BiplexCoreFamily.Environment stages → Nat → Nat
  | _, .nil, marker => marker
  | _, @BiplexCoreFamily.Environment.cons stage _ _ coeff tail, marker =>
      cascadeMarker tail (stageMarker stage coeff marker)

def TraceService (async : Bool) (trace : BiplexCoreFamily.Trace) (marker T : Nat) : Prop :=
  Window marker T (coreSync trace) (syncImpulse 0) ∧
    (async = true → Window marker T (coreEnable trace) (fun _ => true))

private theorem stage_service (stage : BiplexCoreFamily.StageConfig)
    (policy : BiplexCoreFamily.StagePolicy) (coeff : BiplexCoreFamily.StageCoefficients stage)
    (async : Bool) (shift : Nat → Nat) (prev : BiplexCoreFamily.Trace) (marker T : Nat)
    (mode : stage.source.async = async) (h : TraceService async prev marker T) :
    TraceService async (BiplexCoreFamily.executeStage stage policy coeff async shift prev)
      (stageMarker stage coeff marker) T := by
  let input := BiplexCoreFamily.connect async shift prev.values
  have en : Window marker T (FftStageNFamily.inputEnable stage input) (fun _ => true) := by
    intro k hk
    by_cases ha : async = true
    · simpa only [input, FftStageNFamily.inputEnable, BiplexCoreFamily.connect,
        coreEnable, if_pos (mode.trans ha), if_pos ha] using h.2 ha k hk
    · simp only [FftStageNFamily.inputEnable, mode, if_neg ha]
  obtain ⟨pulse, active⟩ := front_windows stage input marker T h.1 en
  let bf := stage.butterfly
  let bi := FftStageNFamily.butterflyInput (FftStageNFamily.executeFront stage policy input)
  let d := Casper.ButterflyDirectFamily.twiddleLatency bf coeff
  let tail := Casper.ButterflyDirectFamily.controlTailCycles bf
  have deliver (k : Nat) (hk : stageMarker stage coeff marker+k ≤ T) :
      let t := stageMarker stage coeff marker+k
      let v := (FftStageNFamily.execute stage policy coeff input t)
      v.sync = some (syncImpulse 0 k) ∧
        v.valid = (if async then some (some true) else none) := by
    let u := frontMarker stage marker+k
    have ut : u ≤ T := by
      dsimp only [stageMarker] at hk
      dsimp only [u]
      omega
    have tw := Casper.ButterflyDirectFamily.twiddle_delivery_sidebands bf coeff bi u
    have out := Casper.ButterflyDirectFamily.sideband_delivery bf bi
      (Casper.ButterflyDirectFamily.executeTwiddle bf coeff bi) (u+d)
    have hs : (bi u).sync = syncImpulse 0 k := pulse k ut
    have hv : (bi u).enable = true := active k ut
    have hb : bf.source.async = async := (BiplexCoreFamily.stage_butterfly_async stage).trans mode
    have time : stageMarker stage coeff marker+k = u+d+tail := by
      simp only [stageMarker, u, d, tail, bf]
      omega
    dsimp only
    rw [time]
    constructor
    · exact out.1.trans (tw.1.trans (congrArg some hs))
    · have valid : (Casper.ButterflyDirectFamily.executeTwiddle bf coeff bi (u+d)).valid =
          (if async then some (some true) else none) := by
        simpa only [hb, hv] using tw.2
      refine out.2.trans ?_
      rw [hb, valid] <;> cases async <;> rfl
  constructor
  · intro k hk
    exact congrArg (fun b : Option Bool => b.getD false) (deliver k hk).1
  · intro ha k hk
    have v := (deliver k hk).2.trans (show
      (if async then some (some true) else none) = some (some true) by simp [ha])
    exact congrArg (fun b : Option (Option Bool) => (b.getD none).getD false) v

private theorem cascade_service {stages : List BiplexCoreFamily.StageConfig}
    (env : BiplexCoreFamily.Environment stages) (async : Bool) (shift : Nat → Nat)
    (T : Nat) : (∀ stage ∈ stages, stage.source.async = async) →
    ∀ prev marker, TraceService async prev marker T →
      TraceService async (BiplexCoreFamily.cascade env async shift prev) (cascadeMarker env marker) T := by
  induction env with
  | nil => intro _ prev marker h; exact h
  | @cons stage rest policy coeff tail ih =>
    intro modes prev marker h
    exact ih (fun child hc => modes child (List.mem_cons_of_mem stage hc)) _ _
      (stage_service stage policy coeff async shift prev marker T (modes stage (by simp)) h)

/-- The only waveform premises concern the physical root sync and enable. -/
def RootService (p : Parameters) (input : Nat → Input) (marker T : Nat) : Prop :=
  Window marker T (fun t => (input t).sync) (syncImpulse 0) ∧
    (p.async = true → Window marker T (fun t => (input t).enable) (fun _ => true)) ∧
    (p.async = false → p.syncEnableDefault = true)

def coreMarker (c : Config) (env : Environment c) (root : Nat) : Nat :=
  cascadeMarker (BiplexCoreFamily.normalizeEnvironment c.core.source.nInputs.toNat env) root

theorem disabled_sync_constant (p : Parameters) (input : Nat → Input) (root T : Nat)
    (ha : p.async = false) (hc : p.syncEnableDefault = false) :
    ¬ RootService p input root T := by
  intro h
  have he := h.2.2 ha
  rw [hc] at he
  contradiction

theorem root_service (c : Config) (env : Environment c) (input : Nat → Input)
    (root T : Nat) (h : RootService c.source input root T) :
    let trace := BiplexCoreFamily.execute c.core env (coreInput c.source input)
    let marker := coreMarker c env root
    (∀ t, marker ≤ t → t ≤ T → coreSync trace t = syncImpulse marker t) ∧
    Service (unscramblerParameters c.source) (coreEnable trace) marker T := by
  have mode : c.core.source.async = c.source.async := congrArg BiplexCoreFamily.Parameters.async c.core_source
  have uns : (unscramblerParameters c.source).async = c.source.async := by
    cases ha : c.source.async <;>
      simp [unscramblerParameters, unscramblerRaw, Casper.BiplexCplxUnscrambler.normalized, ha]
  let packed := coreInput c.source input
  have seed : TraceService c.core.source.async (BiplexCoreFamily.seedTrace c.core.source packed) root T := by
    refine ⟨h.1, ?_⟩
    intro ha k hk
    have hw := mode.symm.trans ha
    simpa [coreEnable, BiplexCoreFamily.seedTrace, BiplexCoreFamily.seedValues, packed,
      coreInput, ha, hw] using h.2.1 hw k hk
  have serviced : TraceService c.core.source.async (BiplexCoreFamily.execute c.core env packed)
      (coreMarker c env root) T :=
    cascade_service (BiplexCoreFamily.normalizeEnvironment c.core.source.nInputs.toNat env)
      c.core.source.async (fun t => (packed t).shift) T c.core.stage_async _ root seed
  constructor
  · intro t hm ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    simpa [syncImpulse] using serviced.1 k ht
  · constructor
    · intro ha
      exact h.2.2 (uns.symm.trans ha)
    · intro ha t hm ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact serviced.2 (mode.trans (uns.symm.trans ha)) k ht

def frameClock (c : Config) (env : Environment c) (root frame offset : Nat) : Nat :=
  Casper.BiplexCplxUnscrambler.Storage.outputFrameStart (unscramblerParameters c.source)
    c.source.storageBram (coreMarker c env root) + frame*2^(unscramblerParameters c.source).FFTSize + offset

/-- Delivery at all aligned frame positions, from a finite root service interval. -/
theorem serviced_public_event (c : Config) (env : Environment c) (input : Nat → Input)
    (hn : 0 < (unscramblerParameters c.source).FFTSize) (s : Nat)
    (hsize : (unscramblerParameters c.source).FFTSize = s+1)
    (T root frame lane : Nat) (hl : lane < busCount c.source) (event : Event s)
    (h : RootService c.source input root T) (ht : frameClock c env root frame (eventTime event) ≤ T) :
    let trace := BiplexCoreFamily.execute c.core env (coreInput c.source input)
    observe (execute c env input T) (2*lane+parityOffset event.lane+1)
      (frameClock c env root frame (eventTime event)) =
      splitWord (outputWidth c.source) lane ⟨coreType c,
        sourceEventValue (unscramblerParameters c.source) (coreMarker c env root) frame
          (coreData trace false) (coreData trace true) (routeEvent event)⟩ := by
  obtain ⟨hr, he⟩ := root_service c env input root T h
  exact core_serviced_public_event c env input hn s hsize T _ frame lane hl event hr he ht

/-- The same input-frame permutation handles short and long transforms. -/
def frameBits (c : Config) (trace : BiplexCoreFamily.Trace) (marker frame : Nat)
    {s : Nat} (e : Event s) : Nat :=
  let p := unscramblerParameters c.source
  sourceEventValue p marker frame (coreData trace false) (coreData trace true) (routeEvent e)

def PublicFrame (c : Config) (env : Environment c) (input : Nat → Input)
    (s T root frame : Nat) : Prop :=
  ∀ (lane : Fin (busCount c.source)) (e : Event s),
    let trace := BiplexCoreFamily.execute c.core env (coreInput c.source input)
    observe (execute c env input T) (2*lane.val+parityOffset e.lane+1)
      (frameClock c env root frame (eventTime e)) =
      some ⟨{ w := outputWidth c.source }, Casper.field (List.replicate (busCount c.source)
        (outputWidth c.source)) (frameBits c trace (coreMarker c env root) frame e) lane.val⟩

/-- One finite root interval suffices for the entire public frame, on every
packed lane and both halves. Compatible widths give actual present words. -/
theorem serviced_public_frame (c : Config) (env : Environment c) (input : Nat → Input)
    (compatible : WidthCompatible c) (s : Nat) (hsize : (unscramblerParameters c.source).FFTSize = s+1)
    (T root frame : Nat) (h : RootService c.source input root T)
    (finish : frameClock c env root frame (2^(unscramblerParameters c.source).FFTSize-1) ≤ T)
    : PublicFrame c env input s T root frame := by
  intro lane e
  have bound : eventTime e < 2^(unscramblerParameters c.source).FFTSize := by
    simpa only [hsize] using eventTime_lt e
  have clock : frameClock c env root frame (eventTime e) ≤ T := by
    unfold frameClock at finish ⊢
    omega
  have sample := serviced_public_event c env input (unscrambler_positive c) s hsize T root frame
    lane.val lane.isLt e h clock
  exact sample.trans (split_word_field _ _ _ lane.isLt _ compatible)

end Casper.Blocks.FftBiplexFamily
