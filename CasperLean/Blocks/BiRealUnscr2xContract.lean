import CasperLean.Core.Ports
import CasperLean.Blocks.BiRealUnscr2xModel

/-! Independent public equations: clock subtraction, latest enabled event, and
unwrapped service counts. The specification never calls the parent state
machine or either child executor. Child wire contracts include independent
latest-write memory equations and are discharged by the main theorem. -/
namespace Casper.BiRealUnscr2x

def clockOptionDelay (d : Nat) (signal : Nat → Option α) (t : Nat) : Option α :=
  if d ≤ t then signal (t-d) else none

def counterSpec (c : Config) (even : Nat → ReorderFamily.Output) (t : Nat) : Nat :=
  serviceCountFrom (counterEnable c even) (restartEpoch (counterReset c even) t) t % period c

def oddSpec (c : Config) (odd : Nat → ReorderFamily.Output) (t : Nat) : Option BusEvent :=
  (latestEnabled (oddEnable c odd) t).map (fun k => outputEvent c true (odd k))

def selectedSpec (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) : Option BusEvent :=
  if counterSpec c even t = 0 then some (outputEvent c false (even t)) else oddSpec c odd t

def pairSpec (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    Option (BusEvent × BusEvent) :=
  (selectedSpec c even odd t).map (fun b => (outputEvent c false (even t), b))

def formula (c : Config) (pair : BusEvent × BusEvent) : Blocks.HilbertFamily.Outputs Int c.lanes :=
  Blocks.HilbertFamily.fixedFormula (Blocks.HilbertFamily.halfRange (c.width-1)) (decodePair c pair)

def dataSpec (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    Option (Blocks.HilbertFamily.Outputs Int c.lanes) :=
  if c.lanes = 0 then none else
    (clockOptionDelay (latency c) (pairSpec c even odd) t).map (formula c)

def parentSpec (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) : Output c.lanes :=
  { data := dataSpec c even odd t,
    pol13 := (dataSpec c even odd t).map (fun out => packWord c out.even),
    pol24 := (dataSpec c even odd t).map (fun out => packWord c out.odd),
    syncOut := clockOptionDelay (latency c) (fun k => some (counterReset c even k)) t,
    dvalid := if c.async then clockOptionDelay (latency c) (fun k => some (even k).valid) t
      else none,
    origins := (clockOptionDelay (latency c) (pairSpec c even odd) t).map originPair }

theorem count_refines (c : Config) (even : Nat → ReorderFamily.Output) (t : Nat) :
    count c even t = counterSpec c even t := counter_contract _ _ _ _

theorem odd_delay_refines (c : Config) (odd : Nat → ReorderFamily.Output) (t : Nat) :
    oddDelay c odd t = oddSpec c odd t := by
  unfold oddDelay oddSpec
  rw [enabledCell_contract]
  cases latestEnabled (oddEnable c odd) t <;> rfl

theorem selected_refines (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    selected c even odd t = selectedSpec c even odd t := by
  simp only [selected, selectedSpec, count_refines, odd_delay_refines]

theorem joined_refines (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    joined c even odd t = Blocks.HilbertFamily.pipeline 1 (pairSpec c even odd) t := by
  simp only [joined, evenDelay, muxDelay, Blocks.HilbertFamily.pipeline_formula]
  split
  · simp only [pairOptions, selected_refines, pairSpec]
    cases selectedSpec c even odd (t-1) <;> rfl
  · rfl

theorem hilbert_input_refines (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    hilbertInput c even odd t =
      Blocks.HilbertFamily.pipeline 1 (fun s => (pairSpec c even odd s).map (decodePair c)) t := by
  simp only [hilbertInput, joined_refines, Blocks.HilbertFamily.pipeline_map]

theorem delayed_pair_refines (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    Blocks.HilbertFamily.pipeline (c.addLatency+c.convLatency) (joined c even odd) t =
      clockOptionDelay (latency c) (pairSpec c even odd) t := by
  have hj : joined c even odd = Blocks.HilbertFamily.pipeline 1 (pairSpec c even odd) := by
    funext s
    exact joined_refines c even odd s
  rw [hj, Blocks.HilbertFamily.pipeline_cascade, Blocks.HilbertFamily.pipeline_formula]
  simp [clockOptionDelay, latency, Nat.add_comm, Nat.add_assoc]

theorem parent_data_refines (c : Config) (hn : c.lanes ≠ 0)
    (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    (parentRun c even odd t).data = (parentSpec c even odd t).data := by
  change Blocks.HilbertFamily.Graph.fixedHistory (hilbertConfig c) (hilbertInput c even odd) t = _
  apply Eq.trans (Blocks.HilbertFamily.Graph.fixed_history_bridge (hilbertConfig c)
    hn rfl (hilbertInput c even odd) t)
  apply Eq.trans (Blocks.HilbertFamily.fixed_history_contract (hilbertConfig c)
    (hilbertInput c even odd) (hilbert_input_legal c even odd) t)
  change (if c.lanes = 0 then none else
    if c.addLatency+c.convLatency ≤ t then
      (hilbertInput c even odd (t-(c.addLatency+c.convLatency))).map
        (Blocks.HilbertFamily.fixedFormula (Blocks.HilbertFamily.halfRange (c.width-1)))
    else none) = _
  rw [ite_eq_right hn]
  change _ = if c.lanes = 0 then none else
    (clockOptionDelay (latency c) (pairSpec c even odd) t).map (formula c)
  rw [ite_eq_right hn]
  have hd := congrArg (fun value => value.map (formula c)) (delayed_pair_refines c even odd t)
  rw [Blocks.HilbertFamily.pipeline_formula] at hd
  rw [← hd]
  split
  · simp only [hilbertInput, Option.map_map, Function.comp_def]
    rfl
  · rfl

theorem parent_refines (c : Config) (hn : c.lanes ≠ 0)
    (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    parentRun c even odd t = parentSpec c even odd t := by
  have hd : parentData c even odd t = dataSpec c even odd t :=
    parent_data_refines c hn even odd t
  simp only [parentRun, parentSpec, hd]
  rw [delayed_pair_refines]
  simp only [Blocks.HilbertFamily.pipeline_formula, clockOptionDelay]

structure Wires (c : Config) where
  even : ReorderFamily.WireTrace
  odd : ReorderFamily.WireTrace
  count : Nat → Nat
  delayedOdd : Nat → Option BusEvent
  output : Nat → Output c.lanes

structure FamilyContract (c : Config) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (w : Wires c) : Prop where
  evenChild : ReorderFamily.TraceContract c.even (childInput c x false) (childInitial ei) w.even
  oddChild : ReorderFamily.TraceContract c.odd (childInput c x true) (childInitial oi) w.odd
  counter : ∀ t, w.count t = counterSpec c w.even.output t
  oddRegister : ∀ t, w.delayedOdd t = oddSpec c w.odd.output t
  publicOutputs : ∀ t, w.output t = parentSpec c w.even.output w.odd.output t

def executionWires (c : Config) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) : Wires c :=
  { even := ReorderFamily.executionWires c.even (childInput c x false) (childInitial ei),
    odd := ReorderFamily.executionWires c.odd (childInput c x true) (childInitial oi),
    count := count c (evenOutput c x ei),
    delayedOdd := oddDelay c (oddOutput c x oi),
    output := run c x ei oi }

/-- Every internal child equation, parent state equation and public output is
proved for all finite clocks of every input history. There is no correctness
premise for a child and no premise containing a desired output. -/
theorem family_contract (c : Config) (hn : c.lanes ≠ 0) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) :
    FamilyContract c x ei oi (executionWires c x ei oi) where
  evenChild := ReorderFamily.circuit_refines_source _ _ _
  oddChild := ReorderFamily.circuit_refines_source _ _ _
  counter := count_refines c (evenOutput c x ei)
  oddRegister := odd_delay_refines c (oddOutput c x oi)
  publicOutputs := parent_refines c hn (evenOutput c x ei) (oddOutput c x oi)

theorem synchronous_no_dvalid (c : Config) (ha : c.async = false) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (t : Nat) : (run c x ei oi t).dvalid = none := by
  simp [run, parentRun, ha]

theorem async_valid_delivery (c : Config) (ha : c.async = true) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (s : Nat) :
    (run c x ei oi (s + ReorderFamily.outputDelay c.even + latency c)).dvalid = some (x s).en := by
  simp only [run, parentRun, ha, ite_true, Blocks.HilbertFamily.pipeline_formula]
  have ht : latency c ≤ s + ReorderFamily.outputDelay c.even + latency c := by omega
  rw [ite_eq_left ht]
  have hs : s + ReorderFamily.outputDelay c.even + latency c - latency c =
      s + ReorderFamily.outputDelay c.even := by omega
  rw [hs]
  unfold evenOutput
  rw [ReorderFamily.public_valid_exact]
  simp [ReorderFamily.clockDelay, childInput, inputEnable, ha]

theorem async_unbounded_progress (c : Config) (ha : c.async = true) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word)
    (service : ∀ n, ∃ s, n ≤ s ∧ (x s).en = true) :
    ∀ n, ∃ t, n ≤ t ∧ (run c x ei oi t).dvalid = some true := by
  intro n
  obtain ⟨s, hns, hs⟩ := service n
  refine ⟨s + ReorderFamily.outputDelay c.even + latency c, by omega, ?_⟩
  rw [async_valid_delivery c ha x ei oi s, hs]

theorem data_origin_alignment (c : Config) (hn : c.lanes ≠ 0)
    (even odd : Nat → ReorderFamily.Output) (s : Nat) (pair : BusEvent × BusEvent)
    (hp : pairSpec c even odd s = some pair) :
    (parentRun c even odd (s+latency c)).data = some (formula c pair) ∧
    (parentRun c even odd (s+latency c)).origins = some (originPair pair) := by
  rw [parent_refines c hn]
  simp [parentSpec, dataSpec, clockOptionDelay, hn, hp]

theorem exact_numerical_formula (c : Config) (pair : BusEvent × BusEvent) :
    Blocks.HilbertFamily.FixedContract (Blocks.HilbertFamily.halfRange (c.width-1))
      (decodePair c pair) (formula c pair) := by
  have h := Blocks.HilbertFamily.fixed_numerical_contract
    (Blocks.HilbertFamily.halfRange (c.width-1))
    (Blocks.HilbertFamily.halfRange_positive (c.width-1))
    (decodePair c pair) (decoded_frame_legal c pair)
  rw [Blocks.HilbertFamily.fixed_sample_contract _ _ (decoded_frame_legal c pair)] at h
  exact h

theorem conversion_signed_range (h z y : Int)
    (hc : Blocks.HilbertFamily.ConvertSpec h z y) :
    Blocks.HilbertFamily.SignedRange h y := by
  obtain ⟨rounded, _, wrapped⟩ := hc
  exact wrapped.1

theorem formula_ranges (c : Config) (pair : BusEvent × BusEvent) (i : Fin c.lanes) :
    ComplexRange (Blocks.HilbertFamily.halfRange (c.width-1)) ((formula c pair).even i) ∧
    ComplexRange (Blocks.HilbertFamily.halfRange (c.width-1)) ((formula c pair).odd i) := by
  have h := exact_numerical_formula c pair i
  exact ⟨⟨conversion_signed_range _ _ _ h.1, conversion_signed_range _ _ _ h.2.1⟩,
    ⟨conversion_signed_range _ _ _ h.2.2.1, conversion_signed_range _ _ _ h.2.2.2⟩⟩

theorem packWord_contract (c : Config) (hw : 0 < c.width)
    (values : Fin c.lanes → Blocks.HilbertFamily.Complex Int)
    (hv : ∀ i, ComplexRange (Blocks.HilbertFamily.halfRange (c.width-1)) (values i)) :
    CanonicalWord c (packWord c values) ∧
    unpackComplex c.width c.lanes (packWord c values).bits = List.ofFn values := by
  have hl : ∀ value ∈ List.ofFn values,
      ComplexRange (Blocks.HilbertFamily.halfRange (c.width-1)) value := by
    intro value h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact hv i
  constructor
  · refine ⟨rfl, rfl, rfl, ?_⟩
    simpa [packWord] using packComplex_bound c.width (List.ofFn values) hw hl
  · simpa [packWord] using unpackComplex_packComplex c.width (List.ofFn values) hw hl

theorem packed_component_roundtrip (c : Config) (hw : 0 < c.width)
    (values : Fin c.lanes → Blocks.HilbertFamily.Complex Int)
    (hv : ∀ i, ComplexRange (Blocks.HilbertFamily.halfRange (c.width-1)) (values i))
    (i : Fin c.lanes) :
    decodeBus c (packWord c values) i = values i := by
  have hl : ∀ value ∈ List.ofFn values,
      ComplexRange (Blocks.HilbertFamily.halfRange (c.width-1)) value := by
    intro value h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact hv j
  have hi : i.val < (List.ofFn values).length := by simp
  have hr := packComplex_real_component c.width (List.ofFn values) hw hl i.val hi
  have hm := packComplex_imag_component c.width (List.ofFn values) hw hl i.val hi
  have hr' : component c (packWord c values) i false = (values i).re := by
    simpa [component, packWord] using hr
  have hm' : component c (packWord c values) i true = (values i).im := by
    simpa [component, packWord] using hm
  cases h : values i
  simp_all [decodeBus]

theorem formula_packing (c : Config) (hw : 0 < c.width) (pair : BusEvent × BusEvent) :
    CanonicalWord c (packWord c (formula c pair).even) ∧
    CanonicalWord c (packWord c (formula c pair).odd) ∧
    unpackComplex c.width c.lanes (packWord c (formula c pair).even).bits =
      List.ofFn (formula c pair).even ∧
    unpackComplex c.width c.lanes (packWord c (formula c pair).odd).bits =
      List.ofFn (formula c pair).odd := by
  have he := packWord_contract c hw (formula c pair).even (fun i => (formula_ranges c pair i).1)
  have ho := packWord_contract c hw (formula c pair).odd (fun i => (formula_ranges c pair i).2)
  exact ⟨he.1, ho.1, he.2, ho.2⟩

theorem resolved_family_contract (p : Parameters) (c : Config)
    (hc : resolve p = .circuit c) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) :
    FamilyContract c x ei oi (executionWires c x ei oi) :=
  family_contract c (Nat.ne_of_gt (positive_dimensions p c hc).2.2.2.1) x ei oi

theorem capture_clock_injective (c : Config) (s u : Nat)
    (h : s+latency c = u+latency c) : s = u := by omega

theorem enabled_present_after (enable : Nat → Bool) (values : Nat → α)
    (s : Nat) (hs : enable s = true) (u : Nat) :
    ∃ value, enabledCell enable (fun t => some (values t)) (s+1+u) = some value := by
  induction u with
  | zero => exact ⟨values s, by simp [enabledCell, hs]⟩
  | succ u ih =>
    obtain ⟨value, hv⟩ := ih
    have ht : s+1+(u+1) = (s+1+u)+1 := by omega
    rw [ht, enabledCell]
    cases he : enable (s+1+u) with
    | false => exact ⟨value, hv⟩
    | true => exact ⟨values (s+1+u), rfl⟩

theorem odd_service (c : Config) (x : Nat → Input) (oi : Nat → ReorderFamily.Word)
    (s : Nat) (hs : inputEnable c x s = true) :
    oddEnable c (oddOutput c x oi) (s+ReorderFamily.outputDelay c.odd) = true := by
  unfold oddEnable
  split
  · unfold oddOutput
    rw [ReorderFamily.public_valid_exact]
    simpa [ReorderFamily.clockDelay, childInput] using hs
  · rfl

/-- One actual input service event suffices for eventual modeled data presence;
arbitrary later stalls and sync assertions are allowed. This does not label
startup RAM contents as initialized events and does not assert dvalid remains high. -/
theorem data_progress_after_service (c : Config) (hn : c.lanes ≠ 0) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (s : Nat) (hs : inputEnable c x s = true)
    (u : Nat) :
    ∃ value, (run c x ei oi
      (s+ReorderFamily.outputDelay c.odd+1+u+latency c)).data = some value := by
  have ho := odd_service c x oi s hs
  obtain ⟨event, he⟩ := enabled_present_after (oddEnable c (oddOutput c x oi))
    (fun t => outputEvent c true (oddOutput c x oi t))
    (s+ReorderFamily.outputDelay c.odd) ho u
  have hsel : ∃ event, selectedSpec c (evenOutput c x ei) (oddOutput c x oi)
      (s+ReorderFamily.outputDelay c.odd+1+u) = some event := by
    unfold selectedSpec
    split
    · exact ⟨_, rfl⟩
    · refine ⟨event, ?_⟩
      rw [← odd_delay_refines]
      exact he
  obtain ⟨event, hse⟩ := hsel
  have hp : pairSpec c (evenOutput c x ei) (oddOutput c x oi)
      (s+ReorderFamily.outputDelay c.odd+1+u) =
      some (outputEvent c false (evenOutput c x ei
        (s+ReorderFamily.outputDelay c.odd+1+u)), event) := by
    simp [pairSpec, hse]
  exact ⟨_, (data_origin_alignment c hn _ _ _ _ hp).1⟩

def productiveInput (c : Config) (_ : Nat) : Input :=
  ⟨false, true, zeroBus c, zeroBus c⟩

theorem productive_input_canonical (c : Config) :
    CanonicalInputs c (productiveInput c) (fun _ => zeroBus c) (fun _ => zeroBus c) := by
  exact ⟨fun _ => ⟨canonical_zero c, canonical_zero c⟩,
    fun _ => ⟨canonical_zero c, canonical_zero c⟩⟩

theorem all_configurations_productive (c : Config) (hn : c.lanes ≠ 0) :
    ∀ n, ∃ t value, n ≤ t ∧
      (run c (productiveInput c) (fun _ => zeroBus c) (fun _ => zeroBus c) t).data = some value := by
  intro n
  have hs : inputEnable c (productiveInput c) 0 = true := by
    cases ha : c.async <;> simp [inputEnable, productiveInput, ha]
  obtain ⟨value, hv⟩ := data_progress_after_service c hn (productiveInput c)
    (fun _ => zeroBus c) (fun _ => zeroBus c) 0 hs n
  exact ⟨_, value, by omega, hv⟩

theorem async_unbounded_joint_progress (c : Config) (hn : c.lanes ≠ 0)
    (ha : c.async = true) (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word)
    (service : ∀ n, ∃ s, n ≤ s ∧ (x s).en = true) :
    ∀ n, ∃ t value, n ≤ t ∧ (run c x ei oi t).dvalid = some true ∧
      (run c x ei oi t).data = some value := by
  obtain ⟨s₀, _, hs₀⟩ := service 0
  have first : inputEnable c x s₀ = true := by simp [inputEnable, ha, hs₀]
  intro n
  obtain ⟨s, hs, he⟩ := service (n+s₀+ReorderFamily.outputDelay c.odd+1)
  have bound : s₀+ReorderFamily.outputDelay c.odd+1 ≤ s+ReorderFamily.outputDelay c.even := by omega
  obtain ⟨value, hv⟩ := data_progress_after_service c hn x ei oi s₀ first
    (s+ReorderFamily.outputDelay c.even-(s₀+ReorderFamily.outputDelay c.odd+1))
  have clock : s₀+ReorderFamily.outputDelay c.odd+1+
      (s+ReorderFamily.outputDelay c.even-(s₀+ReorderFamily.outputDelay c.odd+1))+latency c =
      s+ReorderFamily.outputDelay c.even+latency c := by omega
  rw [clock] at hv
  refine ⟨_, value, by omega, ?_, hv⟩
  rw [async_valid_delivery c ha x ei oi s, he]

theorem self_pair_identity (c : Config) (even odd : Nat → ReorderFamily.Output)
    (t : Nat) (hz : counterSpec c even t = 0) :
    (pairSpec c even odd t).map originPair =
      some ((even t).origin.map (fun s => (false, s)),
        (even t).origin.map (fun s => (false, s))) := by
  simp [pairSpec, selectedSpec, hz, originPair, outputEvent]

theorem odd_pair_identity (c : Config) (even odd : Nat → ReorderFamily.Output)
    (t s : Nat) (hz : counterSpec c even t ≠ 0)
    (he : latestEnabled (oddEnable c odd) t = some s) :
    (pairSpec c even odd t).map originPair =
      some ((even t).origin.map (fun k => (false, k)),
        (odd s).origin.map (fun k => (true, k))) := by
  simp [pairSpec, selectedSpec, hz, oddSpec, he, originPair, outputEvent]

/-- Universal CASPER-009 runtime consequence: because both reorder children receive
identical `en` streams and have equal physical output delay across every resolved
configuration (including `FFTSize = 2`), their output `valid` streams coincide at
every clock `t`. -/
theorem resolved_children_valid_equal (p : Parameters) (c : Config)
    (hc : resolve p = .circuit c) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (t : Nat) :
    (evenOutput c x ei t).valid = (oddOutput c x oi t).valid := by
  have hd := child_delays_always_equal p c hc
  unfold evenOutput oddOutput
  rw [ReorderFamily.public_valid_exact, ReorderFamily.public_valid_exact, hd]
  simp [ReorderFamily.clockDelay, childInput]

/-- Universal CASPER-048 saturation consequence: every lane component produced by
`formula` satisfies Hilbert's saturation contract (never wrapping a rounded `+h`
back to `-h`), clamping `+h` to `h - 1`. -/
theorem formula_saturates_positive_endpoint (c : Config) (pair : BusEvent × BusEvent)
    (i : Fin c.lanes) :
    let h := Blocks.HilbertFamily.halfRange (c.width - 1)
    let a := decodeBus c pair.1.word i
    let b := decodeBus c pair.2.word i
    (b.re - a.re = 2 * h - 1 → ((formula c pair).odd i).im = h - 1) ∧
    (a.im - b.im = 2 * h - 1 → ((formula c pair).even i).im = h - 1) := by
  have hh := Blocks.HilbertFamily.halfRange_positive (c.width - 1)
  have hspec := exact_numerical_formula c pair i
  constructor
  · intro hdiff
    obtain ⟨r, hr, hsat⟩ := hspec.2.2.2
    have hre : (decodePair c pair).b i = decodeBus c pair.2.word i := rfl
    have ha : (decodePair c pair).a i = decodeBus c pair.1.word i := rfl
    unfold Blocks.HilbertFamily.HalfEven at hr
    rw [hre, ha, hdiff] at hr
    by_cases hlt : r < Blocks.HilbertFamily.halfRange (c.width - 1)
    · have hsr : Blocks.HilbertFamily.SignedRange (Blocks.HilbertFamily.halfRange (c.width - 1)) r :=
        ⟨by omega, hlt⟩
      rw [hsat.2.2.2 hsr]; omega
    · exact hsat.2.2.1 (by omega)
  · intro hdiff
    obtain ⟨r, hr, hsat⟩ := hspec.2.1
    have hre : (decodePair c pair).b i = decodeBus c pair.2.word i := rfl
    have ha : (decodePair c pair).a i = decodeBus c pair.1.word i := rfl
    unfold Blocks.HilbertFamily.HalfEven at hr
    rw [hre, ha, hdiff] at hr
    by_cases hlt : r < Blocks.HilbertFamily.halfRange (c.width - 1)
    · have hsr : Blocks.HilbertFamily.SignedRange (Blocks.HilbertFamily.halfRange (c.width - 1)) r :=
        ⟨by omega, hlt⟩
      rw [hsat.2.2.2 hsr]; omega
    · exact hsat.2.2.1 (by omega)

end Casper.BiRealUnscr2x

namespace Casper.BiRealUnscr2x
namespace Simulink
open Casper.Simulink

variable (c : Config) (ei oi : Nat → ReorderFamily.Word)

/-- Even/odd on input and pol13/pol24 on output, in that order. -/
def inputs : Ports :=
  join (bus Bool (packed (2 * c.lanes * c.width))) (bus (PLift (c.async = true)) flagTy)

def outputs := inputs

def encode (x : Casper.Simulink.Stream (inputs c)) (t : Nat) : Input :=
  let word := fun b : Bool => { zeroBus c with bits := ((x t).data (.inl b)).toNat }
  ⟨(x t).sync, if h : c.async then (x t).data (.inr ⟨h⟩) != 0 else true,
    word false, word true⟩

def decode (y : Output c.lanes) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun b : Bool =>
      ((if b then y.pol24 else y.pol13).map ReorderFamily.Word.bits).getD 0)
    (fun _ => (y.dvalid.getD false).toNat) i), y.syncOut.getD false⟩

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x => decode c ∘ run c (encode c x) ei oi⟩

theorem spec (hn : c.lanes ≠ 0) (x : Casper.Simulink.Stream (inputs c)) :
    ∃ w, FamilyContract c (encode c x) ei oi w ∧
      (block c ei oi).run x = decode c ∘ w.output :=
  ⟨_, family_contract c hn (encode c x) ei oi, rfl⟩

end Simulink
end Casper.BiRealUnscr2x
