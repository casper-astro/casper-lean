import CasperLean.Blocks.CosinFamilyHistory

/-!
Explicit register composition for `add_convert_init` in
`cosin_init.m`. The quarter-cycle branch retains Delay14, AddSub and
Delay13 at `add_latency`, followed by Mux at `mux_latency` and Convert2 at
`conv_latency`. Other storage modes retain Delay14 followed by the replacement
Delay13 at `mux_latency` and the same Convert2. The theorem derives the aggregate
address latency used by the top-level interpreter, including initialization and
arbitrary absent samples.

The upper-bit Slice and unsigned AddSub defaults are explicit assumptions.
Convert2 saturates the physical address. With quarter-wave symmetry, a
pre-convert endpoint bit selects the missing sample in every format.
-/

namespace Casper.Blocks.CosinFamily

def mapAddressSample (f : Nat → Nat) (sample : Option (Tagged Nat)) :
    Option (Tagged Nat) := sample.map (fun word => ⟨f word.value, word.origin⟩)

def addressChildSelect (low reflected control : Option (Tagged Nat)) : Option (Tagged Nat) := do
  let select ← control
  if select.value = 0 then low else reflected

@[simp] theorem addressChildSelect_initial :
    addressChildSelect initialWord initialWord initialWord = initialWord := rfl

/-- All three combinational branches originate from the same input event. -/
theorem addressChildSelect_same_sample (low reflected control : Nat → Nat)
    (sample : Option (Tagged Nat)) :
    addressChildSelect (mapAddressSample low sample) (mapAddressSample reflected sample)
      (mapAddressSample control sample) =
      mapAddressSample (fun value => addressMux (control value) (low value) (reflected value))
        sample := by
  cases sample with
  | none => rfl
  | some word =>
    by_cases h : control word.value = 0 <;>
      simp [addressChildSelect, mapAddressSample, addressMux, h]

/-- Parallel low/reflection/control banks precede the quarter-cycle mux. -/
def addressChildBeforeMux (c : Config) (lane : Bool)
    (input : Nat → Option (Tagged Nat)) (time : Nat) : Option (Tagged Nat) :=
  if addressChildDifference c = 2 then
    addressChildSelect
      (pipeline initialWord (fun t => mapAddressSample (addressChildLow c lane) (input t))
        c.addLatency time)
      (pipeline initialWord (fun t => mapAddressSample (addressChildReflected c lane) (input t))
        c.addLatency time)
      (pipeline initialWord (fun t => mapAddressSample (addressChildControl c lane) (input t))
        c.addLatency time)
  else pipeline initialWord (fun t => mapAddressSample (addressChildLow c lane) (input t))
    c.addLatency time

theorem addressChildBeforeMux_eq_pipeline (c : Config) (lane : Bool)
    (input : Nat → Option (Tagged Nat)) (time : Nat) :
    addressChildBeforeMux c lane input time =
      pipeline initialWord (fun t => mapAddressSample (addressChildCandidate c lane) (input t))
        c.addLatency time := by
  by_cases hd : addressChildDifference c = 2
  · have hc : addressChildCandidate c lane = fun value =>
        addressMux (addressChildControl c lane value) (addressChildLow c lane value)
          (addressChildReflected c lane value) := by
      funext value
      simp only [addressChildCandidate, hd, ↓reduceIte]
    rw [hc]
    simp only [addressChildBeforeMux, hd, ↓reduceIte, pipeline_eq_history, history]
    by_cases ht : time < c.addLatency
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      exact addressChildSelect_same_sample (addressChildLow c lane) (addressChildReflected c lane)
        (addressChildControl c lane) (input (time - c.addLatency))
  · have hc : addressChildCandidate c lane = addressChildLow c lane := by
      funext value
      simp only [addressChildCandidate, hd, ↓reduceIte]
    rw [hc]
    simp only [addressChildBeforeMux, hd, ↓reduceIte]

/-- Mux in quarter mode; replacement Delay13 in all other modes. -/
def addressChildMuxOutput (c : Config) (lane : Bool)
    (input : Nat → Option (Tagged Nat)) (time : Nat) : Option (Tagged Nat) :=
  pipeline initialWord (addressChildBeforeMux c lane input) c.muxLatency time

theorem addressChildMuxOutput_eq_pipeline (c : Config) (lane : Bool)
    (input : Nat → Option (Tagged Nat)) (time : Nat) :
    addressChildMuxOutput c lane input time =
      pipeline initialWord (fun t => mapAddressSample (addressChildCandidate c lane) (input t))
        (c.addLatency + c.muxLatency) time := by
  have hpre : addressChildBeforeMux c lane input =
      pipeline initialWord (fun t => mapAddressSample (addressChildCandidate c lane) (input t))
        c.addLatency := by
    funext t
    exact addressChildBeforeMux_eq_pipeline c lane input t
  unfold addressChildMuxOutput
  rw [hpre, pipeline_add]

@[simp] theorem addressConvert_zero (bits : Nat) : addressConvert bits 0 = 0 := by
  simp [addressConvert, addressPower_pos]

@[simp] theorem mapAddressSample_convert_initial (bits : Nat) :
    mapAddressSample (addressConvert bits) initialWord = initialWord := by
  simp [mapAddressSample, initialWord]

theorem mapAddressSample_comp (f g : Nat → Nat) (sample : Option (Tagged Nat)) :
    mapAddressSample f (mapAddressSample g sample) =
      mapAddressSample (fun value => f (g value)) sample := by
  cases sample <;> rfl

theorem addressConvert_commutes_with_pipeline (bits : Nat)
    (input : Nat → Option (Tagged Nat)) (depth time : Nat) :
    mapAddressSample (addressConvert bits) (pipeline initialWord input depth time) =
      pipeline initialWord (fun t => mapAddressSample (addressConvert bits) (input t))
        depth time := by
  have h := pipeline_map (mapAddressSample (addressConvert bits)) initialWord input depth time
  simpa only [mapAddressSample_convert_initial] using h.symm

/-- Convert2 is a saturating unsigned conversion followed by its own register bank. -/
def addressChild (c : Config) (lane : Bool)
    (input : Nat → Option (Tagged Nat)) (time : Nat) : Option (Tagged Nat) :=
  pipeline initialWord
    (fun t => mapAddressSample (addressCode c)
      (addressChildMuxOutput c lane input t)) c.convLatency time

/-- Exact source child lowering: `add_latency + mux_latency + conv_latency`. -/
theorem addressChild_eq_collapsed (c : Config) (lane : Bool)
    (input : Nat → Option (Tagged Nat)) (time : Nat) :
    addressChild c lane input time =
      pipeline initialWord (fun t => mapAddressSample (taggedAddress c lane) (input t))
        (addressLatency c) time := by
  have hconverted :
      (fun t => mapAddressSample (addressCode c)
        (addressChildMuxOutput c lane input t)) =
      pipeline initialWord (fun t => mapAddressSample (taggedAddress c lane) (input t))
        (c.addLatency + c.muxLatency) := by
    funext t
    rw [addressChildMuxOutput_eq_pipeline]
    have hz : mapAddressSample (addressCode c) initialWord = initialWord := by
      simp [mapAddressSample, addressCode, initialWord, Nat.ne_of_lt (lookupDepth_pos c)]
    rw [← pipeline_map (mapAddressSample (addressCode c)) initialWord, hz]
    apply pipeline_congr
    intro s
    rw [mapAddressSample_comp]
    rfl
  unfold addressChild
  rw [hconverted, pipeline_add]
  rfl

/-- Assert/type filtering and clock identity instrumentation are shared with the public model. -/
def thetaTaggedInput (c : Config) (ins : Inputs α) (lane : Bool) (time : Nat) :
    Option (Tagged Nat) := (addressAt c ins lane time).map (fun value => ⟨value, some time⟩)

theorem thetaTaggedInput_translate (c : Config) (ins : Inputs α) (lane : Bool) (time : Nat) :
    mapAddressSample (taggedAddress c lane) (thetaTaggedInput c ins lane time) =
      rawAddress c ins lane time := by
  unfold thetaTaggedInput rawAddress
  cases addressAt c ins lane time <;> rfl

theorem addressChild_eq_addressSignal (c : Config) (ins : Inputs α) (lane : Bool) (time : Nat) :
    addressChild c lane (thetaTaggedInput c ins lane) time = addressSignal c ins lane time := by
  rw [addressChild_eq_collapsed]
  unfold addressSignal
  apply pipeline_congr
  intro s
  exact thetaTaggedInput_translate c ins lane s

/-- The exact generated plan field consumed before the memory is the proved child delay. -/
theorem addressChild_eq_generated_addressStage (c : Config) (images : Images c)
    (ins : Inputs α) (lane : Bool) (time : Nat) :
    addressChild c lane (thetaTaggedInput c ins lane) time =
      pipeline initialWord (rawAddress c ins lane) (generate c images).plan.addressDelay time := by
  rw [addressChild_eq_addressSignal]
  simp only [addressSignal, generate_plan, sourcePlan_addressDelay]

/-- Source sign output uses no registers at all when the storage exponent is zero. -/
def addressSignChild (c : Config) (lane : Bool)
    (input : Nat → Option (Tagged Nat)) (time : Nat) : Option (Tagged Bool) :=
  if addressChildDifference c = 0 then initialSign else
    pipeline initialSign
      (fun t => (input t).map (fun word => ⟨negateFlag c lane word.value, word.origin⟩))
      (c.addLatency + c.muxLatency + c.convLatency) time

theorem pipeline_constant_value (initial : β) (depth time : Nat) :
    pipeline initial (fun _ => initial) depth time = initial := by
  simp [pipeline_eq_history, history]

theorem addressSignChild_eq_collapsed (c : Config) (lane : Bool)
    (input : Nat → Option (Tagged Nat)) (time : Nat) :
    addressSignChild c lane input time =
      pipeline initialSign
        (fun t => if difference c = 0 then initialSign else
          (input t).map (fun word => ⟨negateFlag c lane word.value, word.origin⟩))
        (addressLatency c) time := by
  unfold addressSignChild
  have he : addressChildDifference c = difference c := rfl
  rw [he]
  by_cases h : difference c = 0
  · simp [h, pipeline_constant_value]
  · simp only [h, ↓reduceIte, addressLatency]

theorem addressSignChild_eq_rawSignStage (c : Config) (ins : Inputs α)
    (lane : Bool) (time : Nat) :
    addressSignChild c lane (thetaTaggedInput c ins lane) time =
      pipeline initialSign (rawSign c ins lane) (addressLatency c) time := by
  rw [addressSignChild_eq_collapsed]
  apply pipeline_congr
  intro s
  by_cases h : difference c = 0
  · simp [h, rawSign]
  · simp only [h, ↓reduceIte, rawSign]
    unfold thetaTaggedInput
    cases addressAt c ins lane s <;> rfl

/-- Delay1's source textual summation differs only by the order of add and mux latency. -/
theorem addressMiscChild_delay (c : Config) (initial : β) (input : Nat → β) (time : Nat) :
    pipeline initial input (c.muxLatency + c.addLatency + c.convLatency) time =
      pipeline initial input (addressLatency c) time := by
  have h : c.muxLatency + c.addLatency + c.convLatency = addressLatency c := by
    unfold addressLatency
    omega
  rw [h]

end Casper.Blocks.CosinFamily
