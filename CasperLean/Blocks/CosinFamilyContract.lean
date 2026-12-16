import CasperLean.Blocks.CosinFamilyPipeline

/-!
The principal execution refinement uses finite image functions and independent
address/sign formulas. No hypothesis assumes a block's output, a child contract,
or implementation/specification equality. Every clock and finite horizon is
quantified. `Images` is resolved construction data, not a correctness assertion.
-/
namespace Casper.Blocks.CosinFamily

@[simp] theorem generate_config (c : Config) (images : Images c) :
    (generate c images).config = c := by
  unfold generate
  split <;> rfl

@[simp] theorem generate_plan (c : Config) (images : Images c) :
    (generate c images).plan = sourcePlan c := by
  unfold generate
  split <;> rfl

@[simp] theorem generate_inputPorts (c : Config) (images : Images c) :
    (generate c images).inputPorts = inputPorts c := by
  by_cases ht : c.tableBits = 0 <;>
    simp [generate, inputPorts, sourcePlan, miscInputPort, ht]

@[simp] theorem generate_outputPorts (c : Config) (images : Images c) :
    (generate c images).outputPorts = outputPorts c := by
  by_cases ht : c.tableBits = 0 <;>
    simp [generate, outputPorts, sourcePlan, ht]

@[simp] theorem generate_dataLane (c : Config) (images : Images c) (lane : Bool) :
    planDataLane (generate c images) lane = dataLane c lane := by
  simp only [planDataLane, generate_plan]
  exact sourcePlan_dataLane c lane

@[simp] theorem generate_signLane (c : Config) (images : Images c) (lane : Bool) :
    planSignLane (generate c images) lane = lane := by
  simp only [planSignLane, generate_plan]
  exact sourcePlan_signLane c lane

@[simp] theorem sourcePlan_addressDelay (c : Config) :
    (sourcePlan c).addressDelay = addressLatency c := rfl

@[simp] theorem sourcePlan_memoryDelay (c : Config) :
    (sourcePlan c).memoryDelay = c.bramLatency := rfl

@[simp] theorem sourcePlan_conversionDelay (c : Config) :
    (sourcePlan c).conversionDelay = outputConvertLatency c := by
  by_cases h : c.format = .fixed <;> simp [sourcePlan, outputConvertLatency, h]

@[simp] theorem sourcePlan_inversionDelay (c : Config) :
    (sourcePlan c).inversionDelay = finalLatency c := rfl

@[simp] theorem sourcePlan_packed (c : Config) :
    (sourcePlan c).packed = (derive c).packed := rfl

theorem finiteTable_lookup (f : Fin n → β) (a : Nat) :
    (List.ofFn f)[a]? = if h : a < n then some (f ⟨a, h⟩) else none := by
  by_cases h : a < n
  · have hl : a < (List.ofFn f).length := by simpa using h
    rw [List.getElem?_eq_getElem hl]
    simp [h]
  · have hl : (List.ofFn f).length ≤ a := by simpa using Nat.le_of_not_gt h
    rw [List.getElem?_eq_none hl]
    simp [h]

/-- Complete internal ROM/RAM materialization and packed decoder bridge. -/
theorem memoryRead_generate (c : Config) (images : Images c) (lane : Bool)
    (address : Tagged Nat) (ht : c.tableBits ≠ 0) :
    memoryRead (generate c images) lane address = imageRead c images lane address := by
  by_cases he : address.value = lookupDepth c ∧ needsEndpoint c
  · simp [memoryRead, imageRead, he]
  by_cases hp : paired c = true
  · have hs : (derive c).packed = true ∧ c.format = .fixed ∧ c.hasSecond = true := by
      simp [paired] at hp
      exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2⟩
    have hb : ∀ k, (images true k).val < wordModulus c.width := by
      intro k
      simpa [memoryWordWidth, hs.2.1, wordModulus] using (images true k).isLt
    by_cases ha : address.value < lookupDepth c
    · cases lane <;> simp [memoryRead, generate, ht, hp, he, imageRead, imageLane,
        hs.1, hs.2.2, ha, storedWord_exact,
        unpackHigh_packWords _ _ _ (hb ⟨address.value, ha⟩),
        unpackLow_packWords _ _ _ (hb ⟨address.value, ha⟩)]
    · simp [memoryRead, generate, ht, he, hp, imageRead, ha]
  · by_cases ha : address.value < lookupDepth c <;>
      cases lane <;> cases ho : c.hasSecond <;> cases hg : (derive c).packed <;>
      simp [memoryRead, generate, ht, he, hp, hg, ho, imageRead, imageLane,
        ha, storedWord_exact]

theorem rawAddress_eq_reference (c : Config) (ins : Inputs α) (lane : Bool) :
    rawAddress c ins lane = addressReference c ins lane := by
  funext t
  simp [rawAddress, addressReference, taggedAddress_formula]

theorem rawSign_eq_reference (c : Config) (ins : Inputs α) (lane : Bool) :
    rawSign c ins lane = signReference c ins lane := by
  funext t
  simp [rawSign, signReference, negateFlag_eq_formula]

theorem pipeline_eq_history_function (initial : β) (input : Nat → β) (depth : Nat) :
    pipeline initial input depth = history initial input depth := by
  funext t
  exact pipeline_eq_history initial input depth t

/-- Exact staged output, including all initialized registers and absent samples. -/
theorem dataOutput_eq_dataSpec (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (t : Nat) (ht : c.tableBits ≠ 0) :
    dataOutput (generate c images) ins lane t = dataSpec c images ins lane t := by
  simp only [dataOutput, convertedSignal, memorySignal, signSignal,
    generate_config, generate_plan, generate_dataLane, generate_signLane,
    sourcePlan_addressDelay, sourcePlan_memoryDelay, sourcePlan_conversionDelay,
    sourcePlan_inversionDelay]
  have hm : memoryRead (generate c images) lane = imageRead c images lane := by
    funext a
    exact memoryRead_generate c images lane a ht
  simp only [pipeline_eq_history_function, rawAddress_eq_reference, rawSign_eq_reference, hm]
  rfl

theorem miscOutput_eq_miscSpec (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (t : Nat) :
    miscOutput (generate c images) ins initial t = miscSpec c ins initial t := by
  simp only [miscOutput, generate_config, generate_plan,
    sourcePlan_addressDelay, sourcePlan_memoryDelay, sourcePlan_conversionDelay,
    sourcePlan_inversionDelay]
  simp only [pipeline_add]
  rw [pipeline_eq_history]
  simp only [history, miscSpec, totalLatency, Nat.add_assoc]

/-- All public ports, in every mode, at every natural clock. -/
theorem outputAt_eq_publicSpec (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (port t : Nat) :
    outputAt (generate c images) ins initial port t =
      publicSpec c images ins initial port t := by
  by_cases ht : c.tableBits = 0
  · simp [outputAt, generate, publicSpec, ht]
  cases ho : c.hasSecond <;> cases hm : c.misc <;>
    simp [outputAt, outputPorts, publicSpec, ht, hm, ho, miscOutput_eq_miscSpec,
      dataOutput_eq_dataSpec c images ins false t ht, dataOutput_eq_dataSpec c images ins true t ht] <;>
    by_cases h1 : port = 1 <;> by_cases h2 : port = 2 <;> simp_all

/-- The finite execution interface refines the independently indexed public contract. -/
theorem run_eq_specRun (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (horizon : Nat) :
    run (generate c images) ins initial horizon = specRun c images ins initial horizon := by
  simp only [run, specRun, generate_outputPorts, outputAt_eq_publicSpec]

theorem run_shape (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (horizon : Nat) :
    (run (generate c images) ins initial horizon).map
        (fun row => (row.1, row.2.length)) =
      (outputPorts c).map (fun port => (port, horizon + 1)) := by
  simp [run, List.map_map, Function.comp_def]

theorem run_empty (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (horizon : Nat) (h : c.tableBits = 0) :
    run (generate c images) ins initial horizon = [] := by
  simp [run, generate, h]

/-- The coefficient event after all pipeline stages, independently indexed. -/
def eventSpec (c : Config) (images : Images c) (ins : Inputs α) (lane : Bool) (t : Nat) :
    Option DataOutput :=
  combine c lane
    (((addressReference c ins (dataLane c lane) t).bind (imageRead c images lane)).map
      (fun x => ⟨convertValue c x.value, x.origin⟩)) (signReference c ins lane t)

theorem dataSpec_at_delivery (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (t : Nat) :
    dataSpec c images ins lane (t + totalLatency c) = eventSpec c images ins lane t := by
  have hI : ¬ t + totalLatency c < finalLatency c := by unfold totalLatency; omega
  have hC : ¬ t + totalLatency c - finalLatency c < outputConvertLatency c := by
    unfold totalLatency; omega
  have hB : ¬ t + totalLatency c - finalLatency c - outputConvertLatency c < c.bramLatency := by
    unfold totalLatency; omega
  have hA : ¬ t + totalLatency c - finalLatency c - outputConvertLatency c -
      c.bramLatency < addressLatency c := by unfold totalLatency; omega
  have he : t + totalLatency c - finalLatency c - outputConvertLatency c -
      c.bramLatency - addressLatency c = t := by unfold totalLatency; omega
  simp [dataSpec, hI, hC, hB, hA, he, eventSpec]

/-- Unbounded exact delivery. Both addresses follow their configured theta sources. -/
theorem data_delivery (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (t : Nat) (ht : c.tableBits ≠ 0) :
    dataOutput (generate c images) ins lane (t + totalLatency c) =
      eventSpec c images ins lane t := by
  rw [dataOutput_eq_dataSpec _ _ _ _ _ ht, dataSpec_at_delivery]

theorem misc_delivery (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (t : Nat) :
    miscOutput (generate c images) ins initial (t + totalLatency c) = rawMisc c ins t := by
  rw [miscOutput_eq_miscSpec]
  have h : ¬ t + totalLatency c < totalLatency c := by omega
  simp [miscSpec, h]

theorem data_delivery_clock_injective (c : Config) (a b : Nat) :
    a + totalLatency c = b + totalLatency c ↔ a = b := by omega

theorem data_delivery_clock_order (c : Config) (a b : Nat) :
    a + totalLatency c < b + totalLatency c ↔ a < b := by omega

end Casper.Blocks.CosinFamily
