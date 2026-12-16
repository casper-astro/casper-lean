import CasperLean.Blocks.CosinFamilyContract

/-!
Useful-operation, startup, identity and finite-prefix consequences of the
execution contract. Environmental premises describe actual input samples only.
No premise asserts a desired output, child refinement, or coefficient identity.
-/

namespace Casper.Blocks.CosinFamily

@[simp] theorem convertValue_zero (c : Config) : convertValue c 0 = 0 := by
  simp [convertValue]

@[simp] theorem combine_initial (c : Config) (lane : Bool) :
    combine c lane initialWord initialSign = initialOutput c lane := by
  simp [combine, initialWord, initialSign, initialOutput, invertValue]

def tailLatency (c : Config) : Nat :=
  c.bramLatency + outputConvertLatency c + finalLatency c

theorem totalLatency_address_tail (c : Config) :
    totalLatency c = addressLatency c + tailLatency c := by
  simp [totalLatency, tailLatency, Nat.add_assoc]

theorem lookupDepth_pos (c : Config) : 0 < lookupDepth c :=
  addressPower_pos (derive c).lookupBits

def tableZero (c : Config) (images : Images c) (lane : Bool) : Nat :=
  (images (imageLane c lane) ⟨0, lookupDepth_pos c⟩).val

/-- Actual initial zero words last through memory, conversion and inversion registers. -/
theorem dataSpec_startup_zero (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (t : Nat) (h : t < tailLatency c) :
    dataSpec c images ins lane t = initialOutput c lane := by
  by_cases hI : t < finalLatency c
  · simp [dataSpec, hI]
  · by_cases hC : t - finalLatency c < outputConvertLatency c
    · simp [dataSpec, hI, hC]
    · have hB : t - finalLatency c - outputConvertLatency c < c.bramLatency := by
        unfold tailLatency at h
        omega
      simp [dataSpec, hI, hC, hB, initialWord, initialSign, combine,
        initialOutput, invertValue]

/-- Initial address zero subsequently reads the first table entry before real data arrives. -/
theorem dataSpec_startup_tableZero (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (t : Nat) (hlo : tailLatency c ≤ t) (hhi : t < totalLatency c) :
    dataSpec c images ins lane t =
      some (makeOutput c lane (convertValue c (tableZero c images lane)) none none) := by
  have hI : ¬ t < finalLatency c := by unfold tailLatency at hlo; omega
  have hC : ¬ t - finalLatency c < outputConvertLatency c := by
    unfold tailLatency at hlo; omega
  have hB : ¬ t - finalLatency c - outputConvertLatency c < c.bramLatency := by
    unfold tailLatency at hlo; omega
  have hA : t - finalLatency c - outputConvertLatency c - c.bramLatency <
      addressLatency c := by unfold totalLatency at hhi; omega
  simp [dataSpec, hI, hC, hB, hA, initialWord, initialSign, imageRead,
    lookupDepth_pos, Nat.ne_of_lt (lookupDepth_pos c), tableZero, combine, invertValue]

theorem dataOutput_startup_zero (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (t : Nat) (ht : c.tableBits ≠ 0) (h : t < tailLatency c) :
    dataOutput (generate c images) ins lane t = initialOutput c lane := by
  rw [dataOutput_eq_dataSpec _ _ _ _ _ ht]
  exact dataSpec_startup_zero c images ins lane t h

theorem dataOutput_startup_tableZero (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (t : Nat) (ht : c.tableBits ≠ 0)
    (hlo : tailLatency c ≤ t) (hhi : t < totalLatency c) :
    dataOutput (generate c images) ins lane t =
      some (makeOutput c lane (convertValue c (tableZero c images lane)) none none) := by
  rw [dataOutput_eq_dataSpec _ _ _ _ _ ht]
  exact dataSpec_startup_tableZero c images ins lane t hlo hhi

def tableValueAt (c : Config) (images : Images c) (lane : Bool) (address : Nat) : Nat :=
  if endpointAt c (dataLane c lane) address then endpointWord c lane else
  (images (imageLane c lane)
    ⟨addressFormula c (dataLane c lane) address,
      addressFormula_lt_lookupDepth c (dataLane c lane) address⟩).val

/-- Direct event value, with distinct data and sign port/origin annotations. -/
def eventResult (c : Config) (images : Images c) (lane : Bool)
    (dataAddress signAddress time : Nat) : DataOutput :=
  makeOutput c lane
    (invertValue c
      (if difference c = 0 then false else negateFormula c lane signAddress)
      (convertValue c (tableValueAt c images lane dataAddress)))
    (some time) (if difference c = 0 then none else some time)

theorem eventSpec_eq_eventResult (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (time dataAddress signAddress : Nat)
    (hd : addressAt c ins (dataLane c lane) time = some dataAddress)
    (hs : difference c ≠ 0 → addressAt c ins lane time = some signAddress) :
    eventSpec c images ins lane time =
      some (eventResult c images lane dataAddress signAddress time) := by
  have hb := addressFormula_lt_lookupDepth c (dataLane c lane) dataAddress
  have read : imageRead c images lane ⟨taggedFormula c (dataLane c lane) dataAddress, some time⟩ =
      some ⟨tableValueAt c images lane dataAddress, some time⟩ := by
    by_cases he : endpointAt c (dataLane c lane) dataAddress = true
    · have hn : needsEndpoint c = true := (Bool.and_eq_true_iff.mp he).1
      simp [taggedFormula, he, tableValueAt, imageRead, hn]
    · simp [taggedFormula, he, tableValueAt, imageRead, hb, Nat.ne_of_lt hb]
  by_cases h0 : difference c = 0
  · simp [eventSpec, addressReference, hd, read, signReference, h0,
      combine, initialSign, eventResult]
  · simp [eventSpec, addressReference, hd, read, signReference, h0,
      hs h0, combine, eventResult]

/-- Exact value, metadata, source ports and event identities under input-side premises. -/
theorem data_delivery_formula (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (time dataAddress signAddress : Nat) (ht : c.tableBits ≠ 0)
    (hd : addressAt c ins (dataLane c lane) time = some dataAddress)
    (hs : difference c ≠ 0 → addressAt c ins lane time = some signAddress) :
    dataOutput (generate c images) ins lane (time + totalLatency c) =
      some (eventResult c images lane dataAddress signAddress time) := by
  rw [data_delivery _ _ _ _ _ ht]
  exact eventSpec_eq_eventResult c images ins lane time dataAddress signAddress hd hs

@[simp] theorem eventResult_dataOrigin (c : Config) (images : Images c) (lane : Bool)
    (dataAddress signAddress time : Nat) :
    (eventResult c images lane dataAddress signAddress time).dataOrigin = some time := rfl

@[simp] theorem eventResult_signOrigin (c : Config) (images : Images c) (lane : Bool)
    (dataAddress signAddress time : Nat) :
    (eventResult c images lane dataAddress signAddress time).signOrigin =
      if difference c = 0 then none else some time := rfl

theorem eventResult_dataPort (c : Config) (images : Images c) (lane : Bool)
    (dataAddress signAddress time : Nat) :
    (eventResult c images lane dataAddress signAddress time).dataPort =
      thetaPort c (dataLane c lane) := rfl

/-- Equal coefficient bits cannot conceal two different input-clock identities. -/
theorem eventResult_clock_injective (c : Config) (images : Images c) (lane : Bool)
    (da₀ sa₀ t₀ da₁ sa₁ t₁ : Nat)
    (h : eventResult c images lane da₀ sa₀ t₀ = eventResult c images lane da₁ sa₁ t₁) :
    t₀ = t₁ := by
  have ho := congrArg DataOutput.dataOrigin h
  simpa using ho

theorem data_delivery_origin (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (time dataAddress signAddress : Nat) (ht : c.tableBits ≠ 0)
    (hd : addressAt c ins (dataLane c lane) time = some dataAddress)
    (hs : difference c ≠ 0 → addressAt c ins lane time = some signAddress) :
    ∃ word, dataOutput (generate c images) ins lane (time + totalLatency c) = some word ∧
      word.dataOrigin = some time ∧ word.dataPort = thetaPort c (dataLane c lane) := by
  refine ⟨eventResult c images lane dataAddress signAddress time, ?_, rfl, rfl⟩
  exact data_delivery_formula c images ins lane time dataAddress signAddress ht hd hs

/-- Well-typed input-side service on every clock; there is no block enable/backpressure. -/
def LegalInputs (c : Config) (ins : Inputs α) : Prop :=
  (∀ lane time, ∃ address, addressAt c ins lane time = some address) ∧
  (c.misc = true → ∀ time, ∃ value, rawMisc c ins time = some ⟨value, some time⟩)

/-- A concrete legal infinite stream, with configurable address and misc payload. -/
def constantInputs (c : Config) (value : α) (address : Nat) : Inputs α := fun port _ =>
  if port = 1 ∨ (c.indepTheta = true ∧ port = 2) then some (.address address)
  else if c.misc = true ∧ port = miscInputPort c then some (.misc value)
  else none

theorem constantInputs_addressAt (c : Config) (value : α) (address : Nat)
    (ha : address < 2 ^ c.tableBits) (lane : Bool) (time : Nat) :
    addressAt c (constantInputs c value address) lane time = some address := by
  cases lane <;> cases hi : c.indepTheta <;>
    simp [addressAt, constantInputs, thetaPort, hi, ha]

theorem constantInputs_rawMisc (c : Config) (value : α) (address time : Nat)
    (hm : c.misc = true) :
    rawMisc c (constantInputs c value address) time = some ⟨value, some time⟩ := by
  cases hi : c.indepTheta <;>
    simp [rawMisc, constantInputs, miscInputPort, hi, hm]

theorem constantInputs_legal (c : Config) (value : α) :
    LegalInputs c (constantInputs c value 0) := by
  constructor
  · intro lane time
    exact ⟨0, constantInputs_addressAt c value 0 (addressPower_pos c.tableBits) lane time⟩
  · intro hm time
    exact ⟨value, constantInputs_rawMisc c value 0 time hm⟩

/-- Productive operation is proved for every represented configuration and finite image. -/
theorem legal_histories_productive (c : Config) (images : Images c) (ins : Inputs α)
    (ht : c.tableBits ≠ 0) (hlegal : LegalInputs c ins) :
    ∀ lane time, ∃ word,
      dataOutput (generate c images) ins lane (time + totalLatency c) = some word ∧
      word.dataOrigin = some time ∧ word.dataPort = thetaPort c (dataLane c lane) := by
  intro lane time
  obtain ⟨da, hd⟩ := hlegal.1 (dataLane c lane) time
  obtain ⟨sa, hs⟩ := hlegal.1 lane time
  exact data_delivery_origin c images ins lane time da sa ht hd (fun _ => hs)

/-- A single explicit stream witnesses useful operation for arbitrary positive-sized families. -/
theorem productive_stream_exists (c : Config) (images : Images c) (ht : c.tableBits ≠ 0) :
    ∃ ins : Inputs Nat, LegalInputs c ins ∧
      (∀ lane time, ∃ word,
        dataOutput (generate c images) ins lane (time + totalLatency c) = some word ∧
        word.dataOrigin = some time ∧ word.dataPort = thetaPort c (dataLane c lane)) ∧
      (c.misc = true → ∀ time,
        miscOutput (generate c images) ins 0 (time + totalLatency c) = some ⟨0, some time⟩) := by
  refine ⟨constantInputs c 0 0, constantInputs_legal c 0, ?_, ?_⟩
  · exact legal_histories_productive c images _ ht (constantInputs_legal c 0)
  · intro hm time
    rw [misc_delivery]
    exact constantInputs_rawMisc c 0 0 time hm

/-- Equality is required only for the actually observed finite input prefix. -/
def InputsAgreeThrough (ins other : Inputs α) (horizon : Nat) : Prop :=
  ∀ port time, time ≤ horizon → ins port time = other port time

theorem addressAt_prefix (c : Config) (ins other : Inputs α) (lane : Bool)
    (time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    addressAt c ins lane time = addressAt c other lane time := by
  unfold addressAt
  rw [h _ _ ht]

theorem rawAddress_prefix (c : Config) (ins other : Inputs α) (lane : Bool)
    (time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    rawAddress c ins lane time = rawAddress c other lane time := by
  unfold rawAddress
  rw [addressAt_prefix c ins other lane time horizon ht h]

theorem rawSign_prefix (c : Config) (ins other : Inputs α) (lane : Bool)
    (time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    rawSign c ins lane time = rawSign c other lane time := by
  unfold rawSign
  split
  · rfl
  · rw [addressAt_prefix c ins other lane time horizon ht h]

theorem rawMisc_prefix (c : Config) (ins other : Inputs α)
    (time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    rawMisc c ins time = rawMisc c other time := by
  unfold rawMisc
  rw [h _ _ ht]

theorem memorySignal_prefix (d : Drawing) (ins other : Inputs α) (lane : Bool)
    (time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    memorySignal d ins lane time = memorySignal d other lane time := by
  unfold memorySignal
  apply pipeline_prefix _ _ _ _ _ horizon ht
  intro s hs
  apply congrArg (fun x : Option (Tagged Nat) => x.bind (memoryRead d lane))
  apply pipeline_prefix _ _ _ _ _ horizon hs
  intro u hu
  exact rawAddress_prefix d.config ins other (planDataLane d lane) u horizon hu h

theorem convertedSignal_prefix (d : Drawing) (ins other : Inputs α) (lane : Bool)
    (time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    convertedSignal d ins lane time = convertedSignal d other lane time := by
  unfold convertedSignal
  apply pipeline_prefix _ _ _ _ _ horizon ht
  intro s hs
  rw [memorySignal_prefix d ins other lane s horizon hs h]

theorem signSignal_prefix (d : Drawing) (ins other : Inputs α) (lane : Bool)
    (time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    signSignal d ins lane time = signSignal d other lane time := by
  unfold signSignal
  apply pipeline_prefix _ _ _ _ _ horizon ht
  intro s hs
  apply pipeline_prefix _ _ _ _ _ horizon hs
  intro u hu
  apply pipeline_prefix _ _ _ _ _ horizon hu
  intro v hv
  exact rawSign_prefix d.config ins other (planSignLane d lane) v horizon hv h

theorem dataOutput_prefix (d : Drawing) (ins other : Inputs α) (lane : Bool)
    (time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    dataOutput d ins lane time = dataOutput d other lane time := by
  unfold dataOutput
  apply pipeline_prefix _ _ _ _ _ horizon ht
  intro s hs
  rw [convertedSignal_prefix d ins other lane s horizon hs h,
    signSignal_prefix d ins other lane s horizon hs h]

theorem miscOutput_prefix (d : Drawing) (ins other : Inputs α) (initial : α)
    (time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    miscOutput d ins initial time = miscOutput d other initial time := by
  unfold miscOutput
  apply pipeline_prefix _ _ _ _ _ horizon ht
  intro s hs
  apply pipeline_prefix _ _ _ _ _ horizon hs
  intro u hu
  apply pipeline_prefix _ _ _ _ _ horizon hu
  intro v hv
  apply pipeline_prefix _ _ _ _ _ horizon hv
  intro w hw
  exact rawMisc_prefix d.config ins other w horizon hw h

theorem outputAt_prefix (d : Drawing) (ins other : Inputs α) (initial : α)
    (port time horizon : Nat) (ht : time ≤ horizon) (h : InputsAgreeThrough ins other horizon) :
    outputAt d ins initial port time = outputAt d other initial port time := by
  unfold outputAt
  split
  · split
    · rw [dataOutput_prefix d ins other false time horizon ht h]
    · split
      · rw [dataOutput_prefix d ins other true time horizon ht h]
      · rw [miscOutput_prefix d ins other initial time horizon ht h]
  · rfl

theorem map_eq_on_members (f g : β → γ) (xs : List β)
    (h : ∀ x, x ∈ xs → f x = g x) : xs.map f = xs.map g := by
  revert h
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx : f x = g x := h x (by simp)
    have hxs : xs.map f = xs.map g := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, hx, hxs]

/-- Every finite execution prefix is independent of the unobserved input future. -/
theorem run_prefix (d : Drawing) (ins other : Inputs α) (initial : α) (horizon : Nat)
    (h : InputsAgreeThrough ins other horizon) :
    run d ins initial horizon = run d other initial horizon := by
  unfold run
  apply map_eq_on_members
  intro port _
  apply congrArg (fun samples => (port, samples))
  apply map_eq_on_members
  intro time ht
  have hb : time < horizon + 1 := List.mem_range.mp ht
  exact outputAt_prefix d ins other initial port time horizon (by omega) h

/-- At phase 8 of 32, both shared RAM and paired ROM deliver the Q1.17 positive
rail independently of the contents of the clamped physical address. -/
theorem fixed18_quarter_endpoint_witness (pack : Bool) :
    let c : Config :=
      { output0 := .sin, output1 := .cos, tableBits := 5, fraction := 0,
        store := 2, packed := pack, width := 18, binaryPoint := 17 }
    needsEndpoint c = true ∧ translateAddress c false 8 = lookupDepth c - 1 ∧
      taggedAddress c false 8 = lookupDepth c ∧
      ∀ (images : Images c) (t : Nat),
        dataOutput (generate c images) (constantInputs c () 8) false (t + totalLatency c) =
          some (makeOutput c false 131071 (some t) (some t)) := by
  intro c
  refine ⟨by decide +revert, by decide +revert, by decide +revert, ?_⟩
  have ht : c.tableBits ≠ 0 := by decide +revert
  have he : endpointAt c (dataLane c false) 8 = true := by decide +revert
  have hn : negateFormula c false 8 = false := by decide +revert
  have hw : endpointWord c false = 131071 := by decide +revert
  have hd : difference c = 2 := needsEndpoint_difference c (by decide +revert)
  intro images t
  have ha := constantInputs_addressAt c () 8 (by decide +revert)
  rw [data_delivery_formula c images _ false t 8 8 ht (ha _ t) (fun _ => ha _ t)]
  simp [eventResult, tableValueAt, he, hd, hn, hw, invertValue, convertValue, show c.format = .fixed from rfl]

/-- A compact resolved-image witness; image values are data, not assumed trigonometry. -/
def packedIndependentConfig : Config :=
  { output0 := .cos, output1 := .sin, indepTheta := true,
    tableBits := 3, fraction := 0, store := 0, width := 4, binaryPoint := 0,
    bramLatency := 0, addLatency := 0, muxLatency := 0, negLatency := 0,
    convLatency := 0, packed := true }

def packedIndependentImages : Images packedIndependentConfig := fun lane k =>
  ⟨if lane = true ∧ k.val = 1 then 1 else 0, by split <;> decide⟩

def packedIndependentInputs : Inputs Nat := fun port _ =>
  if port = 1 then some (.address 0) else if port = 2 then some (.address 1) else none

/-- The second address selects its own coefficient even in packed mode. -/
theorem packed_independent_theta_witness :
    dataOutput (generate packedIndependentConfig packedIndependentImages)
      packedIndependentInputs true 0 =
        some (makeOutput packedIndependentConfig true 1 (some 0) none) ∧
    (packedIndependentImages true ⟨1, by decide⟩).val = 1 := by decide

def startupConfig : Config :=
  { packedIndependentConfig with indepTheta := false, addLatency := 1 }

def startupImages : Images startupConfig := fun _ k =>
  ⟨if k.val = 0 then 7 else 2, by split <;> decide⟩

/-- The initial-address coefficient is a real startup output before the first input event. -/
theorem startup_nonzero_table_witness :
    totalLatency startupConfig = 1 ∧
    dataOutput (generate startupConfig startupImages) (constantInputs startupConfig (0 : Nat) 1)
      false 0 = some (makeOutput startupConfig false 7 none none) ∧
    dataOutput (generate startupConfig startupImages) (constantInputs startupConfig (0 : Nat) 1)
      false 1 = some (makeOutput startupConfig false 2 (some 0) none) := by decide

def floatingAlignmentConfig : Config :=
  { packedIndependentConfig with store := 1, format := .single, convLatency := 1, misc := true }

def floatingAlignmentImages : Images floatingAlignmentConfig := fun _ _ => ⟨1088421888, by decide⟩

/-- Data, control and misc share the extra floating conversion delay. -/
theorem floating_alignment_witness :
    totalLatency floatingAlignmentConfig = 2 ∧
    dataOutput (generate floatingAlignmentConfig floatingAlignmentImages)
      (constantInputs floatingAlignmentConfig (9 : Nat) 4) false 1 =
        some (makeOutput floatingAlignmentConfig false 1088421888 none none) ∧
    dataOutput (generate floatingAlignmentConfig floatingAlignmentImages)
      (constantInputs floatingAlignmentConfig (9 : Nat) 4) false 2 =
        some (makeOutput floatingAlignmentConfig false 3235905536 (some 0) (some 0)) ∧
    miscOutput (generate floatingAlignmentConfig floatingAlignmentImages)
      (constantInputs floatingAlignmentConfig (9 : Nat) 4) 0 2 = some ⟨9, some 0⟩ := by decide

end Casper.Blocks.CosinFamily
