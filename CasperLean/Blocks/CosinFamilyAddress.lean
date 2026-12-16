import CasperLean.Blocks.CosinFamilyConfig

/-!
The combinational arithmetic inside both `add_convert_init` subsystems in
`cosin_init.m`. Registers are interpreted separately by the family
execution module. These definitions retain the source's physical address
saturation and function-dependent sign offset.

The network is composed from explicit slice, two-bit wrapping addition,
concatenation, bounded unsigned subtraction, one-bit mux and saturating convert
operations. The independent formulas below use direct arithmetic and make no
call to the network interpreter or its primitives.

The upper-bit Slice and unsigned AddSub defaults are explicit assumptions.
Convert2 saturates the physical address. With quarter-wave symmetry, a
pre-convert endpoint bit selects the missing sample in every format.
-/

namespace Casper.Blocks.CosinFamily

def laneWave (c : Config) (lane : Bool) : Wave :=
  if lane then c.output1 else c.output0

def laneLookup (c : Config) (lane : Bool) : Wave :=
  if lane then (derive c).lookup1 else (derive c).lookup0

/-- Source one-based `find` difference, with an added period before Nat subtraction. -/
def directionOffset (lookup output : Wave) : Nat :=
  (waveIndex output + 4 - waveIndex lookup) % 4

theorem directionOffset_matches_signed_modulo (lookup output : Wave) :
    (directionOffset lookup output : Int) =
      ((waveIndex output : Int) - (waveIndex lookup : Int)) % 4 := by
  cases lookup <;> cases output <;> decide

def inversionOffset (storage : Nat) (lookup output : Wave) : Nat :=
  if storage = 2 ∧ isCosine lookup = true
  then (directionOffset lookup output + 1) % 4
  else directionOffset lookup output

def addressLowSlice (bits value : Nat) : Nat := value % 2 ^ bits

def addressQuadrantSlice (fullBits value : Nat) : Nat :=
  (value / 2 ^ (fullBits - 2)) % 4

def addressAddTwoBits (x y : Nat) : Nat := (x + y) % 4

def addressConcat (lowBits high low : Nat) : Nat := high * 2 ^ lowBits + low

/-- Subtraction in the represented unsigned output width. -/
def addressSubtract (bits x y : Nat) : Nat :=
  ((x % 2 ^ bits) + 2 ^ bits - (y % 2 ^ bits)) % 2 ^ bits

def addressMux (select lowInput one : Nat) : Nat := if select = 0 then lowInput else one

def addressConvert (bits value : Nat) : Nat :=
  if value < 2 ^ bits then value else 2 ^ bits - 1

def addressNetwork (fullBits lookupBits storage : Nat) (lookup output : Wave)
    (theta : Nat) : Nat :=
  let direction := directionOffset lookup output
  let quadrant := addressQuadrantSlice fullBits theta
  let shifted := addressAddTwoBits quadrant direction
  let routed := if direction = 0 ∧ storage = 0 then theta else
    addressConcat (fullBits - 2) shifted (addressLowSlice (fullBits - 2) theta)
  let low := addressLowSlice lookupBits routed
  let candidate := if storage = 2 then
    addressMux (addressLowSlice 1 shifted) low
      (addressSubtract (lookupBits + 1) (2 ^ lookupBits) low)
    else low
  addressConvert lookupBits candidate

def negateNetwork (fullBits storage : Nat) (lookup output : Wave) (theta : Nat) : Bool :=
  if storage = 0 then false else
  let quadrant := addressQuadrantSlice fullBits theta
  let shifted := addressAddTwoBits quadrant (inversionOffset storage lookup output)
  decide ((shifted / 2) % 2 = 1)

/-- Independent closed-form arithmetic specification; no network primitive is called. -/
def foldAddressFormula (fullBits lookupBits storage direction theta : Nat) : Nat :=
  let quadrant := (theta / 2 ^ (fullBits - 2)) % 4
  let shifted := (quadrant + direction) % 4
  let routed := if direction = 0 ∧ storage = 0 then theta else
    shifted * 2 ^ (fullBits - 2) + theta % 2 ^ (fullBits - 2)
  let low := routed % 2 ^ lookupBits
  if storage = 2 then
    min (2 ^ lookupBits - 1)
      (if shifted % 2 = 1 then 2 ^ lookupBits - low else low)
  else low

/-- Independent sign specification uses a quadrant threshold rather than bit slicing. -/
def foldNegateFormula (fullBits storage offset theta : Nat) : Bool :=
  if storage = 0 then false else
    decide (2 ≤ ((theta / 2 ^ (fullBits - 2)) % 4 + offset) % 4)

theorem addressPower_pos (bits : Nat) : 0 < 2 ^ bits :=
  Nat.pow_pos (by decide)

theorem addressLowSlice_lt (bits value : Nat) : addressLowSlice bits value < 2 ^ bits :=
  Nat.mod_lt _ (addressPower_pos bits)

theorem addressConvert_lt (bits value : Nat) : addressConvert bits value < 2 ^ bits := by
  have hp := addressPower_pos bits
  unfold addressConvert
  split <;> omega

theorem addressConvert_eq_min (bits value : Nat) :
    addressConvert bits value = min (2 ^ bits - 1) value := by
  have hp := addressPower_pos bits
  by_cases hv : value < 2 ^ bits
  · have hle : value ≤ 2 ^ bits - 1 := by omega
    simp [addressConvert, hv, Nat.min_eq_right hle]
  · have hle : 2 ^ bits - 1 ≤ value := by omega
    simp [addressConvert, hv, Nat.min_eq_left hle]

theorem addressConvert_lowSlice (bits value : Nat) :
    addressConvert bits (addressLowSlice bits value) = addressLowSlice bits value := by
  simp [addressConvert, addressLowSlice_lt bits value]

/-- The reflection subtraction never underflows and fits in the extra source bit. -/
theorem addressSubtract_reflection (bits low : Nat) (h : low < 2 ^ bits) :
    addressSubtract (bits + 1) (2 ^ bits) low = 2 ^ bits - low := by
  have hp := addressPower_pos bits
  have hx : 2 ^ bits < 2 ^ (bits + 1) := by
    rw [Nat.pow_succ]
    omega
  have hy : low < 2 ^ (bits + 1) := by omega
  have hs : 2 ^ bits - low < 2 ^ (bits + 1) := by
    rw [Nat.pow_succ]
    omega
  have heq : 2 ^ bits + 2 ^ (bits + 1) - low =
      (2 ^ bits - low) + 2 ^ (bits + 1) := by omega
  unfold addressSubtract
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, heq, Nat.add_mod]
  simp [Nat.mod_eq_of_lt hs]

theorem addressMux_oneBit (select lowInput one : Nat) (h : select < 2) :
    addressMux select lowInput one = if select = 1 then one else lowInput := by
  by_cases hz : select = 0
  · simp [addressMux, hz]
  · have ho : select = 1 := by omega
    simp [addressMux, ho]

theorem addressNetwork_eq_formula (fullBits lookupBits storage : Nat)
    (lookup output : Wave) (theta : Nat) :
    addressNetwork fullBits lookupBits storage lookup output theta =
      foldAddressFormula fullBits lookupBits storage (directionOffset lookup output) theta := by
  unfold addressNetwork foldAddressFormula
  dsimp only
  by_cases hs : storage = 2
  · simp only [hs, ↓reduceIte]
    rw [addressSubtract_reflection _ _ (addressLowSlice_lt _ _)]
    rw [addressMux_oneBit _ _ _ (addressLowSlice_lt 1 _)]
    rw [addressConvert_eq_min]
    simp [addressLowSlice, addressQuadrantSlice, addressAddTwoBits, addressConcat]
  · simp only [hs, ↓reduceIte]
    rw [addressConvert_lowSlice]
    rfl

theorem negateNetwork_eq_formula (fullBits storage : Nat)
    (lookup output : Wave) (theta : Nat) :
    negateNetwork fullBits storage lookup output theta =
      foldNegateFormula fullBits storage (inversionOffset storage lookup output) theta := by
  unfold negateNetwork foldNegateFormula
  by_cases hs : storage = 0
  · simp [hs]
  · simp only [hs, ↓reduceIte, addressQuadrantSlice, addressAddTwoBits]
    have hq : ((theta / 2 ^ (fullBits - 2)) % 4 +
        inversionOffset storage lookup output) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hiff : ((((theta / 2 ^ (fullBits - 2)) % 4 +
        inversionOffset storage lookup output) % 4) / 2) % 2 = 1 ↔
        2 ≤ ((theta / 2 ^ (fullBits - 2)) % 4 +
          inversionOffset storage lookup output) % 4 := by omega
    simp only [hiff]

theorem derivedDifference_eq_store (c : Config) :
    (derive c).fullBits - (derive c).lookupBits = (derive c).store := by
  have hs := normalizedStore_le_fullBits c
  change (derive c).fullBits - ((derive c).fullBits - (derive c).store) =
    (derive c).store
  omega

/-- The actual source computes `diff_bits = full_cycle_bits - lookup_bits`. -/
def translateAddress (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  let g := derive c
  addressNetwork (addressBits c) g.lookupBits ((addressBits c) - g.lookupBits)
    (laneLookup c lane) (laneWave c lane) theta

def negateFlag (c : Config) (lane : Bool) (theta : Nat) : Bool :=
  let g := derive c
  negateNetwork (addressBits c) ((addressBits c) - g.lookupBits)
    (laneLookup c lane) (laneWave c lane) theta

def addressFormula (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  let g := derive c
  foldAddressFormula (addressBits c) g.lookupBits (difference c)
    (directionOffset (laneLookup c lane) (laneWave c lane)) theta

def negateFormula (c : Config) (lane : Bool) (theta : Nat) : Bool :=
  foldNegateFormula (addressBits c) (difference c)
    (inversionOffset (difference c) (laneLookup c lane) (laneWave c lane)) theta

/-- Every composed address primitive is discharged; no address-correctness premise. -/
theorem translateAddress_eq_formula (c : Config) (lane : Bool) (theta : Nat) :
    translateAddress c lane theta = addressFormula c lane theta := by
  unfold translateAddress addressFormula
  dsimp only
  unfold difference
  rw [addressNetwork_eq_formula]

theorem negateFlag_eq_formula (c : Config) (lane : Bool) (theta : Nat) :
    negateFlag c lane theta = negateFormula c lane theta := by
  unfold negateFlag negateFormula
  dsimp only
  unfold difference
  rw [negateNetwork_eq_formula]

theorem translateAddress_lt_lookupDepth (c : Config) (lane : Bool) (theta : Nat) :
    translateAddress c lane theta < lookupDepth c := by
  unfold translateAddress addressNetwork lookupDepth
  exact addressConvert_lt _ _

theorem addressFormula_lt_lookupDepth (c : Config) (lane : Bool) (theta : Nat) :
    addressFormula c lane theta < lookupDepth c := by
  rw [← translateAddress_eq_formula]
  exact translateAddress_lt_lookupDepth c lane theta

def addressChildDifference (c : Config) : Nat :=
  (addressBits c) - (derive c).lookupBits

def addressChildShifted (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  addressAddTwoBits (addressQuadrantSlice (addressBits c) theta)
    (directionOffset (laneLookup c lane) (laneWave c lane))

def addressChildLow (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  let g := derive c
  let direction := directionOffset (laneLookup c lane) (laneWave c lane)
  let routed := if direction = 0 ∧ addressChildDifference c = 0 then theta else
    addressConcat ((addressBits c) - 2) (addressChildShifted c lane theta)
      (addressLowSlice ((addressBits c) - 2) theta)
  addressLowSlice g.lookupBits routed

def addressChildReflected (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  addressSubtract ((derive c).lookupBits + 1) (2 ^ (derive c).lookupBits)
    (addressChildLow c lane theta)

def addressChildControl (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  addressLowSlice 1 (addressChildShifted c lane theta)

theorem addressChildControl_oneBit (c : Config) (lane : Bool) (theta : Nat) :
    addressChildControl c lane theta < 2 := addressLowSlice_lt 1 _

def addressChildCandidate (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  if addressChildDifference c = 2 then
    addressMux (addressChildControl c lane theta) (addressChildLow c lane theta)
      (addressChildReflected c lane theta)
  else addressChildLow c lane theta

theorem addressChild_arithmetic (c : Config) (lane : Bool) (theta : Nat) :
    addressConvert (derive c).lookupBits (addressChildCandidate c lane theta) =
      translateAddress c lane theta := rfl

/-- A virtual address encodes the separate endpoint bit alongside Convert2. -/
def addressCode (c : Config) (candidate : Nat) : Nat :=
  if needsEndpoint c && candidate == lookupDepth c then lookupDepth c
  else addressConvert (derive c).lookupBits candidate

def taggedAddress (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  addressCode c (addressChildCandidate c lane theta)

/-- Independent address before the unsigned clamp, using only natural arithmetic. -/
def candidateFormula (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  let dir := directionOffset (laneLookup c lane) (laneWave c lane)
  let lowBits := addressBits c - 2
  let shifted := ((theta / 2^lowBits) % 4 + dir) % 4
  let rotated := if dir = 0 ∧ difference c = 0 then theta else
    shifted * 2^lowBits + theta % 2^lowBits
  let low := rotated % lookupDepth c
  if difference c = 2 then
    (if shifted % 2 = 1 then lookupDepth c - low else low)
  else low

theorem candidate_formula (c : Config) (lane : Bool) (theta : Nat) :
    addressChildCandidate c lane theta = candidateFormula c lane theta := by
  unfold addressChildCandidate addressChildReflected
  have hl : addressChildLow c lane theta < 2^(derive c).lookupBits := addressLowSlice_lt _ _
  rw [addressSubtract_reflection _ _ hl, addressMux_oneBit _ _ _ (addressChildControl_oneBit c lane theta)]
  rfl

def endpointAt (c : Config) (lane : Bool) (theta : Nat) : Bool :=
  needsEndpoint c && candidateFormula c lane theta == lookupDepth c

def taggedFormula (c : Config) (lane : Bool) (theta : Nat) : Nat :=
  if endpointAt c lane theta then lookupDepth c else addressFormula c lane theta

theorem taggedAddress_formula (c : Config) (lane : Bool) (theta : Nat) :
    taggedAddress c lane theta = taggedFormula c lane theta := by
  unfold taggedAddress addressCode taggedFormula endpointAt
  rw [addressChild_arithmetic, translateAddress_eq_formula, candidate_formula]

theorem candidate_bound (c : Config) (lane : Bool) (theta : Nat) :
    addressChildCandidate c lane theta ≤ lookupDepth c := by
  have h : addressChildLow c lane theta < lookupDepth c := addressLowSlice_lt _ _
  unfold addressChildCandidate addressMux addressChildReflected
  rw [addressSubtract_reflection _ _ h]
  split <;> try exact Nat.le_of_lt h
  split
  · exact Nat.le_of_lt h
  · exact Nat.sub_le _ _

theorem directionOffset_self (w : Wave) : directionOffset w w = 0 := by
  cases w <;> decide

theorem packedLookup_eq_output (c : Config) (lane : Bool)
    (hp : (derive c).packed = true) (hn : negativeRail c = false) : laneLookup c lane = laneWave c lane := by
  change normalizedPacked c = true at hp
  cases lane <;> simp [laneLookup, laneWave, derive, hp, selectLookup, hn]

theorem packedDirection_zero (c : Config) (lane : Bool)
    (hp : (derive c).packed = true) (hn : negativeRail c = false) :
    directionOffset (laneLookup c lane) (laneWave c lane) = 0 := by
  rw [packedLookup_eq_output c lane hp hn]
  exact directionOffset_self _

/-- With unmodified bases, both packed functions translate the same theta identically. -/
theorem packed_addresses_agree (c : Config) (theta : Nat)
    (hp : (derive c).packed = true) (hn : negativeRail c = false) :
    translateAddress c false theta = translateAddress c true theta := by
  simp [translateAddress, addressNetwork, packedDirection_zero c false hp hn,
    packedDirection_zero c true hp hn]

theorem fullStorage_never_negates (c : Config) (lane : Bool) (theta : Nat)
    (hs : difference c = 0) : negateFlag c lane theta = false := by
  rw [negateFlag_eq_formula]
  simp [negateFormula, foldNegateFormula, hs]

/-- Paired ROMs discard lane one's physical address but retain its endpoint bit. -/
theorem paired_endpoints_agree (c : Config) (theta : Nat) (hp : paired c = true) :
    endpointAt c false theta = endpointAt c true theta := by
  simp [paired] at hp
  obtain ⟨⟨⟨⟨hpack, _⟩, _⟩, _⟩, hnarrow⟩ := hp
  have hn : negativeRail c = false := by simp [negativeRail, hnarrow]
  simp only [endpointAt, candidateFormula, packedDirection_zero c false hpack hn,
    packedDirection_zero c true hpack hn]

/-- Convert2 still clamps the physical read address beneath the endpoint mux. -/
theorem quarter_endpoint_saturates :
    addressNetwork 3 1 2 .sin .sin 2 = 1 ∧
      addressSubtract 2 2 0 = 2 ∧ addressConvert 1 2 = 1 := by decide

theorem unsigned_subtraction_wrap_witness : addressSubtract 2 0 1 = 3 := by decide

/-- All four quadrants, for all requested functions against the shared sine basis. -/
theorem quarter_all_signs :
    ([0, 2, 4, 6].map (negateNetwork 3 2 .sin .cos)) = [false, true, true, false] ∧
    ([0, 2, 4, 6].map (negateNetwork 3 2 .sin .negSin)) = [true, true, false, false] ∧
    ([0, 2, 4, 6].map (negateNetwork 3 2 .sin .negCos)) = [true, false, false, true] ∧
    ([0, 2, 4, 6].map (negateNetwork 3 2 .sin .sin)) = [false, false, true, true] := by
  decide

theorem quarter_cosine_basis_offset :
    inversionOffset 2 .cos .cos = 1 ∧
      ([0, 2, 4, 6].map (negateNetwork 3 2 .cos .cos)) =
        [false, true, true, false] := by decide

theorem half_all_signs :
    ([0, 2, 4, 6].map (negateNetwork 3 1 .cos .cos)) = [false, false, true, true] ∧
    ([0, 2, 4, 6].map (negateNetwork 3 1 .cos .negSin)) = [false, true, true, false] ∧
    ([0, 2, 4, 6].map (negateNetwork 3 1 .cos .negCos)) = [true, true, false, false] ∧
    ([0, 2, 4, 6].map (negateNetwork 3 1 .cos .sin)) = [true, false, false, true] := by
  decide

theorem direct_rotation_distinguishes_functions :
    addressNetwork 3 3 0 .cos .cos 0 = 0 ∧
    addressNetwork 3 3 0 .cos .negSin 0 = 2 ∧
    addressNetwork 3 3 0 .cos .negCos 0 = 4 ∧
    addressNetwork 3 3 0 .cos .sin 0 = 6 := by decide

/- Exact source equations for local constructors and their compositions. -/

theorem laneWave_equation (c : Config) (lane : Bool) :
    laneWave c lane = (show Wave from
      if lane then c.output1 else c.output0) := rfl

theorem laneLookup_equation (c : Config) (lane : Bool) :
    laneLookup c lane = (show Wave from
      if lane then (derive c).lookup1 else (derive c).lookup0) := rfl

theorem directionOffset_equation (lookup output : Wave) :
    directionOffset lookup output = (show Nat from
      (waveIndex output + 4 - waveIndex lookup) % 4) := rfl

theorem inversionOffset_equation (storage : Nat) (lookup output : Wave) :
    inversionOffset storage lookup output = (show Nat from
      if storage = 2 ∧ isCosine lookup = true
      then (directionOffset lookup output + 1) % 4
      else directionOffset lookup output) := rfl

theorem translateAddress_equation (c : Config) (lane : Bool) (theta : Nat) :
    translateAddress c lane theta = (show Nat from
      let g := derive c
      addressNetwork (addressBits c) g.lookupBits ((addressBits c) - g.lookupBits)
        (laneLookup c lane) (laneWave c lane) theta) := rfl

theorem negateFlag_equation (c : Config) (lane : Bool) (theta : Nat) :
    negateFlag c lane theta = (show Bool from
      let g := derive c
      negateNetwork (addressBits c) ((addressBits c) - g.lookupBits)
        (laneLookup c lane) (laneWave c lane) theta) := rfl

theorem addressChildDifference_equation (c : Config) :
    addressChildDifference c = (show Nat from
      (addressBits c) - (derive c).lookupBits) := rfl

theorem addressChildShifted_equation (c : Config) (lane : Bool) (theta : Nat) :
    addressChildShifted c lane theta = (show Nat from
      addressAddTwoBits (addressQuadrantSlice (addressBits c) theta)
        (directionOffset (laneLookup c lane) (laneWave c lane))) := rfl

theorem addressChildLow_equation (c : Config) (lane : Bool) (theta : Nat) :
    addressChildLow c lane theta = (show Nat from
      let g := derive c
      let direction := directionOffset (laneLookup c lane) (laneWave c lane)
      let routed := if direction = 0 ∧ addressChildDifference c = 0 then theta else
        addressConcat ((addressBits c) - 2) (addressChildShifted c lane theta)
          (addressLowSlice ((addressBits c) - 2) theta)
      addressLowSlice g.lookupBits routed) := rfl

theorem addressChildReflected_equation (c : Config) (lane : Bool) (theta : Nat) :
    addressChildReflected c lane theta = (show Nat from
      addressSubtract ((derive c).lookupBits + 1) (2 ^ (derive c).lookupBits)
        (addressChildLow c lane theta)) := rfl

theorem addressChildControl_equation (c : Config) (lane : Bool) (theta : Nat) :
    addressChildControl c lane theta = (show Nat from
      addressLowSlice 1 (addressChildShifted c lane theta)) := rfl

theorem addressChildCandidate_equation (c : Config) (lane : Bool) (theta : Nat) :
    addressChildCandidate c lane theta = (show Nat from
      if addressChildDifference c = 2 then
        addressMux (addressChildControl c lane theta) (addressChildLow c lane theta)
          (addressChildReflected c lane theta)
      else addressChildLow c lane theta) := rfl

theorem addressCode_equation (c : Config) (candidate : Nat) :
    addressCode c candidate = (show Nat from
      if needsEndpoint c && candidate == lookupDepth c then lookupDepth c
      else addressConvert (derive c).lookupBits candidate) := rfl

theorem taggedAddress_equation (c : Config) (lane : Bool) (theta : Nat) :
    taggedAddress c lane theta = (show Nat from
      addressCode c (addressChildCandidate c lane theta)) := rfl

end Casper.Blocks.CosinFamily
