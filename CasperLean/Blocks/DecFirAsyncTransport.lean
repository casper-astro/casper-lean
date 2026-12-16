import CasperLean.Blocks.DecFirAsyncHistory
import CasperLean.Blocks.DecFirAsyncComposition
import CasperLean.Blocks.DecFirAsyncProvenance

/-!
# Public input identity through every resolved bus recoding

The transport's source-clock label is connected here to its actual payload.
`transportRecode` is an independent finite combinational transformation of one
public input value. It contains no clocks, register histories, or circuit
execution. Every decoded/repacked column boundary remains visible, including
arbitrary resolved Slice offsets. Therefore the general result does not claim
lane preservation for a vendor policy that actually selects a different lane.

The transport and the accepted tap bypass state are two views of the same
physical registers, as established by the Composition module. The state
inventories are not physical register counts: their function tails beyond a
configured depth and the unused backward fields in unfolded taps are ghost
representation fields, and transport/bypass views must not be added together.
-/

namespace CasperLean.DecFirAsync

open CasperLean.FirTapAsync CasperLean.FirColAsync

/-- Accumulated, purely combinational decoding/repacking of one public input.
The stage order is the source's forward order followed by its reflected order.
No assumed vendor Slice layout is substituted for the resolved policies. -/
def transportRecode (c : Config) : Nat → WirePort → WirePort
  | 0, port => port
  | k + 1, port =>
      let child := columnConfig c (stageColumn c k)
      encodePort child (decodePort child (transportRecode c k port))

theorem transport_recode_origin (c : Config) (stage : Nat) (port : WirePort) :
    (transportRecode c stage port).origin = port.origin := by
  induction stage with
  | zero => rfl
  | succ k ih => exact ih

/-- The resolved decoder written entirely as an operation on the packed word.
The real/imaginary field offsets remain explicit policy values. -/
def packedPairAt (c : ColumnConfig) (bits i : Nat) : Pair :=
  ⟨decodeField c.inputFormat
      (rawField c.inputFormat.width
        (c.policies.sliceOffsets (2 * c.size) c.inputFormat.width (2 * i)) bits),
   decodeField c.inputFormat
      (rawField c.inputFormat.width
        (c.policies.sliceOffsets (2 * c.size) c.inputFormat.width (2 * i + 1)) bits)⟩

def packedBoundaryWord (c : ColumnConfig) (bits : Nat) : Nat :=
  packedPairs c.inputFormat ((List.range c.size).map (packedPairAt c bits))

/-- An accumulated transformation of only the original public word.
It neither reads scalar payloads nor consults a transport execution. -/
def packedTransportWord (c : Config) : Nat → Nat → Nat
  | 0, bits => bits
  | k + 1, bits => packedBoundaryWord (columnConfig c (stageColumn c k))
      (packedTransportWord c k bits)

theorem packed_recode_reads_only_word (c : Config) (stage : Nat) (port : WirePort)
    (hb : c.busInput = true) :
    (transportRecode c stage port).bits = packedTransportWord c stage port.bits := by
  induction stage with
  | zero => rfl
  | succ k ih =>
      have hbus : (columnConfig c (stageColumn c k)).busInput = true := hb
      simp only [transportRecode, encodePort, decodePort, inputPair, hbus,
        Bool.false_eq_true, ↓reduceIte, toColumnInput, packedTransportWord,
        packedBoundaryWord, ih]
      rfl

/-- Data and event identity are inseparable: a non-startup wire value is the
explicit accumulated transformation of the public value at its identified
input clock. This includes packed data, scalar data, arbitrary Slice policies,
arbitrary initial contents, and arbitrary stalls. -/
theorem wire_value_of_origin (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (stage t n : Nat)
    (ho : (wirePort c initial dv input stage t).origin = some n) :
    wirePort c initial dv input stage t =
      transportRecode c stage (inputPort input n) := by
  induction stage generalizing t n with
  | zero =>
      have hn : t = n := Option.some.inj ho
      subst n
      rfl
  | succ k ih =>
      let child := columnConfig c (stageColumn c k)
      let P : WireSample → Prop := fun x => ∀ n, x.origin = some n →
        x = decodePort child (transportRecode c k (inputPort input n))
      have hi : ∀ j, P (wireInitial initial k j) := by
        intro j n hn
        simp [wireInitial] at hn
      have hx : ∀ u, P (decodePort child (wirePort c initial dv input k u)) := by
        intro u n hn
        change decodePort child (wirePort c initial dv input k u) = _
        rw [ih u n hn]
      have hp := pipeOut_preserves P 1 (wireInitial initial k) (activeEnable c dv)
        (fun u => decodePort child (wirePort c initial dv input k u)) hi hx t
      exact congrArg (encodePort child) (hp n ho)

/-- In the packed interface, the actual word is obtained from the public
input word at the exact enabled-event source clock, with every recoding kept.
No equality of payloads is used to infer that clock. -/
theorem packed_wire_word_of_origin (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (stage t n : Nat)
    (ho : (wirePort c initial dv input stage t).origin = some n) :
    (wirePort c initial dv input stage t).bits =
      (transportRecode c stage (inputPort input n)).bits :=
  congrArg WirePort.bits (wire_value_of_origin c initial dv input stage t n ho)

/-- Direct public-bit-word form of the identity theorem. The event timestamp
is independent of equal payloads; the RHS contains only the original bits and
the explicitly resolved, combinational Slice/packing operations. -/
theorem packed_public_bits_of_origin (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (stage t n : Nat)
    (hb : c.busInput = true)
    (ho : (wirePort c initial dv input stage t).origin = some n) :
    (wirePort c initial dv input stage t).bits =
      packedTransportWord c stage (input n).bits := by
  rw [packed_wire_word_of_origin c initial dv input stage t n ho,
    packed_recode_reads_only_word c stage (inputPort input n) hb]
  rfl

theorem packed_column_front_from_public_bits (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t n : Nat)
    (hb : c.busInput = true)
    (ho : (wirePort c initial.transport dv input j t).origin = some n) :
    inputPair (columnConfig c j) (columnSignals c initial dv input j t) false i =
      packedPairAt (columnConfig c j) (packedTransportWord c j (input n).bits) i := by
  have hbus : (columnConfig c j).busInput = true := hb
  simp only [inputPair, hbus, Bool.false_eq_true, ↓reduceIte,
    columnSignals, toColumnInput, packedPairAt,
    packed_public_bits_of_origin c initial.transport dv input j t n hb ho]

theorem packed_column_back_from_public_bits (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t n : Nat)
    (hb : c.busInput = true)
    (ho : (wirePort c initial.transport dv input (backwardStage c j) t).origin = some n) :
    inputPair (columnConfig c j) (columnSignals c initial dv input j t) true i =
      packedPairAt (columnConfig c j)
        (packedTransportWord c (backwardStage c j) (input n).bits) i := by
  have hbus : (columnConfig c j).busInput = true := hb
  simp only [inputPair, hbus, ↓reduceIte, columnSignals, toColumnInput, packedPairAt,
    packed_public_bits_of_origin c initial.transport dv input (backwardStage c j) t n hb ho]

/-- Packed arithmetic values at a contribution clock, written solely in terms
of the two identified original public bit words. Every source decoding,
backward lane reversal, preadd policy and coefficient multiplication is kept.
-/
theorem packed_product_from_public_bits (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t front back : Nat)
    (hbus : c.busInput = true)
    (hf : (wirePort c initial.transport dv input j t).origin = some front)
    (hb : (wirePort c initial.transport dv input (backwardStage c j) t).origin = some back) :
    columnEventProduct (columnConfig c j) (columnSignalSpec c initial dv input j t) i =
      let a := packedPairAt (columnConfig c j)
        (packedTransportWord c j (input front).bits) i
      let b := packedPairAt (columnConfig c j)
        (packedTransportWord c (backwardStage c j) (input back).bits)
        (reverseLane (columnConfig c j).size i)
      mulPair (columnTapConfig (columnConfig c j) i)
        (foldedInput (columnTapConfig (columnConfig c j) i)
          ⟨a.real, a.imag, b.real, b.imag⟩) := by
  rw [← column_signal_contract c initial dv input]
  simp only [columnEventProduct, tapInput,
    packed_column_front_from_public_bits c initial dv input j i t front hbus hf,
    packed_column_back_from_public_bits c initial dv input j
      (reverseLane (columnConfig c j).size i) t back hbus hb]

/-- Unfolded arithmetic does not require the nonexistent backward contribution
to have left startup; only its actual forward source event is a premise. -/
theorem unfolded_packed_product_from_public_bits (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t front : Nat)
    (hbus : c.busInput = true) (hunfold : c.folded = false)
    (hf : (wirePort c initial.transport dv input j t).origin = some front) :
    columnEventProduct (columnConfig c j) (columnSignalSpec c initial dv input j t) i =
      mulPair (columnTapConfig (columnConfig c j) i)
        (packedPairAt (columnConfig c j) (packedTransportWord c j (input front).bits) i) := by
  have hd : (columnTapConfig (columnConfig c j) i).doubled = false := hunfold
  rw [← column_signal_contract c initial dv input]
  simp only [columnEventProduct, foldedInput, hd, Bool.false_eq_true, ↓reduceIte,
    directPair, tapInput,
    packed_column_front_from_public_bits c initial dv input j i t front hbus hf]

/-- Decoding signed or unsigned two's-complement fields and repacking their
bits preserves the selected field exactly, modulo its declared width. -/
theorem packed_encode_decode_field (format : WordFormat) (bits : Nat) :
    encodeField format (decodeField format bits) = bits % 2 ^ format.width := by
  simp [encodeField, decodeField, overflowCode, Int.emod_add_emod,
    WordFormat.modulus, powerTwo]
  change ((bits % 2 ^ format.width : Nat) : Int).toNat = _
  rfl

theorem transport_pack_unpacked_digits (base count bits : Nat) :
    packDigits base (unpackDigits base count bits) = bits % base ^ count := by
  induction count generalizing bits with
  | zero => simp [unpackDigits, packDigits, Nat.mod_one]
  | succ n ih =>
      simp only [unpackDigits, packDigits, ih]
      rw [Nat.pow_succ, Nat.mul_comm (base ^ n) base, Nat.mod_mul]

theorem transport_pack_unpacked_bus (width count bits : Nat) :
    packBus width (unpackBus width count bits) = bits % 2 ^ (width * count) := by
  simp only [packBus, unpackBus, List.reverse_reverse,
    transport_pack_unpacked_digits, Nat.pow_mul]

theorem transport_unpacked_digit (base count bits i : Nat) (hi : i < count) :
    (unpackDigits base count bits)[i]'(by rw [unpackDigits_length]; exact hi) =
      bits / base ^ i % base := by
  induction count generalizing bits i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => simp [unpackDigits]
      | succ i =>
          simp only [unpackDigits, List.getElem_cons_succ]
          rw [ih (bits / base) i (by omega)]
          simp only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm base]

def canonicalPackedFields (count width bits : Nat) : List Nat :=
  (List.range count).map fun i => rawField width ((count - 1 - i) * width) bits

/-- The canonical MSB-first Slice layout enumerates precisely the packed
word's fields; this is proved from extraction/packing arithmetic. -/
theorem canonical_fields_are_unpacked (count width bits : Nat) :
    canonicalPackedFields count width bits = unpackBus width count bits := by
  apply List.ext_getElem
  · simp [canonicalPackedFields, unpackBus_length]
  · intro i hi hi'
    have hic : i < count := by simpa [canonicalPackedFields] using hi
    simp only [canonicalPackedFields, List.getElem_map, List.getElem_range]
    simp only [unpackBus, List.getElem_reverse, unpackDigits_length]
    rw [transport_unpacked_digit _ _ _ _ (by omega)]
    simp only [rawField]
    rw [Nat.mul_comm (count - 1 - i) width, Nat.pow_mul]

theorem canonical_fields_roundtrip (count width bits : Nat) :
    packBus width (canonicalPackedFields count width bits) =
      bits % 2 ^ (width * count) := by
  rw [canonical_fields_are_unpacked, transport_pack_unpacked_bus]

theorem transport_paired_range {α : Type} (count : Nat) (f : Nat → α) :
    (List.range count).flatMap (fun i => [f (2 * i), f (2 * i + 1)]) =
      (List.range (2 * count)).map f := by
  induction count with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add]
      simp
      rfl

theorem canonical_packed_boundary (c : ColumnConfig) (bits : Nat)
    (hoff : c.policies.sliceOffsets = msbSliceOffset) :
    packedBoundaryWord c bits = bits % 2 ^ (c.inputFormat.width * (2 * c.size)) := by
  have hfields :
      (pairFields ((List.range c.size).map (packedPairAt c bits))).map
        (encodeField c.inputFormat) = canonicalPackedFields (2 * c.size) c.inputFormat.width bits := by
    simp only [pairFields, List.flatMap_map, List.map_flatMap, List.map_cons,
      List.map_nil, packedPairAt, packed_encode_decode_field, hoff,
      msbSliceOffset, rawField, Nat.mod_mod]
    exact transport_paired_range c.size
      (fun k => bits / 2 ^ ((2 * c.size - 1 - k) * c.inputFormat.width) % 2 ^ c.inputFormat.width)
  unfold packedBoundaryWord packedPairs
  rw [hfields, canonical_fields_roundtrip]

theorem transport_stage_column_in_range (c : Config) (k : Nat)
    (hc : 0 < c.columnCount) : stageColumn c k < c.columnCount := by
  unfold stageColumn
  split
  · assumption
  · omega

/-- With canonical MSB-first slices and the resolved equal child sizes, each
boundary preserves the entire declared packed word. Unbounded Nat inputs are
explicitly reduced modulo the physical public word width at the first stage.
-/
theorem canonical_packed_transport_word (c : Config) (bits : Nat)
    (hc : 0 < c.columnCount)
    (hs : ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs)
    (hoff : ∀ j, j < c.columnCount → (columnConfig c j).policies.sliceOffsets = msbSliceOffset)
    (stage : Nat) : 0 < stage →
    packedTransportWord c stage bits = bits % 2 ^ (c.inputFormat.width * (2 * c.nInputs)) := by
  induction stage with
  | zero => intro h; omega
  | succ k ih =>
      intro _
      have hj := transport_stage_column_in_range c k hc
      rw [packedTransportWord, canonical_packed_boundary _ _ (hoff _ hj), hs _ hj]
      change packedTransportWord c k bits % 2 ^ (c.inputFormat.width * (2 * c.nInputs)) = _
      cases k with
      | zero => rfl
      | succ k => rw [ih (by omega), Nat.mod_mod]

/-- Canonical physical-width public words are unchanged by the entire bus
transport. This is a proved no-loss/no-reordering bit identity, conditional on
explicitly resolved canonical offsets, not on assumed decoder correctness. -/
theorem canonical_packed_public_word (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (stage t n : Nat)
    (hbus : c.busInput = true) (hc : 0 < c.columnCount)
    (hs : ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs)
    (hoff : ∀ j, j < c.columnCount → (columnConfig c j).policies.sliceOffsets = msbSliceOffset)
    (hwidth : (input n).bits < 2 ^ (c.inputFormat.width * (2 * c.nInputs)))
    (ho : (wirePort c initial dv input stage t).origin = some n) :
    (wirePort c initial dv input stage t).bits = (input n).bits := by
  rw [packed_public_bits_of_origin c initial dv input stage t n hbus ho]
  cases stage with
  | zero => rfl
  | succ k =>
      rw [canonical_packed_transport_word c (input n).bits hc hs hoff _ (by omega),
        Nat.mod_eq_of_lt hwidth]

/-- Every canonical front lane is decoded from its original public word, at
the identified source clock. The original public word's two fields retain
their real/imaginary positions and declared signed decoding. -/
theorem canonical_packed_front_lane (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t n : Nat)
    (hbus : c.busInput = true) (hc : 0 < c.columnCount)
    (hs : ∀ k, k < c.columnCount → (columnConfig c k).size = c.nInputs)
    (hoff : ∀ k, k < c.columnCount → (columnConfig c k).policies.sliceOffsets = msbSliceOffset)
    (hwidth : (input n).bits < 2 ^ (c.inputFormat.width * (2 * c.nInputs)))
    (ho : (wirePort c initial.transport dv input j t).origin = some n) :
    inputPair (columnConfig c j) (columnSignals c initial dv input j t) false i =
      packedPairAt (columnConfig c j) (input n).bits i := by
  have hword := canonical_packed_public_word c initial.transport dv input j t n
    hbus hc hs hoff hwidth ho
  have hb : (columnConfig c j).busInput = true := hbus
  simp only [inputPair, hb, Bool.false_eq_true, ↓reduceIte,
    columnSignals, toColumnInput, hword, packedPairAt]

theorem canonical_packed_back_lane (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t n : Nat)
    (hbus : c.busInput = true) (hc : 0 < c.columnCount)
    (hs : ∀ k, k < c.columnCount → (columnConfig c k).size = c.nInputs)
    (hoff : ∀ k, k < c.columnCount → (columnConfig c k).policies.sliceOffsets = msbSliceOffset)
    (hwidth : (input n).bits < 2 ^ (c.inputFormat.width * (2 * c.nInputs)))
    (ho : (wirePort c initial.transport dv input (backwardStage c j) t).origin = some n) :
    inputPair (columnConfig c j) (columnSignals c initial dv input j t) true i =
      packedPairAt (columnConfig c j) (input n).bits i := by
  have hword := canonical_packed_public_word c initial.transport dv input
    (backwardStage c j) t n hbus hc hs hoff hwidth ho
  have hb : (columnConfig c j).busInput = true := hbus
  simp only [inputPair, hb, ↓reduceIte, columnSignals, toColumnInput, hword, packedPairAt]

/-- Productive packed event delivery for successfully resolved shapes.
All progress premises concern the public input and its service count. The
timestamp and unchanged canonical public word are conclusions, and the child
shape obligations are discharged from the resolved parameter adapter. -/
theorem resolved_canonical_packed_event_delivery (maskType : String) (params : Params)
    (resolution : Resolution) (columns : Nat → ColumnPolicies)
    (outer : TreeSite → SumPolicies) (c : Config)
    (hresolve : resolvePolicies maskType params resolution columns outer = .ok (.active c))
    (initial : FamilyInitial) (dv : Nat → Bool) (input : Nat → Input)
    (d n t : Nat) (hbus : c.busInput = true)
    (hoff : ∀ j, j < c.columnCount → (columnConfig c j).policies.sliceOffsets = msbSliceOffset)
    (hwidth : (input n).bits < 2 ^ (c.inputFormat.width * (2 * c.nInputs)))
    (ha : activeEnable c dv n = true) (ht : n < t)
    (hservice : serviceCount (activeEnable c dv) t =
      serviceCount (activeEnable c dv) n + (d + 1)) :
    (wirePort c initial.transport dv input (d + 1) t).origin = some n ∧
    (wirePort c initial.transport dv input (d + 1) t).bits = (input n).bits := by
  rcases independently_resolved_policy_shape maskType params resolution columns outer c hresolve
    with ⟨_, hc, hs⟩
  have ho := wire_input_service_progress c initial.transport dv input d n t ha ht hservice
  exact ⟨ho, canonical_packed_public_word c initial.transport dv input (d + 1) t n
    hbus hc hs hoff hwidth ho⟩

/-- Arbitrary resolved bus policies have the same input-side progress result,
with their exact accumulated word transformation in place of a false blanket
lane-preservation claim. No canonical vendor layout is assumed here. -/
theorem resolved_policy_packed_event_delivery (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (d n t : Nat)
    (hbus : c.busInput = true)
    (ha : activeEnable c dv n = true) (ht : n < t)
    (hservice : serviceCount (activeEnable c dv) t =
      serviceCount (activeEnable c dv) n + (d + 1)) :
    (wirePort c initial.transport dv input (d + 1) t).origin = some n ∧
    (wirePort c initial.transport dv input (d + 1) t).bits =
      packedTransportWord c (d + 1) (input n).bits := by
  have ho := wire_input_service_progress c initial.transport dv input d n t ha ht hservice
  exact ⟨ho, packed_public_bits_of_origin c initial.transport dv input (d + 1) t n hbus ho⟩

/-- End-to-end numerical provenance for a whole-parent packed contribution.
The independent parent expression reads the original timestamped public bit
words through their exact resolved transformations and arithmetic policies.
Together with `whole_parent_source_identity` and the output identities, this
connects the public packed input to the actual parent arithmetic and outputs.
-/
theorem parent_packed_contribution_from_public_bits (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t front back : Nat)
    (hbus : c.busInput = true)
    (hf : (wirePort c initial.transport dv input j t).origin = some front)
    (hb : (wirePort c initial.transport dv input (backwardStage c j) t).origin = some back) :
    interpretParentTerm c initial dv input (.input ⟨j, i, t⟩) =
      let a := packedPairAt (columnConfig c j)
        (packedTransportWord c j (input front).bits) i
      let b := packedPairAt (columnConfig c j)
        (packedTransportWord c (backwardStage c j) (input back).bits)
        (reverseLane (columnConfig c j).size i)
      mulPair (columnTapConfig (columnConfig c j) i)
        (foldedInput (columnTapConfig (columnConfig c j) i)
          ⟨a.real, a.imag, b.real, b.imag⟩) :=
  packed_product_from_public_bits c initial dv input j i t front back hbus hf hb

theorem parent_unfolded_packed_contribution_from_public_bits (c : Config)
    (initial : FamilyInitial) (dv : Nat → Bool) (input : Nat → Input)
    (j i t front : Nat) (hbus : c.busInput = true) (hunfold : c.folded = false)
    (hf : (wirePort c initial.transport dv input j t).origin = some front) :
    interpretParentTerm c initial dv input (.input ⟨j, i, t⟩) =
      mulPair (columnTapConfig (columnConfig c j) i)
        (packedPairAt (columnConfig c j) (packedTransportWord c j (input front).bits) i) :=
  unfolded_packed_product_from_public_bits c initial dv input j i t front hbus hunfold hf

theorem wire_public_value_continuous (c : Config) (initial : Nat → PipeState LaneFrame)
    (input : Nat → Input) (stage n : Nat) :
    wirePort c initial (fun _ => true) input stage (n + stage) =
      transportRecode c stage (inputPort input n) :=
  wire_value_of_origin c initial (fun _ => true) input stage (n + stage) n
    (wire_continuous_delivery c initial input stage n)

/-- The source column reads these two independently identified public input
values, including all intervening packed transformations. -/
theorem column_signals_of_public_origins (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t front back : Nat)
    (hf : (wirePort c initial.transport dv input j t).origin = some front)
    (hb : (wirePort c initial.transport dv input (backwardStage c j) t).origin = some back) :
    columnSignals c initial dv input j t =
      toColumnInput (transportRecode c j (inputPort input front))
        (transportRecode c (backwardStage c j) (inputPort input back)) := by
  simp only [columnSignals,
    wire_value_of_origin c initial.transport dv input j t front hf,
    wire_value_of_origin c initial.transport dv input (backwardStage c j) t back hb]

/-- A numerical arithmetic leaf is computed from the explicitly recoded
original public inputs. In packed mode these values depend on the original
public bit words, with the resolved per-column slices and backward reversal.
This is an identity for all policies, not an assumed lane-preserving decoder.
-/
theorem column_product_from_public_origins (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t front back : Nat)
    (hf : (wirePort c initial.transport dv input j t).origin = some front)
    (hb : (wirePort c initial.transport dv input (backwardStage c j) t).origin = some back) :
    columnEventProduct (columnConfig c j) (columnSignalSpec c initial dv input j t) i =
      mulPair (columnTapConfig (columnConfig c j) i)
        (foldedInput (columnTapConfig (columnConfig c j) i)
          (tapInput (columnConfig c j)
            (toColumnInput (transportRecode c j (inputPort input front))
              (transportRecode c (backwardStage c j) (inputPort input back))) i)) := by
  rw [← column_signal_contract c initial dv input,
    column_signals_of_public_origins c initial dv input j t front back hf hb]
  rfl

/-- All actual child front and folded back outputs carry the transformed
public input at the event clock established by the register history. The
child-output/transport equalities are proved in Composition, not assumed. -/
theorem child_packed_output_from_public_origin (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t n : Nat)
    (hj : j < c.columnCount)
    (ho : (wirePort c initial.transport dv input (j + 1) t).origin = some n) :
    packedPairs (columnConfig c j).inputFormat
      (executeColumns c initial dv input j t).front =
        (transportRecode c (j + 1) (inputPort input n)).bits := by
  rw [column_forward_packed_wiring c initial dv input j t hj]
  exact packed_wire_word_of_origin c initial.transport dv input (j + 1) t n ho

theorem child_backward_output_from_public_origin (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t n : Nat)
    (hj : j < c.columnCount) (hfold : c.folded = true)
    (ho : (wirePort c initial.transport dv input (backwardStage c j + 1) t).origin = some n) :
    packedPairs (columnConfig c j).inputFormat
      (executeColumns c initial dv input j t).back =
        (transportRecode c (backwardStage c j + 1) (inputPort input n)).bits := by
  rw [column_backward_packed_wiring c initial dv input j t hj hfold]
  exact packed_wire_word_of_origin c initial.transport dv input
    (backwardStage c j + 1) t n ho

end CasperLean.DecFirAsync
