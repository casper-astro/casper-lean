import CasperLean.Blocks.FftUnscramblerConfig

/-!
# Literal map enumeration, disambiguated stream ports, and redraw structure of `fft_unscrambler`

The initializer concatenates rows `part_mat+n`; the specification below uses
quotient/remainder coordinates instead. Their equality is proved for every
positive geometry, together with the explicit inverse and the exact table
length.

At `xzackli/mlib_devel@6989d899`:
- `fft_stream_ports.m` disambiguates colliding decimal stream/lane names with `_`
  (`CASPER-352`), making every public port name and generated top-level block name
  pairwise distinct for all `(streams, lanes)`.
- Resealed `square_transposer` / `barrel_switcher` uses `Mux%d_%d` (`CASPER-335`),
  eliminating the inherited stage-11 mux collision.
- Resealed `bus_expand` accumulates offsets in `uint64` / `-int64` (`CASPER-340`),
  eliminating binary64 rounding loss on wide FFT buses.
- `delete_lines` invokes `invalidate_state` before child `reuse_block` traversal,
  and any child error short-circuits redraw while leaving the saved hash cleared
  (and preserving `snapshot` and `parameters`).
-/

namespace Casper.FftUnscrambler

/-- Nested source loop with the first coordinate outermost. -/
def sourceGrid (rows columns : Nat) (f : Nat → Nat → α) : List α :=
  (List.range rows).flatMap fun row => (List.range columns).map (f row)

theorem sourceGrid_succ (rows columns : Nat) (f : Nat → Nat → α) :
    sourceGrid (rows + 1) columns f =
      sourceGrid rows columns f ++ (List.range columns).map (f rows) := by
  simp [sourceGrid, List.range_succ, List.flatMap_append]

theorem sourceGrid_length (rows columns : Nat) (f : Nat → Nat → α) :
    (sourceGrid rows columns f).length = rows * columns := by
  induction rows with
  | zero => simp [sourceGrid]
  | succ rows ih =>
      rw [sourceGrid_succ, List.length_append, ih, List.length_map,
        List.length_range, Nat.succ_mul]

theorem grid_offset_lt (rows columns row column : Nat)
    (hr : row < rows) (hc : column < columns) :
    row * columns + column < rows * columns := by
  calc
    row * columns + column < row * columns + columns := Nat.add_lt_add_left hc _
    _ = (row + 1) * columns := (Nat.succ_mul row columns).symm
    _ ≤ rows * columns := Nat.mul_le_mul_right columns (by omega)

/-- The ordinal of each source row/column is exact, not just a membership fact. -/
theorem sourceGrid_get (rows columns : Nat) (f : Nat → Nat → α)
    (row column : Nat) (hr : row < rows) (hc : column < columns) :
    (sourceGrid rows columns f)[row * columns + column]? = some (f row column) := by
  revert hr
  induction rows with
  | zero => intro hr; omega
  | succ rows ih =>
      intro hr
      rw [sourceGrid_succ]
      by_cases before : row < rows
      · have bound : row * columns + column < (sourceGrid rows columns f).length := by
          rw [sourceGrid_length]
          exact grid_offset_lt rows columns row column before hc
        rw [List.getElem?_append_left bound]
        exact ih before
      · have last : row = rows := by omega
        subst row
        rw [List.getElem?_append_right (by rw [sourceGrid_length]; omega)]
        simp [sourceGrid_length, List.getElem?_range hc]

theorem mem_sourceGrid_iff {α : Type} (rows columns : Nat) (f : Nat → Nat → α) (x : α) :
    x ∈ sourceGrid rows columns f ↔ ∃ r < rows, ∃ c < columns, f r c = x := by
  simp [sourceGrid, List.mem_flatMap, List.mem_range, List.mem_map]

/-- Independent rectangular transpose of the flattened source map. -/
def transposeIndex (lanes depth index : Nat) : Nat :=
  (index % depth) * lanes + index / depth

def inverseTransposeIndex (lanes depth index : Nat) : Nat :=
  (index % lanes) * depth + index / lanes

theorem mapRows_length (lanes depth : Nat) :
    (mapRows lanes depth).length = lanes * depth := by
  exact sourceGrid_length lanes depth (fun row column => column * lanes + row)

theorem mapRows_getElem? (lanes depth index : Nat) (hd : 0 < depth)
    (hi : index < lanes * depth) :
    (mapRows lanes depth)[index]? = some (transposeIndex lanes depth index) := by
  have rowBound : index / depth < lanes := (Nat.div_lt_iff_lt_mul hd).mpr hi
  have colBound : index % depth < depth := Nat.mod_lt _ hd
  have splitIndex : index / depth * depth + index % depth = index := by
    simpa [Nat.mul_comm] using Nat.div_add_mod index depth
  simpa only [sourceGrid, mapRows, splitIndex, transposeIndex] using
    sourceGrid_get lanes depth (fun row column => column * lanes + row)
      (index / depth) (index % depth) rowBound colBound

theorem mapRows_getElem (lanes depth index : Nat) (hd : 0 < depth)
    (hi : index < (mapRows lanes depth).length) :
    (mapRows lanes depth)[index] = transposeIndex lanes depth index := by
  have result := mapRows_getElem? lanes depth index hd
    (by simpa only [mapRows_length] using hi)
  rw [List.getElem?_eq_getElem hi] at result
  exact Option.some.inj result

/-- The source's nested list agrees with the independently indexed formula. -/
theorem mapRows_eq_indexed (lanes depth : Nat) (hd : 0 < depth) :
    mapRows lanes depth =
      (List.range (lanes * depth)).map (transposeIndex lanes depth) := by
  apply List.ext_getElem
  · simp [mapRows_length]
  · intro index hi hj
    rw [mapRows_getElem lanes depth index hd hi]
    simp

theorem transposeIndex_range (lanes depth index : Nat) (hd : 0 < depth)
    (hi : index < lanes * depth) :
    transposeIndex lanes depth index < lanes * depth := by
  have rowBound : index / depth < lanes := (Nat.div_lt_iff_lt_mul hd).mpr hi
  have colBound : index % depth < depth := Nat.mod_lt _ hd
  have bound := grid_offset_lt depth lanes (index % depth) (index / depth)
    colBound rowBound
  simpa only [transposeIndex, Nat.mul_comm depth lanes] using bound

theorem radix_pair_mod (base high low : Nat) (h : low < base) :
    (high * base + low) % base = low := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]

theorem radix_pair_div (base high low : Nat) (hb : 0 < base) (h : low < base) :
    (high * base + low) / base = high := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt h]
  simp

/-- Exact left inverse for all represented addresses. -/
theorem inverse_transpose (lanes depth index : Nat) (hl : 0 < lanes) (hd : 0 < depth)
    (hi : index < lanes * depth) :
    inverseTransposeIndex lanes depth (transposeIndex lanes depth index) = index := by
  have rowBound : index / depth < lanes := (Nat.div_lt_iff_lt_mul hd).mpr hi
  simp only [inverseTransposeIndex, transposeIndex]
  rw [radix_pair_mod lanes (index % depth) (index / depth) rowBound,
    radix_pair_div lanes (index % depth) (index / depth) hl rowBound]
  simpa [Nat.mul_comm] using Nat.div_add_mod index depth

/-- Exact right inverse; no row or column is absent from the table. -/
theorem transpose_inverse (lanes depth index : Nat) (hl : 0 < lanes) (hd : 0 < depth)
    (hi : index < lanes * depth) :
    transposeIndex lanes depth (inverseTransposeIndex lanes depth index) = index := by
  have swapped : index < depth * lanes := by simpa [Nat.mul_comm] using hi
  exact inverse_transpose depth lanes index hd hl swapped

theorem inverseTransposeIndex_range (lanes depth index : Nat) (hl : 0 < lanes)
    (hi : index < lanes * depth) :
    inverseTransposeIndex lanes depth index < lanes * depth := by
  have bound := transposeIndex_range depth lanes index hl
    (by simpa [Nat.mul_comm] using hi)
  simpa only [inverseTransposeIndex, transposeIndex, Nat.mul_comm depth lanes] using bound

theorem transposeIndex_injective (lanes depth left right : Nat)
    (hl : 0 < lanes) (hd : 0 < depth)
    (hleft : left < lanes * depth) (hright : right < lanes * depth)
    (same : transposeIndex lanes depth left = transposeIndex lanes depth right) :
    left = right := by
  have decoded := congrArg (inverseTransposeIndex lanes depth) same
  simpa only [inverse_transpose lanes depth left hl hd hleft,
    inverse_transpose lanes depth right hl hd hright] using decoded

/-- Every in-range output address has exactly one in-range source table index. -/
theorem address_permutation (lanes depth : Nat) (hl : 0 < lanes) (hd : 0 < depth)
    (address : Nat) (ha : address < lanes * depth) :
    ∃ index, index < lanes * depth ∧ transposeIndex lanes depth index = address ∧
      ∀ other, other < lanes * depth → transposeIndex lanes depth other = address → other = index := by
  refine ⟨inverseTransposeIndex lanes depth address,
    inverseTransposeIndex_range lanes depth address hl ha,
    transpose_inverse lanes depth address hl hd ha, ?_⟩
  intro other ho same
  apply transposeIndex_injective lanes depth other
    (inverseTransposeIndex lanes depth address) hl hd ho
    (inverseTransposeIndex_range lanes depth address hl ha)
  rw [same, transpose_inverse lanes depth address hl hd ha]

theorem mapRows_no_duplicate_indices (lanes depth left right : Nat)
    (hl : 0 < lanes) (hd : 0 < depth)
    (hleft : left < (mapRows lanes depth).length)
    (hright : right < (mapRows lanes depth).length)
    (same : (mapRows lanes depth)[left] = (mapRows lanes depth)[right]) : left = right := by
  rw [mapRows_getElem lanes depth left hd hleft,
    mapRows_getElem lanes depth right hd hright] at same
  exact transposeIndex_injective lanes depth left right hl hd
    (by simpa only [mapRows_length] using hleft)
    (by simpa only [mapRows_length] using hright) same

theorem mapRows_nodup (lanes depth : Nat) (hl : 0 < lanes) (hd : 0 < depth) :
    (mapRows lanes depth).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro left right hleft hright same
  exact mapRows_no_duplicate_indices lanes depth left right hl hd hleft hright same

theorem mapRows_mem_iff (lanes depth address : Nat) (hl : 0 < lanes) :
    address ∈ mapRows lanes depth ↔ address < lanes * depth := by
  simp only [mapRows, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨row, hr, column, hc, rfl⟩
    have bound := grid_offset_lt depth lanes column row hc hr
    simpa only [Nat.mul_comm depth lanes] using bound
  · intro bound
    refine ⟨address % lanes, Nat.mod_lt _ hl, address / lanes, ?_, ?_⟩
    · apply (Nat.div_lt_iff_lt_mul hl).mpr
      simpa only [Nat.mul_comm depth lanes] using bound
    · simpa [Nat.mul_comm] using Nat.div_add_mod address lanes

theorem mapRows_one (lanes : Nat) : mapRows lanes 1 = List.range lanes := by
  simp [mapRows]

theorem source_map_identity_geometry (p : Parameters)
    (geometry : p.fftSize = 2 * p.logLanes) :
    sourceMap p = (List.range (2 ^ p.logLanes.toNat)).map Int.ofNat := by
  simp [sourceMap, geometry, mapRows_one]

theorem source_map_square_geometry (p : Parameters)
    (geometry : p.fftSize = 3 * p.logLanes) (nonnegative : 0 ≤ p.logLanes) :
    sourceMap p = (mapRows (2 ^ p.logLanes.toNat)
      (2 ^ p.logLanes.toNat)).map Int.ofNat := by
  have noEmpty : ¬p.fftSize < 2 * p.logLanes := by omega
  have depth : p.fftSize - 2 * p.logLanes = p.logLanes := by omega
  simp [sourceMap, noEmpty, depth]

/-- F=3m gives the involution branch whenever the parent guard is satisfied. -/
theorem square_address_involution (m index : Nat)
    (hi : index < 2 ^ m * 2 ^ m) :
    transposeIndex (2 ^ m) (2 ^ m)
      (transposeIndex (2 ^ m) (2 ^ m) index) = index := by
  exact inverse_transpose (2 ^ m) (2 ^ m) index (Nat.two_pow_pos m) (Nat.two_pow_pos m) hi

theorem source_map_refines_transpose (p : Parameters)
    (geometry : 2 * p.logLanes ≤ p.fftSize) :
    sourceMap p =
      (List.range (2 ^ p.logLanes.toNat * 2 ^ (p.fftSize - 2 * p.logLanes).toNat)).map
        (fun index => Int.ofNat (transposeIndex (2 ^ p.logLanes.toNat)
          (2 ^ (p.fftSize - 2 * p.logLanes).toNat) index)) := by
  have noEmpty : ¬p.fftSize < 2 * p.logLanes := by omega
  simp only [sourceMap, noEmpty, ite_false]
  rw [mapRows_eq_indexed _ _ (Nat.two_pow_pos _), List.map_map]
  rfl

theorem identity_geometry_guard (p : Parameters)
    (geometry : p.fftSize = 2 * p.logLanes) (lanes : 3 ≤ p.logLanes)
    (streams : 0 < p.streams) (width : 0 < componentWidth p)
    (customFloat : p.floatingPoint = 1 → p.floatType = 2 → 0 < p.exponentWidth ∧ 0 < p.fractionWidth) :
    GuardPassed p ∧ PositiveGeometry p := by
  refine ⟨⟨by omega, by omega, streams, by omega, by omega, customFloat⟩,
    ⟨by omega, streams, width, by omega⟩⟩

theorem involution_geometry_guard (p : Parameters)
    (geometry : p.fftSize = 3 * p.logLanes) (lanes : 2 ≤ p.logLanes)
    (streams : 0 < p.streams) (width : 0 < componentWidth p)
    (customFloat : p.floatingPoint = 1 → p.floatType = 2 → 0 < p.exponentWidth ∧ 0 < p.fractionWidth) :
    GuardPassed p ∧ PositiveGeometry p := by
  refine ⟨⟨by omega, by omega, streams, by omega, by omega, customFloat⟩,
    ⟨by omega, streams, width, by omega⟩⟩

theorem identity_source_witness :
    sourceMap { fftSize := 6, logLanes := 3 } =
      ([0, 1, 2, 3, 4, 5, 6, 7] : List Int) := by decide

theorem involution_source_witness :
    sourceMap { fftSize := 6, logLanes := 2 } =
      ([0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15] : List Int) := by decide

theorem higher_order_source_witness :
    sourceMap { fftSize := 4, logLanes := 1 } =
      ([0, 2, 4, 6, 1, 3, 5, 7] : List Int) := by decide

/-! ## `fft_stream_ports.m` disambiguated stream/lane naming (`CASPER-352`) -/

inductive PortRole where
  | sync
  | payload (stream lane : Nat)
  | enable
  | valid
  deriving DecidableEq, Repr

structure PublicPort where
  name : String
  number : Nat
  role : PortRole
  deriving DecidableEq, Repr

/-- Legacy undelimited concatenation `sprintf('%s%d%d%s', prefix, stream, lane, '')`. -/
def legacyPayloadName (stem : String) (stream lane : Nat) : String :=
  stem ++ Nat.repr stream ++ Nat.repr lane

/-- Disambiguated underscore format `sprintf('%s%d_%d%s', prefix, stream, lane, '')`. -/
def delimitedPayloadName (stem : String) (stream lane : Nat) : String :=
  stem ++ Nat.repr stream ++ "_" ++ Nat.repr lane

def legacyPortNames (streams lanes : Nat) (stem : String) : List String :=
  sourceGrid streams lanes (legacyPayloadName stem)

/-- Exact `fft_stream_ports.m` `port_names` rule: use the legacy undelimited name when
unique in the `(streams, lanes)` grid, and switch colliding coordinates to `stem ++ s ++ "_" ++ l`. -/
def payloadName (streams lanes : Nat) (stem : String) (stream lane : Nat) : String :=
  if (legacyPortNames streams lanes stem).count (legacyPayloadName stem stream lane) > 1 then
    delimitedPayloadName stem stream lane
  else
    legacyPayloadName stem stream lane

def portNames (streams lanes : Nat) (stem : String) : List String :=
  sourceGrid streams lanes (payloadName streams lanes stem)

private theorem nat_repr_not_underscore (n : Nat) : '_' ∉ (Nat.repr n).toList :=
  Nat.toList_repr ▸ Nat.underscore_not_in_toDigits

private theorem list_count_ge_two_of_ne_idx {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length)
    (hne : i ≠ j) (heq : xs[i] = xs[j]) : 2 ≤ xs.count xs[i] := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
        rw [List.count_cons_self]
        have hmem : x ∈ xs := by
          rw [heq]
          exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
        have hpos : 0 < xs.count x := List.count_pos_iff.mpr hmem
        omega
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at heq ⊢
        rw [heq, List.count_cons_self]
        have hmem : x ∈ xs := by
          rw [← heq]
          exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
        have hpos : 0 < xs.count x := List.count_pos_iff.mpr hmem
        omega
      | succ j =>
        simp only [List.getElem_cons_succ] at heq ⊢
        have hrec := ih i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (by omega) heq
        rw [List.count_cons]
        split <;> omega

private theorem delimited_name_injective (stem : String) (s1 l1 s2 l2 : Nat)
    (heq : delimitedPayloadName stem s1 l1 = delimitedPayloadName stem s2 l2) :
    s1 = s2 ∧ l1 = l2 := by
  have h1 : Casper.Blocks.SquareTransposer.indexedName stem s1 l1 =
      Casper.Blocks.SquareTransposer.indexedName stem s2 l2 := by
    simpa [delimitedPayloadName, Casper.Blocks.SquareTransposer.indexedName,
      String.append_assoc] using heq
  exact Casper.Blocks.SquareTransposer.indexed_name_injective stem s1 l1 s2 l2 h1

/-- CASPER-352 positive contract: `fft_stream_ports.m` produces pairwise distinct
names for ALL `(streams, lanes)` whenever the stem contains no underscore. -/
theorem payloadName_injective (streams lanes : Nat) (stem : String)
    (hstem : '_' ∉ stem.toList)
    (s1 l1 s2 l2 : Nat) (hs1 : s1 < streams) (hl1 : l1 < lanes)
    (hs2 : s2 < streams) (hl2 : l2 < lanes)
    (heq : payloadName streams lanes stem s1 l1 = payloadName streams lanes stem s2 l2) :
    s1 = s2 ∧ l1 = l2 := by
  unfold payloadName at heq
  split at heq <;> split at heq
  · exact delimited_name_injective stem s1 l1 s2 l2 heq
  · rename_i h1 h2
    exfalso
    have hin : '_' ∈ (delimitedPayloadName stem s1 l1).toList := by
      simp [delimitedPayloadName, String.toList_append]
    rw [heq] at hin
    simp only [legacyPayloadName, String.toList_append, List.mem_append] at hin
    rcases hin with (h | h) | h
    · exact hstem h
    · exact nat_repr_not_underscore s2 h
    · exact nat_repr_not_underscore l2 h
  · rename_i h1 h2
    exfalso
    have hin : '_' ∈ (delimitedPayloadName stem s2 l2).toList := by
      simp [delimitedPayloadName, String.toList_append]
    rw [← heq] at hin
    simp only [legacyPayloadName, String.toList_append, List.mem_append] at hin
    rcases hin with (h | h) | h
    · exact hstem h
    · exact nat_repr_not_underscore s1 h
    · exact nat_repr_not_underscore l1 h
  · rename_i h1 h2
    exact Decidable.byContradiction fun hne => by
      have hidxNe : s1 * lanes + l1 ≠ s2 * lanes + l2 := by
        intro hidx
        have hpos : 0 < lanes := by omega
        have hdiv := congrArg (· / lanes) hidx
        have hmod := congrArg (· % lanes) hidx
        rw [radix_pair_div lanes s1 l1 hpos hl1, radix_pair_div lanes s2 l2 hpos hl2] at hdiv
        rw [radix_pair_mod lanes s1 l1 hl1, radix_pair_mod lanes s2 l2 hl2] at hmod
        exact hne ⟨hdiv, hmod⟩
      have hlen : (legacyPortNames streams lanes stem).length = streams * lanes :=
        sourceGrid_length streams lanes (legacyPayloadName stem)
      have hi : s1 * lanes + l1 < (legacyPortNames streams lanes stem).length := by
        rw [hlen]; exact grid_offset_lt streams lanes s1 l1 hs1 hl1
      have hj : s2 * lanes + l2 < (legacyPortNames streams lanes stem).length := by
        rw [hlen]; exact grid_offset_lt streams lanes s2 l2 hs2 hl2
      have hgi : (legacyPortNames streams lanes stem)[s1 * lanes + l1] = legacyPayloadName stem s1 l1 := by
        have g : (legacyPortNames streams lanes stem)[s1 * lanes + l1]? = some (legacyPayloadName stem s1 l1) :=
          sourceGrid_get streams lanes (legacyPayloadName stem) s1 l1 hs1 hl1
        rw [List.getElem?_eq_getElem hi] at g
        exact Option.some.inj g
      have hgj : (legacyPortNames streams lanes stem)[s2 * lanes + l2] = legacyPayloadName stem s2 l2 := by
        have g : (legacyPortNames streams lanes stem)[s2 * lanes + l2]? = some (legacyPayloadName stem s2 l2) :=
          sourceGrid_get streams lanes (legacyPayloadName stem) s2 l2 hs2 hl2
        rw [List.getElem?_eq_getElem hj] at g
        exact Option.some.inj g
      have hge := list_count_ge_two_of_ne_idx (legacyPortNames streams lanes stem)
        (s1 * lanes + l1) (s2 * lanes + l2) hi hj hidxNe (by rw [hgi, hgj]; exact heq)
      rw [hgi] at hge
      omega

/-- CASPER-352 positive contract: `portNames` is collision-free (`Nodup`) for every geometry. -/
theorem portNames_nodup (streams lanes : Nat) (stem : String)
    (hstem : '_' ∉ stem.toList) :
    (portNames streams lanes stem).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj heq
  have hlen : (portNames streams lanes stem).length = streams * lanes :=
    sourceGrid_length streams lanes (payloadName streams lanes stem)
  have hi' : i < streams * lanes := by simpa only [hlen] using hi
  have hj' : j < streams * lanes := by simpa only [hlen] using hj
  have hpos : 0 < lanes := by
    cases lanes with
    | zero => simp at hi'
    | succ _ => exact Nat.succ_pos _
  have hs1 : i / lanes < streams := (Nat.div_lt_iff_lt_mul hpos).mpr hi'
  have hl1 : i % lanes < lanes := Nat.mod_lt _ hpos
  have hs2 : j / lanes < streams := (Nat.div_lt_iff_lt_mul hpos).mpr hj'
  have hl2 : j % lanes < lanes := Nat.mod_lt _ hpos
  have hsplit1 : i / lanes * lanes + i % lanes = i := by
    simpa [Nat.mul_comm] using Nat.div_add_mod i lanes
  have hsplit2 : j / lanes * lanes + j % lanes = j := by
    simpa [Nat.mul_comm] using Nat.div_add_mod j lanes
  have hgi : (portNames streams lanes stem)[i] = payloadName streams lanes stem (i / lanes) (i % lanes) := by
    have g : (portNames streams lanes stem)[i / lanes * lanes + i % lanes]? =
        some (payloadName streams lanes stem (i / lanes) (i % lanes)) :=
      sourceGrid_get streams lanes (payloadName streams lanes stem) (i / lanes) (i % lanes) hs1 hl1
    rw [hsplit1, List.getElem?_eq_getElem hi] at g
    exact Option.some.inj g
  have hgj : (portNames streams lanes stem)[j] = payloadName streams lanes stem (j / lanes) (j % lanes) := by
    have g : (portNames streams lanes stem)[j / lanes * lanes + j % lanes]? =
        some (payloadName streams lanes stem (j / lanes) (j % lanes)) :=
      sourceGrid_get streams lanes (payloadName streams lanes stem) (j / lanes) (j % lanes) hs2 hl2
    rw [hsplit2, List.getElem?_eq_getElem hj] at g
    exact Option.some.inj g
  rw [hgi, hgj] at heq
  have ⟨hs, hl⟩ := payloadName_injective streams lanes stem hstem
    (i / lanes) (i % lanes) (j / lanes) (j % lanes) hs1 hl1 hs2 hl2 heq
  rw [← hsplit1, ← hsplit2, hs, hl]

/-- CASPER-352 positive witness: at `S >= 12` and `m >= 4` (`2^m >= 16`), coordinates
`(1, 10)` and `(11, 0)` are disambiguated to `in1_10` / `in11_0` and `out1_10` / `out11_0`. -/
theorem disambiguated_stream_one_lane_ten_distinct (streams lanes : Nat)
    (hs : 12 ≤ streams) (hl : 11 ≤ lanes) :
    payloadName streams lanes "in" 1 10 = "in1_10" ∧
    payloadName streams lanes "in" 11 0 = "in11_0" ∧
    payloadName streams lanes "in" 1 10 ≠ payloadName streams lanes "in" 11 0 ∧
    payloadName streams lanes "out" 1 10 = "out1_10" ∧
    payloadName streams lanes "out" 11 0 = "out11_0" ∧
    payloadName streams lanes "out" 1 10 ≠ payloadName streams lanes "out" 11 0 := by
  have helper : ∀ stem : String,
      payloadName streams lanes stem 1 10 = stem ++ "1_10" ∧
      payloadName streams lanes stem 11 0 = stem ++ "11_0" := by
    intro stem
    have hlen : (legacyPortNames streams lanes stem).length = streams * lanes :=
      sourceGrid_length streams lanes (legacyPayloadName stem)
    have h1 : 1 * lanes + 10 < (legacyPortNames streams lanes stem).length := by
      rw [hlen]; exact grid_offset_lt streams lanes 1 10 (by omega) (by omega)
    have h2 : 11 * lanes + 0 < (legacyPortNames streams lanes stem).length := by
      rw [hlen]; exact grid_offset_lt streams lanes 11 0 (by omega) (by omega)
    have hne : 1 * lanes + 10 ≠ 11 * lanes + 0 := by omega
    have hg1 : (legacyPortNames streams lanes stem)[1 * lanes + 10] = legacyPayloadName stem 1 10 := by
      have g : (legacyPortNames streams lanes stem)[1 * lanes + 10]? = some (legacyPayloadName stem 1 10) :=
        sourceGrid_get streams lanes (legacyPayloadName stem) 1 10 (by omega) (by omega)
      rw [List.getElem?_eq_getElem h1] at g; exact Option.some.inj g
    have hg2 : (legacyPortNames streams lanes stem)[11 * lanes + 0] = legacyPayloadName stem 11 0 := by
      have g : (legacyPortNames streams lanes stem)[11 * lanes + 0]? = some (legacyPayloadName stem 11 0) :=
        sourceGrid_get streams lanes (legacyPayloadName stem) 11 0 (by omega) (by omega)
      rw [List.getElem?_eq_getElem h2] at g; exact Option.some.inj g
    have hsame : legacyPayloadName stem 1 10 = legacyPayloadName stem 11 0 := by
      simp only [legacyPayloadName, String.append_assoc]
      congr 1
    have hcnt := list_count_ge_two_of_ne_idx (legacyPortNames streams lanes stem)
      (1 * lanes + 10) (11 * lanes + 0) h1 h2 hne (by rw [hg1, hg2]; exact hsame)
    rw [hg1] at hcnt
    have hgt1 : (legacyPortNames streams lanes stem).count (legacyPayloadName stem 1 10) > 1 := by omega
    have hgt2 : (legacyPortNames streams lanes stem).count (legacyPayloadName stem 11 0) > 1 := by
      rw [← hsame]; exact hgt1
    constructor
    · simp only [payloadName, hgt1, ite_true, delimitedPayloadName, String.append_assoc]
      congr 1
    · simp only [payloadName, hgt2, ite_true, delimitedPayloadName, String.append_assoc]
      congr 1
  have ⟨hi1, hi2⟩ := helper "in"
  have ⟨ho1, ho2⟩ := helper "out"
  refine ⟨hi1, hi2, ?_, ho1, ho2, ?_⟩
  · rw [hi1, hi2]; decide
  · rw [ho1, ho2]; decide

theorem noncolliding_ports_keep_legacy_names :
    portNames 2 4 "in" = ["in00", "in01", "in02", "in03", "in10", "in11", "in12", "in13"] ∧
    portNames 2 4 "out" = ["out00", "out01", "out02", "out03", "out10", "out11", "out12", "out13"] := by
  decide

/-- Two-phase temporary vacation naming from `fft_stream_ports.m` lines 50–56. -/
def vacateNameFuel : Nat → List String → String → String
  | 0, _, candidate => candidate
  | fuel + 1, existing, candidate =>
      if candidate ∈ existing then vacateNameFuel fuel existing ("old_" ++ candidate)
      else candidate

def vacateName (existing : List String) (oldName : String) : String :=
  vacateNameFuel (existing.length + 1) existing ("old_" ++ oldName)

theorem vacate_name_fresh_witness :
    vacateName ["in10", "old_in10", "in11"] "in10" = "old_old_in10" ∧
    vacateName ["in10", "old_in10", "in11"] "in10" ∉ ["in10", "old_in10", "in11"] := by
  decide

/-! ## Public ports, wires, slices, and wide-bus `uint64` offsets (`CASPER-340`) -/

def dataPortNumber (lanes stream lane : Nat) : Nat := 2 + stream * lanes + lane

def payloadPort (streams lanes : Nat) (stem : String) (stream lane : Nat) : PublicPort :=
  ⟨payloadName streams lanes stem stream lane, dataPortNumber lanes stream lane, .payload stream lane⟩

def dataPorts (stem : String) (lanes streams : Nat) : List PublicPort :=
  sourceGrid streams lanes (payloadPort streams lanes stem)

def inputPorts (lanes streams : Nat) (async : Bool) : List PublicPort :=
  [⟨"sync", 1, .sync⟩] ++ dataPorts "in" lanes streams ++
    if async then [⟨"en", lanes * streams + 2, .enable⟩] else []

def outputPorts (lanes streams : Nat) (async : Bool) : List PublicPort :=
  [⟨"sync_out", 1, .sync⟩] ++ dataPorts "out" lanes streams ++
    if async then [⟨"dvalid", lanes * streams + 2, .valid⟩] else []

def publicPortCount (lanes streams : Nat) (async : Bool) : Nat :=
  1 + streams * lanes + if async then 1 else 0

theorem public_input_count (lanes streams : Nat) (async : Bool) :
    (inputPorts lanes streams async).length = publicPortCount lanes streams async := by
  cases async <;> simp [inputPorts, dataPorts, sourceGrid_length, publicPortCount, Nat.add_comm]

theorem public_output_count (lanes streams : Nat) (async : Bool) :
    (outputPorts lanes streams async).length = publicPortCount lanes streams async := by
  cases async <;> simp [outputPorts, dataPorts, sourceGrid_length, publicPortCount, Nat.add_comm]

theorem payload_after_sync (head : α) (payload extra : List α) (index : Nat)
    (hi : index < payload.length) :
    ([head] ++ payload ++ extra)[index + 1]? = payload[index]? := by
  change (payload ++ extra)[index]? = payload[index]?
  exact List.getElem?_append_left hi

theorem input_port_stream_major (lanes streams stream lane : Nat) (async : Bool)
    (hs : stream < streams) (hl : lane < lanes) :
    (inputPorts lanes streams async)[stream * lanes + lane + 1]? =
      some (payloadPort streams lanes "in" stream lane) := by
  have bound : stream * lanes + lane < (dataPorts "in" lanes streams).length := by
    rw [dataPorts, sourceGrid_length]
    exact grid_offset_lt streams lanes stream lane hs hl
  rw [inputPorts, payload_after_sync _ _ _ _ bound]
  exact sourceGrid_get streams lanes (payloadPort streams lanes "in") stream lane hs hl

theorem output_port_stream_major (lanes streams stream lane : Nat) (async : Bool)
    (hs : stream < streams) (hl : lane < lanes) :
    (outputPorts lanes streams async)[stream * lanes + lane + 1]? =
      some (payloadPort streams lanes "out" stream lane) := by
  have bound : stream * lanes + lane < (dataPorts "out" lanes streams).length := by
    rw [dataPorts, sourceGrid_length]
    exact grid_offset_lt streams lanes stream lane hs hl
  rw [outputPorts, payload_after_sync _ _ _ _ bound]
  exact sourceGrid_get streams lanes (payloadPort streams lanes "out") stream lane hs hl

theorem data_port_numbers_injective (lanes stream lane otherStream otherLane : Nat)
    (hl : lane < lanes) (ho : otherLane < lanes)
    (same : dataPortNumber lanes stream lane = dataPortNumber lanes otherStream otherLane) :
    stream = otherStream ∧ lane = otherLane := by
  have positive : 0 < lanes := by omega
  have offsets : stream * lanes + lane = otherStream * lanes + otherLane := by
    unfold dataPortNumber at same
    omega
  have quotient := congrArg (fun value => value / lanes) offsets
  have remainder := congrArg (fun value => value % lanes) offsets
  rw [radix_pair_div lanes stream lane positive hl,
    radix_pair_div lanes otherStream otherLane positive ho] at quotient
  rw [radix_pair_mod lanes stream lane hl,
    radix_pair_mod lanes otherStream otherLane ho] at remainder
  exact ⟨quotient, remainder⟩

structure Wire where
  sourceBlock : String
  sourcePort : Nat
  targetBlock : String
  targetPort : Nat
  deriving DecidableEq, Repr

/-- Literal lines 255–261: one lane passes through all three child stages. -/
def laneWires (lane : Nat) : List Wire :=
  [⟨"bus" ++ Nat.repr lane, 1, "square_transposer", lane + 2⟩,
   ⟨"square_transposer", lane + 2, "reorder", lane + 3⟩,
   ⟨"reorder", lane + 3, "debus" ++ Nat.repr lane, 1⟩]

def streamWires (streams lanes stream lane : Nat) : List Wire :=
  [⟨payloadName streams lanes "in" stream lane, 1, "bus" ++ Nat.repr lane, stream + 1⟩,
   ⟨"debus" ++ Nat.repr lane, stream + 1, payloadName streams lanes "out" stream lane, 1⟩]

def controlWires (lanes : Nat) (async : Bool) : List Wire :=
  [⟨"sync", 1, "square_transposer", 1⟩,
   ⟨"square_transposer", 1, "reorder", 1⟩] ++
    if async then
      [⟨"en", 1, "square_transposer", lanes + 2⟩,
       ⟨"square_transposer", lanes + 2, "reorder", 2⟩,
       ⟨"reorder", 1, "logical", 1⟩,
       ⟨"reorder", 2, "logical", 2⟩,
       ⟨"logical", 1, "sync_out", 1⟩,
       ⟨"reorder", 2, "dvalid", 1⟩]
    else
      [⟨"en", 1, "reorder", 2⟩,
       ⟨"reorder", 1, "sync_out", 1⟩,
       ⟨"reorder", 2, "ten", 1⟩]

theorem payload_wire_counts (streams lanes stream lane : Nat) :
    (laneWires lane).length = 3 ∧ (streamWires streams lanes stream lane).length = 2 := by
  exact ⟨rfl, rfl⟩

theorem async_control_connections (lanes : Nat) :
    Wire.mk "reorder" 2 "dvalid" 1 ∈ controlWires lanes true ∧
    Wire.mk "reorder" 1 "logical" 1 ∈ controlWires lanes true ∧
    Wire.mk "reorder" 2 "logical" 2 ∈ controlWires lanes true ∧
    Wire.mk "logical" 1 "sync_out" 1 ∈ controlWires lanes true := by
  simp [controlWires]

theorem synchronous_control_connections (lanes : Nat) :
    Wire.mk "en" 1 "reorder" 2 ∈ controlWires lanes false ∧
    Wire.mk "reorder" 1 "sync_out" 1 ∈ controlWires lanes false ∧
    Wire.mk "reorder" 2 "ten" 1 ∈ controlWires lanes false := by
  simp [controlWires]

/-- Full generated top-level block list in `fft_unscrambler_init.m` creation order. -/
def generatedBlocks (streams lanes : Nat) (async : Bool) : List String :=
  ["sync"] ++
  (if async then ["en", "sync_out", "dvalid"] else ["sync_out"]) ++
  ((List.range lanes).flatMap fun n => ["bus" ++ Nat.repr n, "debus" ++ Nat.repr n]) ++
  portNames streams lanes "in" ++
  portNames streams lanes "out" ++
  ["square_transposer", "reorder"] ++
  (if async then ["logical"] else ["en", "ten"])

/-- Full generated top-level wire list in `fft_unscrambler_init.m`. -/
def generatedWires (streams lanes : Nat) (async : Bool) : List Wire :=
  (sourceGrid streams lanes (streamWires streams lanes)).flatten ++
  controlWires lanes async ++
  (List.range lanes).flatMap laneWires

/-- Every wire endpoint in the generated netlist references a generated top-level block. -/
theorem generated_wires_endpoints_in_blocks (streams lanes : Nat) (async : Bool)
    (w : Wire) (hw : w ∈ generatedWires streams lanes async) :
    w.sourceBlock ∈ generatedBlocks streams lanes async ∧
    w.targetBlock ∈ generatedBlocks streams lanes async := by
  have hbus : ∀ l < lanes, "bus" ++ Nat.repr l ∈ generatedBlocks streams lanes async := by
    intro l hl
    simp only [generatedBlocks, List.mem_append, List.mem_flatMap, List.mem_range]
    left; left; left; left; right
    exact ⟨l, hl, by simp⟩
  have hdebus : ∀ l < lanes, "debus" ++ Nat.repr l ∈ generatedBlocks streams lanes async := by
    intro l hl
    simp only [generatedBlocks, List.mem_append, List.mem_flatMap, List.mem_range]
    left; left; left; left; right
    exact ⟨l, hl, by simp⟩
  have hin : ∀ s < streams, ∀ l < lanes,
      payloadName streams lanes "in" s l ∈ generatedBlocks streams lanes async := by
    intro s hs l hl
    simp only [generatedBlocks, List.mem_append, portNames, mem_sourceGrid_iff]
    left; left; left; right
    exact ⟨s, hs, l, hl, rfl⟩
  have hout : ∀ s < streams, ∀ l < lanes,
      payloadName streams lanes "out" s l ∈ generatedBlocks streams lanes async := by
    intro s hs l hl
    simp only [generatedBlocks, List.mem_append, portNames, mem_sourceGrid_iff]
    left; left; right
    exact ⟨s, hs, l, hl, rfl⟩
  simp only [generatedWires, List.mem_append, List.mem_flatten, mem_sourceGrid_iff,
    List.mem_flatMap, List.mem_range] at hw
  rcases hw with (⟨ws, ⟨s, hs, l, hl, rfl⟩, hws⟩ | hctrl) | ⟨l, hl, hlw⟩
  · simp only [streamWires, List.mem_cons, List.not_mem_nil, or_false] at hws
    rcases hws with rfl | rfl
    · exact ⟨hin s hs l hl, hbus l hl⟩
    · exact ⟨hdebus l hl, hout s hs l hl⟩
  · cases async with
    | false =>
      simp only [controlWires, Bool.false_eq_true, ite_false, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hctrl
      rcases hctrl with (rfl | rfl) | (rfl | rfl | rfl) <;> simp [generatedBlocks]
    | true =>
      simp only [controlWires, ite_true, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hctrl
      rcases hctrl with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [generatedBlocks]
  · simp only [laneWires, List.mem_cons, List.not_mem_nil, or_false] at hlw
    rcases hlw with rfl | rfl | rfl
    · exact ⟨hbus l hl, by simp [generatedBlocks]⟩
    · simp [generatedBlocks]
    · exact ⟨by simp [generatedBlocks], hdebus l hl⟩

/-- Independent top-level block specification for `fft_unscrambler_init.m` across all
`(streams, lanes, async)` configurations. -/
def ExpectedBlock (streams lanes : Nat) (async : Bool) (b : String) : Prop :=
  b = "sync" ∨ b = "sync_out" ∨ b = "en" ∨ b = "square_transposer" ∨ b = "reorder" ∨
  (async = true ∧ (b = "dvalid" ∨ b = "logical")) ∨
  (async = false ∧ b = "ten") ∨
  (∃ l < lanes, b = "bus" ++ Nat.repr l ∨ b = "debus" ++ Nat.repr l) ∨
  (∃ s < streams, ∃ l < lanes,
    b = payloadName streams lanes "in" s l ∨ b = payloadName streams lanes "out" s l)

/-- Independent top-level wire specification covering every payload, lane, and control
edge emitted by `fft_unscrambler_init.m`. -/
def ExpectedWire (streams lanes : Nat) (async : Bool) (w : Wire) : Prop :=
  (∃ s < streams, ∃ l < lanes,
    w = ⟨payloadName streams lanes "in" s l, 1, "bus" ++ Nat.repr l, s + 1⟩ ∨
    w = ⟨"debus" ++ Nat.repr l, s + 1, payloadName streams lanes "out" s l, 1⟩) ∨
  (∃ l < lanes,
    w = ⟨"bus" ++ Nat.repr l, 1, "square_transposer", l + 2⟩ ∨
    w = ⟨"square_transposer", l + 2, "reorder", l + 3⟩ ∨
    w = ⟨"reorder", l + 3, "debus" ++ Nat.repr l, 1⟩) ∨
  w = ⟨"sync", 1, "square_transposer", 1⟩ ∨
  w = ⟨"square_transposer", 1, "reorder", 1⟩ ∨
  (async = true ∧
    (w = ⟨"en", 1, "square_transposer", lanes + 2⟩ ∨
     w = ⟨"square_transposer", lanes + 2, "reorder", 2⟩ ∨
     w = ⟨"reorder", 1, "logical", 1⟩ ∨
     w = ⟨"reorder", 2, "logical", 2⟩ ∨
     w = ⟨"logical", 1, "sync_out", 1⟩ ∨
     w = ⟨"reorder", 2, "dvalid", 1⟩)) ∨
  (async = false ∧
    (w = ⟨"en", 1, "reorder", 2⟩ ∨
     w = ⟨"reorder", 1, "sync_out", 1⟩ ∨
     w = ⟨"reorder", 2, "ten", 1⟩))

private theorem nat_repr_inj {a b : Nat} (h : Nat.repr a = Nat.repr b) : a = b := by
  have h' : Casper.Blocks.SquareTransposer.indexedName "" a 0 =
      Casper.Blocks.SquareTransposer.indexedName "" b 0 := by
    simp [Casper.Blocks.SquareTransposer.indexedName, h]
  exact (Casper.Blocks.SquareTransposer.indexed_name_injective "" a 0 b 0 h').1

private theorem append_left_cancel_str {p a b : String} (h : p ++ a = p ++ b) : a = b := by
  have hl : (p ++ a).toList = (p ++ b).toList := congrArg String.toList h
  simp only [String.toList_append] at hl
  exact String.ext (List.append_cancel_left hl)

private theorem payloadName_toList_head (streams lanes : Nat) (stem : String) (s l : Nat) :
    ∃ rest : List Char, (payloadName streams lanes stem s l).toList = stem.toList ++ rest := by
  unfold payloadName
  split
  · refine ⟨(Nat.repr s).toList ++ ('_' :: (Nat.repr l).toList), ?_⟩
    simp [delimitedPayloadName, String.toList_append, List.append_assoc]
  · refine ⟨(Nat.repr s).toList ++ (Nat.repr l).toList, ?_⟩
    simp [legacyPayloadName, String.toList_append, List.append_assoc]

private theorem string_head_ne {a b : String} {c1 c2 : Char} {r1 r2 : List Char}
    (ha : a.toList = c1 :: r1) (hb : b.toList = c2 :: r2) (hne : c1 ≠ c2) : a ≠ b := by
  intro h
  have hl : a.toList = b.toList := congrArg String.toList h
  rw [ha, hb] at hl
  exact hne (List.cons.inj hl).1

private theorem bus_toList (a : Nat) :
    ("bus" ++ Nat.repr a).toList = 'b' :: 'u' :: 's' :: (Nat.repr a).toList := by
  simp [String.toList_append]

private theorem debus_toList (a : Nat) :
    ("debus" ++ Nat.repr a).toList = 'd' :: 'e' :: 'b' :: 'u' :: 's' :: (Nat.repr a).toList := by
  simp [String.toList_append]

private theorem bus_ne_debus (a b : Nat) : "bus" ++ Nat.repr a ≠ "debus" ++ Nat.repr b :=
  string_head_ne (bus_toList a) (debus_toList b) (by decide)

private theorem debus_ne_dvalid (a : Nat) : "debus" ++ Nat.repr a ≠ "dvalid" := by
  intro h
  have hl : ("debus" ++ Nat.repr a).toList = "dvalid".toList := congrArg String.toList h
  simp [String.toList_append] at hl

private theorem bus_ne_payload (streams lanes : Nat) (stem : String)
    (c : Char) (cs : List Char) (hstem : stem.toList = c :: cs) (hc : 'b' ≠ c)
    (a s l : Nat) : "bus" ++ Nat.repr a ≠ payloadName streams lanes stem s l := by
  rcases payloadName_toList_head streams lanes stem s l with ⟨rest, hr⟩
  rw [hstem] at hr
  exact string_head_ne (bus_toList a) (by simpa using hr) hc

private theorem debus_ne_payload (streams lanes : Nat) (stem : String)
    (c : Char) (cs : List Char) (hstem : stem.toList = c :: cs) (hc : 'd' ≠ c)
    (a s l : Nat) : "debus" ++ Nat.repr a ≠ payloadName streams lanes stem s l := by
  rcases payloadName_toList_head streams lanes stem s l with ⟨rest, hr⟩
  rw [hstem] at hr
  exact string_head_ne (debus_toList a) (by simpa using hr) hc

private theorem payload_in_ne_out (streams lanes s1 l1 s2 l2 : Nat) :
    payloadName streams lanes "in" s1 l1 ≠ payloadName streams lanes "out" s2 l2 := by
  rcases payloadName_toList_head streams lanes "in" s1 l1 with ⟨r1, h1⟩
  rcases payloadName_toList_head streams lanes "out" s2 l2 with ⟨r2, h2⟩
  exact string_head_ne (by simpa using h1) (by simpa using h2) (by decide)

private theorem fixed_ne_payload (fixed : String) (streams lanes : Nat) (stem : String)
    (c1 c2 : Char) (r1 r2 : List Char) (hf : fixed.toList = c1 :: r1)
    (hs : stem.toList = c2 :: r2) (hne : c1 ≠ c2) (s l : Nat) :
    fixed ≠ payloadName streams lanes stem s l := by
  rcases payloadName_toList_head streams lanes stem s l with ⟨rest, hr⟩
  rw [hs] at hr
  exact string_head_ne hf (by simpa using hr) hne

private theorem bus_debus_list_nodup (lanes : Nat) :
    ((List.range lanes).flatMap fun n => ["bus" ++ Nat.repr n, "debus" ++ Nat.repr n]).Nodup := by
  induction lanes with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · simp [List.nodup_cons]
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with ⟨n, hn, rfl | rfl⟩
      · rcases hy with heq | heq
        · exact Nat.ne_of_lt hn (nat_repr_inj (append_left_cancel_str heq))
        · exact bus_ne_debus n k heq
      · rcases hy with heq | heq
        · exact bus_ne_debus k n heq.symm
        · exact Nat.ne_of_lt hn (nat_repr_inj (append_left_cancel_str heq))

/-- Exact membership characterization of `generatedBlocks` across all `(streams, lanes, async)`. -/
theorem generatedBlocks_complete (streams lanes : Nat) (async : Bool) (b : String) :
    b ∈ generatedBlocks streams lanes async ↔ ExpectedBlock streams lanes async b := by
  cases async with
  | false =>
    simp only [generatedBlocks, ExpectedBlock, portNames, mem_sourceGrid_iff,
      List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      Bool.false_eq_true, ite_false, false_and, true_and, or_false, false_or]
    constructor
    · intro h
      rcases h with (((((rfl | rfl) | ⟨l, hl, hbd⟩) | ⟨s, hs, l, hl, rfl⟩) | ⟨s, hs, l, hl, rfl⟩) | (rfl | rfl)) | (rfl | rfl)
      · simp
      · simp
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, hbd⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, l, hl, Or.inl rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, l, hl, Or.inr rfl⟩))))))
      · simp
      · simp
      · simp
      · simp
    · intro h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨l, hl, hbd⟩ | ⟨s, hs, l, hl, rfl | rfl⟩
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · left; left; left; left; right; exact ⟨l, hl, hbd⟩
      · left; left; left; right; exact ⟨s, hs, l, hl, rfl⟩
      · left; left; right; exact ⟨s, hs, l, hl, rfl⟩
  | true =>
    simp only [generatedBlocks, ExpectedBlock, portNames, mem_sourceGrid_iff,
      List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      Bool.true_eq_false, ite_true, false_and, true_and, or_false, false_or]
    constructor
    · intro h
      rcases h with (((((rfl | (rfl | rfl | rfl)) | ⟨l, hl, hbd⟩) | ⟨s, hs, l, hl, rfl⟩) | ⟨s, hs, l, hl, rfl⟩) | (rfl | rfl)) | rfl
      · simp
      · simp
      · simp
      · simp
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, hbd⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, l, hl, Or.inl rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, l, hl, Or.inr rfl⟩))))))
      · simp
      · simp
      · simp
    · intro h
      rcases h with rfl | rfl | rfl | rfl | rfl | (rfl | rfl) | ⟨l, hl, hbd⟩ | ⟨s, hs, l, hl, rfl | rfl⟩
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · left; left; left; left; right; exact ⟨l, hl, hbd⟩
      · left; left; left; right; exact ⟨s, hs, l, hl, rfl⟩
      · left; left; right; exact ⟨s, hs, l, hl, rfl⟩

/-- Every generated top-level block name is pairwise distinct (`Nodup`) across all
`(streams, lanes, async)` configurations. -/
theorem generatedBlocks_nodup (streams lanes : Nat) (async : Bool) :
    (generatedBlocks streams lanes async).Nodup := by
  have hbd := bus_debus_list_nodup lanes
  have hin := portNames_nodup streams lanes "in" (by decide)
  have hout := portNames_nodup streams lanes "out" (by decide)
  have hdisj_bd_in : ∀ x ∈ ((List.range lanes).flatMap fun n => ["bus" ++ Nat.repr n, "debus" ++ Nat.repr n]),
      x ∉ portNames streams lanes "in" := by
    intro x hx hxi
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [portNames, mem_sourceGrid_iff] at hxi
    rcases hx with ⟨n, _, rfl | rfl⟩ <;> rcases hxi with ⟨s, _, l, _, heq⟩
    · exact bus_ne_payload streams lanes "in" 'i' ['n'] rfl (by decide) n s l heq.symm
    · exact debus_ne_payload streams lanes "in" 'i' ['n'] rfl (by decide) n s l heq.symm
  have hdisj_bd_out : ∀ x ∈ ((List.range lanes).flatMap fun n => ["bus" ++ Nat.repr n, "debus" ++ Nat.repr n]),
      x ∉ portNames streams lanes "out" := by
    intro x hx hxo
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [portNames, mem_sourceGrid_iff] at hxo
    rcases hx with ⟨n, _, rfl | rfl⟩ <;> rcases hxo with ⟨s, _, l, _, heq⟩
    · exact bus_ne_payload streams lanes "out" 'o' ['u', 't'] rfl (by decide) n s l heq.symm
    · exact debus_ne_payload streams lanes "out" 'o' ['u', 't'] rfl (by decide) n s l heq.symm
  have hdisj_in_out : ∀ x ∈ portNames streams lanes "in", x ∉ portNames streams lanes "out" := by
    intro x hxi hxo
    simp only [portNames, mem_sourceGrid_iff] at hxi hxo
    rcases hxi with ⟨s1, _, l1, _, rfl⟩
    rcases hxo with ⟨s2, _, l2, _, heq⟩
    exact payload_in_ne_out streams lanes s1 l1 s2 l2 heq.symm
  have hfix_not_bd : ∀ f : String, ∀ c : Char, ∀ r : List Char,
      f.toList = c :: r → c ≠ 'b' → (c ≠ 'd' ∨ f = "dvalid") →
      f ∉ ((List.range lanes).flatMap fun n => ["bus" ++ Nat.repr n, "debus" ++ Nat.repr n]) := by
    intro f c r hf hcb hcd hmem
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨n, _, heq | heq⟩
    · have hbl : ("bus" ++ Nat.repr n).toList = 'b' :: 'u' :: 's' :: (Nat.repr n).toList := by
        simp [String.toList_append]
      exact string_head_ne hf hbl hcb heq
    · rcases hcd with hne | rfl
      · have hdl : ("debus" ++ Nat.repr n).toList = 'd' :: 'e' :: 'b' :: 'u' :: 's' :: (Nat.repr n).toList := by
          simp [String.toList_append]
        exact string_head_ne hf hdl hne heq
      · exact debus_ne_dvalid n heq.symm
  have hfix_not_in : ∀ f : String, ∀ c : Char, ∀ r : List Char,
      f.toList = c :: r → c ≠ 'i' → f ∉ portNames streams lanes "in" := by
    intro f c r hf hci hmem
    simp only [portNames, mem_sourceGrid_iff] at hmem
    rcases hmem with ⟨s, _, l, _, heq⟩
    exact fixed_ne_payload f streams lanes "in" c 'i' r ['n'] hf rfl hci s l heq.symm
  have hfix_not_out : ∀ f : String, ∀ c : Char, ∀ r : List Char,
      f.toList = c :: r → c ≠ 'o' → f ∉ portNames streams lanes "out" := by
    intro f c r hf hco hmem
    simp only [portNames, mem_sourceGrid_iff] at hmem
    rcases hmem with ⟨s, _, l, _, heq⟩
    exact fixed_ne_payload f streams lanes "out" c 'o' r ['u', 't'] hf rfl hco s l heq.symm
  have hmid :
      (((List.range lanes).flatMap fun n => ["bus" ++ Nat.repr n, "debus" ++ Nat.repr n]) ++
        portNames streams lanes "in" ++ portNames streams lanes "out").Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hbd, hin, fun x hx y hy hxy => hdisj_bd_in x hx (hxy ▸ hy)⟩, hout, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_append] at hx
    rcases hx with hxb | hxi
    · exact hdisj_bd_out x hxb hy
    · exact hdisj_in_out x hxi hy
  have hnot_mid : ∀ f : String, ∀ c : Char, ∀ r : List Char,
      f.toList = c :: r → c ≠ 'b' → (c ≠ 'd' ∨ f = "dvalid") → c ≠ 'i' → c ≠ 'o' →
      f ∉ (((List.range lanes).flatMap fun n => ["bus" ++ Nat.repr n, "debus" ++ Nat.repr n]) ++
        portNames streams lanes "in" ++ portNames streams lanes "out") := by
    intro f c r hf hcb hcd hci hco hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact hfix_not_bd f c r hf hcb hcd h1
    · exact hfix_not_in f c r hf hci h2
    · exact hfix_not_out f c r hf hco h3
  cases async with
  | true =>
    have hre : generatedBlocks streams lanes true =
        ["sync", "en", "sync_out", "dvalid"] ++
        (((List.range lanes).flatMap fun n => ["bus" ++ Nat.repr n, "debus" ++ Nat.repr n]) ++
          portNames streams lanes "in" ++ portNames streams lanes "out") ++
        ["square_transposer", "reorder", "logical"] := by
      simp [generatedBlocks, List.append_assoc]
    rw [hre, List.nodup_append, List.nodup_append]
    refine ⟨⟨by decide, hmid, ?_⟩, by decide, ?_⟩
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hnot_mid "sync" 's' ['y', 'n', 'c'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) hy
      · exact hnot_mid "en" 'e' ['n'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) hy
      · exact hnot_mid "sync_out" 's' ['y', 'n', 'c', '_', 'o', 'u', 't'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) hy
      · exact hnot_mid "dvalid" 'd' ['v', 'a', 'l', 'i', 'd'] rfl (by decide) (Or.inr rfl) (by decide) (by decide) hy
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hy with rfl | rfl | rfl
      · rcases hx with (h | h | h | h) | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hnot_mid "square_transposer" 's' ['q', 'u', 'a', 'r', 'e', '_', 't', 'r', 'a', 'n', 's', 'p', 'o', 's', 'e', 'r'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) (by simpa only [List.mem_append] using h)
      · rcases hx with (h | h | h | h) | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hnot_mid "reorder" 'r' ['e', 'o', 'r', 'd', 'e', 'r'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) (by simpa only [List.mem_append] using h)
      · rcases hx with (h | h | h | h) | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hnot_mid "logical" 'l' ['o', 'g', 'i', 'c', 'a', 'l'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) (by simpa only [List.mem_append] using h)
  | false =>
    have hre : generatedBlocks streams lanes false =
        ["sync", "sync_out"] ++
        (((List.range lanes).flatMap fun n => ["bus" ++ Nat.repr n, "debus" ++ Nat.repr n]) ++
          portNames streams lanes "in" ++ portNames streams lanes "out") ++
        ["square_transposer", "reorder", "en", "ten"] := by
      simp [generatedBlocks, List.append_assoc]
    rw [hre, List.nodup_append, List.nodup_append]
    refine ⟨⟨by decide, hmid, ?_⟩, by decide, ?_⟩
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hnot_mid "sync" 's' ['y', 'n', 'c'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) hy
      · exact hnot_mid "sync_out" 's' ['y', 'n', 'c', '_', 'o', 'u', 't'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) hy
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hy with rfl | rfl | rfl | rfl
      · rcases hx with (h | h) | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hnot_mid "square_transposer" 's' ['q', 'u', 'a', 'r', 'e', '_', 't', 'r', 'a', 'n', 's', 'p', 'o', 's', 'e', 'r'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) (by simpa only [List.mem_append] using h)
      · rcases hx with (h | h) | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hnot_mid "reorder" 'r' ['e', 'o', 'r', 'd', 'e', 'r'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) (by simpa only [List.mem_append] using h)
      · rcases hx with (h | h) | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hnot_mid "en" 'e' ['n'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) (by simpa only [List.mem_append] using h)
      · rcases hx with (h | h) | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hnot_mid "ten" 't' ['e', 'n'] rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) (by simpa only [List.mem_append] using h)

/-- Exact membership characterization of `generatedWires` against the independent wire
specification `ExpectedWire`, across all `(streams, lanes, async)`. Emptying
`generatedWires` or dropping/rewiring any payload, lane, or control edge falsifies this. -/
theorem generatedWires_complete (streams lanes : Nat) (async : Bool) (w : Wire) :
    w ∈ generatedWires streams lanes async ↔ ExpectedWire streams lanes async w := by
  constructor
  · intro hw
    simp only [generatedWires, List.mem_append, List.mem_flatten, mem_sourceGrid_iff,
      List.mem_flatMap, List.mem_range] at hw
    rcases hw with (⟨ws, ⟨s, hs, l, hl, rfl⟩, hws⟩ | hctrl) | ⟨l, hl, hlw⟩
    · simp only [streamWires, List.mem_cons, List.not_mem_nil, or_false] at hws
      exact Or.inl ⟨s, hs, l, hl, hws⟩
    · cases async with
      | true =>
        simp only [controlWires, ite_true, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hctrl
        rcases hctrl with (rfl | rfl) | hrest
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hrest⟩))))
      | false =>
        simp only [controlWires, Bool.false_eq_true, ite_false, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hctrl
        rcases hctrl with (rfl | rfl) | hrest
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hrest⟩))))
    · simp only [laneWires, List.mem_cons, List.not_mem_nil, or_false] at hlw
      exact Or.inr (Or.inl ⟨l, hl, hlw⟩)
  · intro hw
    simp only [generatedWires, List.mem_append, List.mem_flatten, mem_sourceGrid_iff,
      List.mem_flatMap, List.mem_range]
    rcases hw with ⟨s, hs, l, hl, hsw⟩ | ⟨l, hl, hlw⟩ | rfl | rfl | ⟨ha, hrest⟩ | ⟨ha, hrest⟩
    · left; left
      exact ⟨streamWires streams lanes s l, ⟨s, hs, l, hl, rfl⟩, by simpa [streamWires] using hsw⟩
    · right
      exact ⟨l, hl, by simpa [laneWires] using hlw⟩
    · left; right
      cases async <;> simp [controlWires]
    · left; right
      cases async <;> simp [controlWires]
    · subst ha
      left; right
      simpa [controlWires] using Or.inr (Or.inr hrest)
    · subst ha
      left; right
      simpa [controlWires] using Or.inr (Or.inr hrest)

private theorem streamWires_flatten_nodup (streams lanes : Nat) :
    (sourceGrid streams lanes (streamWires streams lanes)).flatten.Nodup := by
  have h1 : ∀ s < streams, ∀ l < lanes, (streamWires streams lanes s l).Nodup := by
    intro s _ l _
    simp only [streamWires, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    intro heq
    have hsrc : payloadName streams lanes "in" s l = "debus" ++ Nat.repr l :=
      by simpa using congrArg Wire.sourceBlock heq
    exact debus_ne_payload streams lanes "in" 'i' ['n'] rfl (by decide) l s l hsrc.symm
  have hpair : ∀ s1 < streams, ∀ l1 < lanes, ∀ s2 < streams, ∀ l2 < lanes,
      (s1, l1) ≠ (s2, l2) →
      ∀ w ∈ streamWires streams lanes s1 l1, w ∉ streamWires streams lanes s2 l2 := by
    intro s1 hs1 l1 hl1 s2 hs2 l2 hl2 hne w hw1 hw2
    simp only [streamWires, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · have hsrc : payloadName streams lanes "in" s1 l1 = payloadName streams lanes "in" s2 l2 :=
        congrArg Wire.sourceBlock h
      have ⟨hs, hl⟩ := payloadName_injective streams lanes "in" (by decide) s1 l1 s2 l2 hs1 hl1 hs2 hl2 hsrc
      exact hne (Prod.ext hs hl)
    · exact debus_ne_payload streams lanes "in" 'i' ['n'] rfl (by decide) l2 s1 l1 (congrArg Wire.sourceBlock h).symm
    · exact debus_ne_payload streams lanes "in" 'i' ['n'] rfl (by decide) l1 s2 l2 (congrArg Wire.sourceBlock h)
    · have htgt : payloadName streams lanes "out" s1 l1 = payloadName streams lanes "out" s2 l2 :=
        congrArg Wire.targetBlock h
      have ⟨hs, hl⟩ := payloadName_injective streams lanes "out" (by decide) s1 l1 s2 l2 hs1 hl1 hs2 hl2 htgt
      exact hne (Prod.ext hs hl)
  have hrow : ∀ s < streams,
      ((List.range lanes).map (streamWires streams lanes s)).flatten.Nodup := by
    intro s hs
    have aux : ∀ k ≤ lanes,
        ((List.range k).map (streamWires streams lanes s)).flatten.Nodup := by
      intro k hk
      induction k with
      | zero => simp
      | succ j ih =>
        rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, List.nodup_append]
        refine ⟨ih (by omega), h1 s hs j (by omega), ?_⟩
        intro w1 hw1 w2 hw2 heq; subst heq
        simp only [List.mem_flatten, List.mem_map, List.mem_range] at hw1
        rcases hw1 with ⟨_, ⟨l1, hl1, rfl⟩, hmem⟩
        exact hpair s hs l1 (by omega) s hs j (by omega) (by intro h; have := congrArg Prod.snd h; omega) w1 hmem hw2
    exact aux lanes (Nat.le_refl _)
  have auxS : ∀ m ≤ streams,
      (sourceGrid m lanes (streamWires streams lanes)).flatten.Nodup := by
    intro m hm
    induction m with
    | zero => simp [sourceGrid]
    | succ s ih =>
      rw [sourceGrid_succ, List.flatten_append, List.nodup_append]
      refine ⟨ih (by omega), hrow s (by omega), ?_⟩
      intro w1 hw1 w2 hw2 heq; subst heq
      simp only [List.mem_flatten, mem_sourceGrid_iff, List.mem_map, List.mem_range] at hw1 hw2
      rcases hw1 with ⟨_, ⟨s1, hs1, l1, hl1, rfl⟩, hm1⟩
      rcases hw2 with ⟨_, ⟨l2, hl2, rfl⟩, hm2⟩
      exact hpair s1 (by omega) l1 hl1 s (by omega) l2 hl2 (by intro h; have := congrArg Prod.fst h; omega) w1 hm1 hm2
  exact auxS streams (Nat.le_refl _)

private theorem laneWires_flatMap_nodup (lanes : Nat) :
    ((List.range lanes).flatMap laneWires).Nodup := by
  induction lanes with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · simp only [laneWires, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_false_eq_true, List.nodup_nil, and_true, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (intro h; simp at h)
    · intro w1 hw1 w2 hw2 heq; subst heq
      simp only [List.mem_flatMap, List.mem_range, laneWires, List.mem_cons,
        List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with ⟨l1, hl1, rfl | rfl | rfl⟩ <;> rcases hw2 with h | h | h <;> (simp at h; try omega)

private theorem controlWires_nodup (lanes : Nat) (async : Bool) :
    (controlWires lanes async).Nodup := by
  cases async with
  | true =>
    simp only [controlWires, ite_true, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> try omega
  | false =>
    simp [controlWires]

private theorem payload_in_ne_fixed (streams lanes s l : Nat) (fixed : String)
    (hhead : fixed.toList.head? ≠ some 'i') :
    payloadName streams lanes "in" s l ≠ fixed := by
  intro h
  rcases payloadName_toList_head streams lanes "in" s l with ⟨rest, hr⟩
  have hl : (payloadName streams lanes "in" s l).toList = fixed.toList := congrArg String.toList h
  rw [hr] at hl
  have : fixed.toList.head? = some 'i' := by rw [← hl]; rfl
  exact hhead this

private theorem debus_ne_fixed (n : Nat) (fixed : String)
    (hhead : fixed.toList.head? ≠ some 'd') :
    "debus" ++ Nat.repr n ≠ fixed := by
  intro h
  have hl : ("debus" ++ Nat.repr n).toList = fixed.toList := congrArg String.toList h
  have : fixed.toList.head? = some 'd' := by rw [← hl]; simp [String.toList_append]
  exact hhead this

private theorem bus_ne_fixed (n : Nat) (fixed : String)
    (hhead : fixed.toList.head? ≠ some 'b') :
    "bus" ++ Nat.repr n ≠ fixed := by
  intro h
  have hl : ("bus" ++ Nat.repr n).toList = fixed.toList := congrArg String.toList h
  have : fixed.toList.head? = some 'b' := by rw [← hl]; simp [String.toList_append]
  exact hhead this

private theorem controlWires_source_fixed (lanes : Nat) (async : Bool) (w : Wire)
    (hw : w ∈ controlWires lanes async) :
    w.sourceBlock = "sync" ∨ w.sourceBlock = "square_transposer" ∨
    w.sourceBlock = "en" ∨ w.sourceBlock = "reorder" ∨ w.sourceBlock = "logical" := by
  cases async with
  | false =>
    simp only [controlWires, Bool.false_eq_true, ite_false, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | (rfl | rfl | rfl) <;> simp
  | true =>
    simp only [controlWires, ite_true, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- Every wire in `generatedWires` is pairwise distinct (`Nodup`) across all
`(streams, lanes, async)` configurations. -/
theorem generatedWires_nodup (streams lanes : Nat) (async : Bool) :
    (generatedWires streams lanes async).Nodup := by
  unfold generatedWires
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨streamWires_flatten_nodup streams lanes, controlWires_nodup lanes async, ?_⟩,
    laneWires_flatMap_nodup lanes, ?_⟩
  · intro w1 hw1 w2 hw2 heq; subst heq
    have hcf := controlWires_source_fixed lanes async w1 hw2
    simp only [List.mem_flatten, mem_sourceGrid_iff] at hw1
    rcases hw1 with ⟨ws, ⟨s, _, l, _, rfl⟩, hws⟩
    simp only [streamWires, List.mem_cons, List.not_mem_nil, or_false] at hws
    rcases hws with rfl | rfl
    · rcases hcf with h | h | h | h | h <;>
        exact payload_in_ne_fixed streams lanes s l _ (by decide) h
    · rcases hcf with h | h | h | h | h <;>
        exact debus_ne_fixed l _ (by decide) h
  · intro w1 hw1 w2 hw2 heq; subst heq
    simp only [List.mem_flatMap, List.mem_range] at hw2
    rcases hw2 with ⟨l2, _, hlw2⟩
    simp only [laneWires, List.mem_cons, List.not_mem_nil, or_false] at hlw2
    simp only [List.mem_append, List.mem_flatten, mem_sourceGrid_iff] at hw1
    rcases hlw2 with rfl | rfl | rfl
    · rcases hw1 with ⟨ws, ⟨s, _, l1, _, rfl⟩, hws⟩ | hctrl
      · simp only [streamWires, List.mem_cons, List.not_mem_nil, or_false] at hws
        rcases hws with h | h
        · exact bus_ne_payload streams lanes "in" 'i' ['n'] rfl (by decide) l2 s l1 (by simpa using congrArg Wire.sourceBlock h)
        · exact bus_ne_debus l2 l1 (by simpa using congrArg Wire.sourceBlock h)
      · have hcf := controlWires_source_fixed lanes async _ hctrl
        rcases hcf with h | h | h | h | h <;>
          exact bus_ne_fixed l2 _ (by decide) h
    · rcases hw1 with ⟨ws, ⟨s, _, l1, _, rfl⟩, hws⟩ | hctrl
      · simp only [streamWires, List.mem_cons, List.not_mem_nil, or_false] at hws
        rcases hws with h | h
        · exact payload_in_ne_fixed streams lanes s l1 "square_transposer" (by decide) (Eq.symm (by simpa using congrArg Wire.sourceBlock h))
        · exact debus_ne_fixed l1 "square_transposer" (by decide) (Eq.symm (by simpa using congrArg Wire.sourceBlock h))
      · cases async with
        | false =>
          simp only [controlWires, Bool.false_eq_true, ite_false, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hctrl
          rcases hctrl with (h | h) | (h | h | h) <;> (simp at h; try omega)
        | true =>
          simp only [controlWires, ite_true, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hctrl
          rcases hctrl with (h | h) | (h | h | h | h | h | h) <;> (simp at h; try omega)
    · rcases hw1 with ⟨ws, ⟨s, _, l1, _, rfl⟩, hws⟩ | hctrl
      · simp only [streamWires, List.mem_cons, List.not_mem_nil, or_false] at hws
        rcases hws with h | h
        · exact payload_in_ne_fixed streams lanes s l1 "reorder" (by decide) (Eq.symm (by simpa using congrArg Wire.sourceBlock h))
        · exact debus_ne_fixed l1 "reorder" (by decide) (Eq.symm (by simpa using congrArg Wire.sourceBlock h))
      · cases async with
        | false =>
          simp only [controlWires, Bool.false_eq_true, ite_false, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hctrl
          rcases hctrl with (h | h) | (h | h | h) <;> (simp at h; try omega)
        | true =>
          simp only [controlWires, ite_true, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hctrl
          rcases hctrl with (h | h) | (h | h | h | h | h | h) <;> (simp at h; try omega)

/-- End-to-end 5-hop payload connectivity for every `(stream, lane)` pair:
`in_<s,l>/1 -> bus<l>/(s+1)`, `bus<l>/1 -> square_transposer/(l+2)`,
`square_transposer/(l+2) -> reorder/(l+3)`, `reorder/(l+3) -> debus<l>/1`,
`debus<l>/(s+1) -> out_<s,l>/1`. -/
theorem generated_data_path_connected (streams lanes stream lane : Nat) (async : Bool)
    (hs : stream < streams) (hl : lane < lanes) :
    Wire.mk (payloadName streams lanes "in" stream lane) 1 ("bus" ++ Nat.repr lane) (stream + 1)
      ∈ generatedWires streams lanes async ∧
    Wire.mk ("bus" ++ Nat.repr lane) 1 "square_transposer" (lane + 2)
      ∈ generatedWires streams lanes async ∧
    Wire.mk "square_transposer" (lane + 2) "reorder" (lane + 3)
      ∈ generatedWires streams lanes async ∧
    Wire.mk "reorder" (lane + 3) ("debus" ++ Nat.repr lane) 1
      ∈ generatedWires streams lanes async ∧
    Wire.mk ("debus" ++ Nat.repr lane) (stream + 1) (payloadName streams lanes "out" stream lane) 1
      ∈ generatedWires streams lanes async := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (generatedWires_complete streams lanes async _).2 (Or.inl ⟨stream, hs, lane, hl, Or.inl rfl⟩)
  · exact (generatedWires_complete streams lanes async _).2 (Or.inr (Or.inl ⟨lane, hl, Or.inl rfl⟩))
  · exact (generatedWires_complete streams lanes async _).2 (Or.inr (Or.inl ⟨lane, hl, Or.inr (Or.inl rfl)⟩))
  · exact (generatedWires_complete streams lanes async _).2 (Or.inr (Or.inl ⟨lane, hl, Or.inr (Or.inr rfl)⟩))
  · exact (generatedWires_complete streams lanes async _).2 (Or.inl ⟨stream, hs, lane, hl, Or.inr rfl⟩)

/-- Complete control-path connectivity across both operating modes: all 8 async control
edges (`async = true`) and all 5 synchronous control edges (`async = false`) appear in
`generatedWires`. -/
theorem generated_control_paths_connected (streams lanes : Nat) (async : Bool) :
    Wire.mk "sync" 1 "square_transposer" 1 ∈ generatedWires streams lanes async ∧
    Wire.mk "square_transposer" 1 "reorder" 1 ∈ generatedWires streams lanes async ∧
    (async = true →
      Wire.mk "en" 1 "square_transposer" (lanes + 2) ∈ generatedWires streams lanes true ∧
      Wire.mk "square_transposer" (lanes + 2) "reorder" 2 ∈ generatedWires streams lanes true ∧
      Wire.mk "reorder" 1 "logical" 1 ∈ generatedWires streams lanes true ∧
      Wire.mk "reorder" 2 "logical" 2 ∈ generatedWires streams lanes true ∧
      Wire.mk "logical" 1 "sync_out" 1 ∈ generatedWires streams lanes true ∧
      Wire.mk "reorder" 2 "dvalid" 1 ∈ generatedWires streams lanes true) ∧
    (async = false →
      Wire.mk "en" 1 "reorder" 2 ∈ generatedWires streams lanes false ∧
      Wire.mk "reorder" 1 "sync_out" 1 ∈ generatedWires streams lanes false ∧
      Wire.mk "reorder" 2 "ten" 1 ∈ generatedWires streams lanes false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (generatedWires_complete streams lanes async _).2 (Or.inr (Or.inr (Or.inl rfl)))
  · exact (generatedWires_complete streams lanes async _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (generatedWires_complete streams lanes true _).2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩)))))
  · intro _
    refine ⟨?_, ?_, ?_⟩ <;>
      exact (generatedWires_complete streams lanes false _).2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by simp⟩)))))

/-- Public output driver completeness: every public output block in `outputPorts`
(`sync_out`, all `out_<s,l>`, and `dvalid` when `async = true`) has its exact expected
driver on target port 1 in `generatedWires`. -/
theorem generated_public_output_drivers (streams lanes : Nat) (async : Bool) :
    (∀ s < streams, ∀ l < lanes,
      Wire.mk ("debus" ++ Nat.repr l) (s + 1) (payloadName streams lanes "out" s l) 1
        ∈ generatedWires streams lanes async) ∧
    (async = true →
      Wire.mk "logical" 1 "sync_out" 1 ∈ generatedWires streams lanes true ∧
      Wire.mk "reorder" 2 "dvalid" 1 ∈ generatedWires streams lanes true) ∧
    (async = false →
      Wire.mk "reorder" 1 "sync_out" 1 ∈ generatedWires streams lanes false) ∧
    (∀ p ∈ outputPorts lanes streams async,
      ∃ w ∈ generatedWires streams lanes async, w.targetBlock = p.name ∧ w.targetPort = 1) := by
  have hctrl := generated_control_paths_connected streams lanes async
  refine ⟨fun s hs l hl => (generated_data_path_connected streams lanes s l async hs hl).2.2.2.2,
    fun ha => ⟨(hctrl.2.2.1 ha).2.2.2.2.1, (hctrl.2.2.1 ha).2.2.2.2.2⟩,
    fun hf => (hctrl.2.2.2 hf).2.1, ?_⟩
  intro p hp
  simp only [outputPorts, dataPorts, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, mem_sourceGrid_iff] at hp
  rcases hp with (rfl | ⟨s, hs, l, hl, rfl⟩) | hlast
  · cases async with
    | true => exact ⟨⟨"logical", 1, "sync_out", 1⟩, (hctrl.2.2.1 rfl).2.2.2.2.1, rfl, rfl⟩
    | false => exact ⟨⟨"reorder", 1, "sync_out", 1⟩, (hctrl.2.2.2 rfl).2.1, rfl, rfl⟩
  · exact ⟨⟨"debus" ++ Nat.repr l, s + 1, payloadName streams lanes "out" s l, 1⟩,
      (generated_data_path_connected streams lanes s l async hs hl).2.2.2.2, rfl, rfl⟩
  · cases async with
    | false => simp at hlast
    | true =>
      simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hlast
      subst hlast
      exact ⟨⟨"reorder", 2, "dvalid", 1⟩, (hctrl.2.2.1 rfl).2.2.2.2.2, rfl, rfl⟩

/-- Gate G1 §9.2 universal structural netlist completeness theorem for `fft_unscrambler`:
for every `(streams, lanes, async)`, `generatedBlocks` is duplicate-free and exact,
`generatedWires` is duplicate-free and exact against `ExpectedWire`, every wire endpoint
lies in `generatedBlocks`, and every public output port is driven on port 1. -/
theorem generated_netlist_complete (streams lanes : Nat) (async : Bool) :
    (generatedBlocks streams lanes async).Nodup ∧
    (∀ b, b ∈ generatedBlocks streams lanes async ↔ ExpectedBlock streams lanes async b) ∧
    (generatedWires streams lanes async).Nodup ∧
    (∀ w, w ∈ generatedWires streams lanes async ↔ ExpectedWire streams lanes async w) ∧
    (∀ w ∈ generatedWires streams lanes async,
      w.sourceBlock ∈ generatedBlocks streams lanes async ∧
      w.targetBlock ∈ generatedBlocks streams lanes async) ∧
    (∀ p ∈ outputPorts lanes streams async,
      ∃ w ∈ generatedWires streams lanes async, w.targetBlock = p.name ∧ w.targetPort = 1) :=
  ⟨generatedBlocks_nodup streams lanes async,
   generatedBlocks_complete streams lanes async,
   generatedWires_nodup streams lanes async,
   generatedWires_complete streams lanes async,
   generated_wires_endpoints_in_blocks streams lanes async,
   (generated_public_output_drivers streams lanes async).2.2.2⟩

/-- Output slices are raw unsigned complex words, not floating arithmetic. -/
structure SliceMetadata where
  width : Nat
  leastBit : Nat
  signed : Bool
  binaryPoint : Int
  childPort : Nat
  deriving DecidableEq, Repr

/-- General resolved complex-word width, including odd widths. -/
def wordStreamSlice (streams wordWidth stream : Nat) : SliceMetadata :=
  ⟨wordWidth, (streams - 1 - stream) * wordWidth, false, 0, stream + 1⟩

theorem word_stream_slice_metadata (streams wordWidth stream : Nat) :
    (wordStreamSlice streams wordWidth stream).width = wordWidth ∧
    (wordStreamSlice streams wordWidth stream).signed = false ∧
    (wordStreamSlice streams wordWidth stream).binaryPoint = 0 ∧
    (wordStreamSlice streams wordWidth stream).childPort = stream + 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem word_stream_slice_in_bus (streams wordWidth stream : Nat) (hs : stream < streams) :
    (wordStreamSlice streams wordWidth stream).leastBit +
      (wordStreamSlice streams wordWidth stream).width ≤ streams * wordWidth := by
  change (streams - 1 - stream) * wordWidth + wordWidth ≤ _
  calc
    _ = (streams - 1 - stream + 1) * wordWidth := (Nat.succ_mul _ _).symm
    _ ≤ streams * wordWidth := Nat.mul_le_mul_right _ (by omega)

theorem word_stream_slices_disjoint (streams wordWidth first second : Nat)
    (order : first < second) (last : second < streams) :
    (wordStreamSlice streams wordWidth second).leastBit +
      (wordStreamSlice streams wordWidth second).width ≤
      (wordStreamSlice streams wordWidth first).leastBit := by
  change (streams - 1 - second) * wordWidth + wordWidth ≤
    (streams - 1 - first) * wordWidth
  calc
    _ = (streams - 1 - second + 1) * wordWidth := (Nat.succ_mul _ _).symm
    _ ≤ (streams - 1 - first) * wordWidth := Nat.mul_le_mul_right _ (by omega)

/-- Integer component-width specialization; the scalar adapter uses
`wordStreamSlice` and does not impose an even complex-word width. -/
def streamSlice (streams componentBits stream : Nat) : SliceMetadata :=
  ⟨2 * componentBits, (streams - 1 - stream) * (2 * componentBits),
    false, 0, stream + 1⟩

theorem stream_slice_integer_bridge (streams componentBits stream : Nat) :
    streamSlice streams componentBits stream =
      wordStreamSlice streams (2 * componentBits) stream := rfl

theorem odd_width_stream_slices :
    wordStreamSlice 2 37 0 = ⟨37, 37, false, 0, 1⟩ ∧
    wordStreamSlice 2 37 1 = ⟨37, 0, false, 0, 2⟩ := by decide

theorem stream_slice_metadata (streams componentBits stream : Nat) :
    (streamSlice streams componentBits stream).width = 2 * componentBits ∧
    (streamSlice streams componentBits stream).signed = false ∧
    (streamSlice streams componentBits stream).binaryPoint = 0 ∧
    (streamSlice streams componentBits stream).childPort = stream + 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem stream_slice_in_bus (streams componentBits stream : Nat) (hs : stream < streams) :
    (streamSlice streams componentBits stream).leastBit +
      (streamSlice streams componentBits stream).width ≤ streams * (2 * componentBits) := by
  change (streams - 1 - stream) * (2 * componentBits) + 2 * componentBits ≤ _
  calc
    _ = (streams - 1 - stream + 1) * (2 * componentBits) :=
      (Nat.succ_mul _ _).symm
    _ ≤ streams * (2 * componentBits) := Nat.mul_le_mul_right _ (by omega)

theorem stream_slices_disjoint (streams componentBits first second : Nat)
    (order : first < second) (last : second < streams) :
    (streamSlice streams componentBits second).leastBit +
      (streamSlice streams componentBits second).width ≤
      (streamSlice streams componentBits first).leastBit := by
  change (streams - 1 - second) * (2 * componentBits) + 2 * componentBits ≤
    (streams - 1 - first) * (2 * componentBits)
  calc
    _ = (streams - 1 - second + 1) * (2 * componentBits) :=
      (Nat.succ_mul _ _).symm
    _ ≤ (streams - 1 - first) * (2 * componentBits) :=
      Nat.mul_le_mul_right _ (by omega)

/-- CASPER-340 positive contract: `bus_expand_init.m` accumulates `acc_bits` in
`uint64` and formats `'bit1'` via `sprintf('%d', -int64(acc_bits))`, preserving
exact integer offsets beyond the binary64 `2^53` precision threshold. -/
def busExpandSliceOffset64 (wordWidth stream : Nat) : Int :=
  -(Int.ofNat ((stream * wordWidth) % 2 ^ 64))

def busExpandSliceOffsetExact (wordWidth stream : Nat) : Int :=
  -(Int.ofNat (stream * wordWidth))

theorem bus_expand_slice_offset_exact (wordWidth stream : Nat)
    (hbound : stream * wordWidth < 2 ^ 63) :
    busExpandSliceOffset64 wordWidth stream = busExpandSliceOffsetExact wordWidth stream := by
  have hlt : stream * wordWidth < 2 ^ 64 := by
    have hpow : 2 ^ 63 < 2 ^ 64 := by decide
    omega
  simp [busExpandSliceOffset64, busExpandSliceOffsetExact, Nat.mod_eq_of_lt hlt]

theorem bus_expand_beyond_binary64_exact :
    busExpandSliceOffset64 (2 ^ 53 + 1) 1 = -(Int.ofNat (2 ^ 53 + 1)) := by decide

/-- CASPER-335 positive contract: resealed `square_transposer` / `barrel_switcher`
uses `Mux%d_%d`, eliminating all mux-name collisions including stage 11 (`m >= 11`). -/
theorem inherited_barrel_names_collision_free (i j k l : Nat) :
    Casper.Blocks.SquareTransposer.muxName i j =
      Casper.Blocks.SquareTransposer.muxName k l ↔ i = k ∧ j = l :=
  Casper.Blocks.SquareTransposer.mux_names_collision_free_iff i j k l

theorem inherited_barrel_stage_eleven_distinct (m : Nat) (hm : 11 ≤ m) :
    Casper.Blocks.SquareTransposer.validMuxLocation m 1 11 ∧
    Casper.Blocks.SquareTransposer.validMuxLocation m 2 1 ∧
    Casper.Blocks.SquareTransposer.muxName 1 11 = "Mux1_11" ∧
    Casper.Blocks.SquareTransposer.muxName 2 1 = "Mux2_1" ∧
    Casper.Blocks.SquareTransposer.muxName 1 11 ≠
      Casper.Blocks.SquareTransposer.muxName 2 1 :=
  Casper.Blocks.SquareTransposer.stage_eleven_distinct m hm

/-! ## `reuse_block.m` preserved omitted params and short-circuit child redraw lifecycle -/

structure ChildBlockSpec where
  name : String
  refblk : String
  assignedParams : List (String × String)
  deriving DecidableEq, Repr

structure ExistingHandle where
  parent : String
  source : String
  params : List (String × String)
  deriving DecidableEq, Repr

structure ReuseSite where
  parent : String
  found : List ExistingHandle
  forceReuse : Bool := false
  childCallbackError : Bool := false
  deriving DecidableEq, Repr

def directHandles (parent : String) (found : List ExistingHandle) : List ExistingHandle :=
  found.filter (fun h => h.parent == parent)

def mergeParams (existing assigned : List (String × String)) : List (String × String) :=
  let overridden := assigned.map Prod.fst
  existing.filter (fun kv => !(kv.1 ∈ overridden)) ++ assigned

def asciiLowerStr (s : String) : String :=
  String.ofList (s.toList.map fun c => Char.ofNat (asciiLowerUnit c.toNat))

inductive ChildVisitResult where
  | created (params : List (String × String))
  | reused (params : List (String × String))
  | replaced (params : List (String × String))
  | multipleBlocksError
  | callbackError
  deriving DecidableEq, Repr

def ChildVisitResult.isError : ChildVisitResult → Bool
  | .multipleBlocksError | .callbackError => true
  | _ => false

/-- Exact `reuse_block.m` dispatch: filters `Parent == blk`, throws
`casper:MultipleBlocksForName` on `> 1` handles, preserves omitted parameters on
matching `strcmpi(source, refblk)` reuse, replaces on mismatch (unless forced),
and propagates child mask callback errors. -/
def reuseBlockStep (spec : ChildBlockSpec) (site : ReuseSite) : ChildVisitResult :=
  match directHandles site.parent site.found with
  | [] =>
      if site.childCallbackError then .callbackError else .created spec.assignedParams
  | [h] =>
      if site.childCallbackError then .callbackError
      else if asciiLowerStr h.source == asciiLowerStr spec.refblk || site.forceReuse then
        .reused (mergeParams h.params spec.assignedParams)
      else
        .replaced spec.assignedParams
  | _ :: _ :: _ => .multipleBlocksError

/-- Omitted parameters (such as `reorder.software_controlled` or synchronous `en.const`)
are preserved verbatim whenever `reuse_block` reuses a matching direct child. -/
theorem reuse_block_preserves_omitted_params (spec : ChildBlockSpec) (site : ReuseSite)
    (h : ExistingHandle) (k v : String)
    (hsingle : directHandles site.parent site.found = [h])
    (hmatch : asciiLowerStr h.source = asciiLowerStr spec.refblk)
    (hnoerr : site.childCallbackError = false)
    (hmem : (k, v) ∈ h.params)
    (homitted : k ∉ spec.assignedParams.map Prod.fst) :
    reuseBlockStep spec site = .reused (mergeParams h.params spec.assignedParams) ∧
    (k, v) ∈ mergeParams h.params spec.assignedParams := by
  constructor
  · simp [reuseBlockStep, hsingle, hmatch, hnoerr]
  · simp [mergeParams, hmem, homitted]

/-- Short-circuit child traversal: records each child in exact source order and stops
immediately after the first failing child (never visiting later children). -/
def visitChildren (sites : String → ReuseSite) :
    List ChildBlockSpec → List (String × ChildVisitResult)
  | [] => []
  | c :: cs =>
      let r := reuseBlockStep c (sites c.name)
      (c.name, r) :: (if r.isError then [] else visitChildren sites cs)

theorem visitChildren_prefix (sites : String → ReuseSite)
    (prior rest : List ChildBlockSpec)
    (h : ∀ c ∈ prior, (reuseBlockStep c (sites c.name)).isError = false) :
    visitChildren sites (prior ++ rest) =
      prior.map (fun c => (c.name, reuseBlockStep c (sites c.name))) ++
        visitChildren sites rest := by
  induction prior with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.cons_append, visitChildren, h c List.mem_cons_self, Bool.false_eq_true,
        ite_false, List.map_cons, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]

theorem visitChildren_all_ok (sites : String → ReuseSite) (cs : List ChildBlockSpec) :
    (visitChildren sites cs).all (fun p => !p.2.isError) =
      cs.all (fun c => !(reuseBlockStep c (sites c.name)).isError) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      by_cases herr : (reuseBlockStep c (sites c.name)).isError = true
      · simp [visitChildren, herr]
      · simp [visitChildren, herr, ih]

structure RedrawOutcome where
  decision : CallbackResult
  visits : List (String × ChildVisitResult)
  saved : Bool
  finalCache : Option SavedUserData
  deriving BEq, Repr

/-- Complete redraw + cache lifecycle starting from an ARBITRARY prior cache `oldCache`:
- non-redraw outcomes preserve `oldCache` untouched;
- redraw executes `delete_lines` → `invalidate_state` (clearing `stateHash` while keeping
  `snapshot` and `parameters`), visits children with short-circuit error handling, and
  calls `save_state` (`draw_version` 2, snapshot v3) ONLY if every child succeeds. -/
def executeRedraw (oldCache : SavedUserData) (ctx : Context) (p : Parameters)
    (varargin : List MatlabValue) (newHash : Nat)
    (children : List ChildBlockSpec) (sites : String → ReuseSite) : RedrawOutcome :=
  let decision := callback ctx p
  match decision with
  | .redraw (.children _ _) =>
      let invalidated := invalidateStateRecord (some oldCache)
      let visits := visitChildren sites children
      let allOk := visits.all (fun entry => !entry.2.isError)
      if allOk then
        let stateArgs := fftUnscramblerStateArgs varargin
        let savedRecord := saveStateRecord ctx.inLibrary stateArgs stateArgs newHash
        { decision := decision, visits := visits, saved := true, finalCache := some savedRecord }
      else
        { decision := decision, visits := visits, saved := false, finalCache := invalidated }
  | _ =>
      { decision := decision, visits := [], saved := false, finalCache := some oldCache }

/-- Non-vacuous cache-clearing and short-circuit theorem: quantified over ANY prior
`oldCache : SavedUserData`, ANY valid redraw parameters, and ANY first failing child `c`,
`executeRedraw` stops at `c` (never visiting `rest`), does NOT call `save_state`,
leaves `oldCache.snapshot` and `oldCache.parameters` intact, clears `stateHash := none`,
and forces `same_state` to miss for EVERY key `nextArgs` and hash `nextH`. -/
theorem child_error_short_circuits_and_invalidates_cache
    (oldCache : SavedUserData) (ctx : Context) (p : Parameters)
    (varargin : List MatlabValue) (newHash : Nat)
    (prior : List ChildBlockSpec) (c : ChildBlockSpec) (rest : List ChildBlockSpec)
    (sites : String → ReuseSite) (childRes : Casper.ReorderFamily.Resolution)
    (hdraw : callback ctx p = .redraw (.children p childRes))
    (hbefore : ∀ d ∈ prior, (reuseBlockStep d (sites d.name)).isError = false)
    (herr : (reuseBlockStep c (sites c.name)).isError = true) :
    let out := executeRedraw oldCache ctx p varargin newHash (prior ++ c :: rest) sites
    out.visits =
      prior.map (fun d => (d.name, reuseBlockStep d (sites d.name))) ++
        [(c.name, reuseBlockStep c (sites c.name))] ∧
    out.saved = false ∧
    out.finalCache = some { oldCache with stateHash := none } ∧
    (∀ nextArgs nextH, sameStateCheck out.finalCache nextArgs nextH = false) := by
  have hvis : visitChildren sites (prior ++ c :: rest) =
      prior.map (fun d => (d.name, reuseBlockStep d (sites d.name))) ++
        [(c.name, reuseBlockStep c (sites c.name))] := by
    rw [visitChildren_prefix sites prior (c :: rest) hbefore]
    simp [visitChildren, herr]
  have hnotok : (visitChildren sites (prior ++ c :: rest)).all (fun entry => !entry.2.isError) = false := by
    rw [hvis]
    simp [herr]
  dsimp only
  unfold executeRedraw
  rw [hdraw]
  dsimp only
  rw [hnotok]
  refine ⟨by simpa using hvis, rfl, invalidate_state_preserves_snapshot_and_params oldCache, ?_⟩
  intro nextArgs nextH
  exact invalidate_state_forces_miss oldCache nextArgs nextH

/-- Non-vacuous populated-cache witness: starting from a populated v3 cache that
initially hits `same_state`, a failing `reorder` child aborts redraw, leaves `stateHash`
cleared while retaining `snapshot` and `parameters`, and forces `same_state` to miss
for every `(nextArgs, nextH)`. -/
theorem populated_cache_invalidated_on_reorder_error
    (oldArgs : List MatlabValue) (oldHash newHash : Nat) (varargin : List MatlabValue)
    (hvalid : ParentValid { fftSize := 6, logLanes := 2 })
    (hsnap : sameValuesList oldArgs oldArgs = true) :
    let oldCache := saveStateRecord false oldArgs oldArgs oldHash
    let children : List ChildBlockSpec :=
      [ ⟨"square_transposer", "casper_library_reorder/square_transposer", [("n_inputs", "2")]⟩,
        ⟨"reorder", "casper_library_reorder/reorder", [("double_buffer", "0")]⟩,
        ⟨"logical", "xbsIndex_r4/Logical", [("logical_function", "AND")]⟩ ]
    let sites : String → ReuseSite := fun name =>
      if name == "reorder" then { parent := "blk", found := [], childCallbackError := true }
      else { parent := "blk", found := [], childCallbackError := false }
    let out := executeRedraw oldCache {} { fftSize := 6, logLanes := 2 } varargin newHash children sites
    sameStateCheck (some oldCache) oldArgs oldHash = true ∧
    out.visits = [("square_transposer", .created [("n_inputs", "2")]), ("reorder", .callbackError)] ∧
    out.saved = false ∧
    out.finalCache = some { oldCache with stateHash := none } ∧
    (∀ nextArgs nextH, sameStateCheck out.finalCache nextArgs nextH = false) := by
  dsimp only
  have hhit : sameStateCheck (some (saveStateRecord false oldArgs oldArgs oldHash)) oldArgs oldHash = true := by
    simp [sameStateCheck, saveStateRecord, hsnap]
  have hdraw : callback {} { fftSize := 6, logLanes := 2 } =
      .redraw (.children { fftSize := 6, logLanes := 2 }
        (Casper.ReorderFamily.resolve (reorderParameters { fftSize := 6, logLanes := 2 }))) := by
    simp [callback, plan, hvalid, componentWidth]
  have hmain := child_error_short_circuits_and_invalidates_cache
    (saveStateRecord false oldArgs oldArgs oldHash) {} { fftSize := 6, logLanes := 2 }
    varargin newHash
    [⟨"square_transposer", "casper_library_reorder/square_transposer", [("n_inputs", "2")]⟩]
    ⟨"reorder", "casper_library_reorder/reorder", [("double_buffer", "0")]⟩
    [⟨"logical", "xbsIndex_r4/Logical", [("logical_function", "AND")]⟩]
    (fun name =>
      if name == "reorder" then { parent := "blk", found := [], childCallbackError := true }
      else { parent := "blk", found := [], childCallbackError := false })
    (Casper.ReorderFamily.resolve (reorderParameters { fftSize := 6, logLanes := 2 }))
    hdraw
    (by intro d hd; simp only [List.mem_singleton] at hd; subst hd; rfl)
    rfl
  exact ⟨hhit, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-- When every child succeeds during redraw, `save_state` records a v3 snapshot with
`draw_version = 2` and `newHash`. -/
theorem successful_redraw_saves_v3_cache
    (oldCache : SavedUserData) (ctx : Context) (p : Parameters)
    (varargin : List MatlabValue) (newHash : Nat)
    (children : List ChildBlockSpec) (sites : String → ReuseSite)
    (childRes : Casper.ReorderFamily.Resolution)
    (hlib : ctx.inLibrary = false)
    (hdraw : callback ctx p = .redraw (.children p childRes))
    (hall : ∀ c ∈ children, (reuseBlockStep c (sites c.name)).isError = false) :
    let out := executeRedraw oldCache ctx p varargin newHash children sites
    out.saved = true ∧
    out.finalCache = some (saveStateRecord false (fftUnscramblerStateArgs varargin)
      (fftUnscramblerStateArgs varargin) newHash) := by
  have hok : (visitChildren sites children).all (fun entry => !entry.2.isError) = true := by
    rw [visitChildren_all_ok]
    exact List.all_eq_true.mpr fun c hc => by simp [hall c hc]
  dsimp only
  unfold executeRedraw
  rw [hdraw]
  dsimp only
  rw [hok, hlib]
  exact ⟨rfl, rfl⟩

end Casper.FftUnscrambler
