import CasperLean.Blocks.BusDualPortRamContract
import CasperLean.Blocks.BusDualPortRamPacking

/-!
# Tile geometry, lane maps and public word shape

The MSB-first tile partition of both ports, the `locate` decomposition of a
bus bit into (tile, tile bit), and the `pack`/`unpack` lane maps: every A word
bit has exactly one tile position and every B word bit has exactly one tile
position, for both `b_data_order` values and every aspect ratio. Public words
have exactly the configured widths, and unknown bits are never coerced to
known values.
-/

namespace Casper.BusDualPortRam

theorem drop_sum_eq (l : List Nat) (k : Nat) (hk : k < l.length) :
    (l.drop k).sum = l.getD k 0 + (l.drop (k + 1)).sum := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, List.getD_cons_succ]
      exact ih k (by simpa using hk)

theorem drop_sum_le (l : List Nat) (k : Nat) : (l.drop k).sum ≤ l.sum := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, List.sum_cons]
      have := ih k
      omega

/-- `locate` finds the tile and tile bit of every bus bit. -/
theorem locate_spec (ws : List Nat) (i : Nat) (h : i < ws.sum) :
    (locate ws i).1 < ws.length ∧ (locate ws i).2 < ws.getD (locate ws i).1 0 ∧
      (ws.drop ((locate ws i).1 + 1)).sum + (locate ws i).2 = i := by
  induction ws generalizing i with
  | nil => simp at h
  | cons w rest ih =>
    simp only [List.sum_cons] at h
    by_cases hr : rest.sum ≤ i
    · simp only [locate, hr, ↓reduceIte]
      simp
      omega
    · obtain ⟨h1, h2, h3⟩ := ih i (by omega)
      simp only [locate, hr, ↓reduceIte, List.length_cons, List.getD_cons_succ,
        List.drop_succ_cons]
      exact ⟨by omega, h2, h3⟩

/-- `locate` inverts the tile offsets. -/
theorem locate_offset (ws : List Nat) (k q : Nat) (hk : k < ws.length) (hq : q < ws.getD k 0) :
    locate ws ((ws.drop (k + 1)).sum + q) = (k, q) := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w rest ih =>
    cases k with
    | zero => simp [locate]
    | succ k =>
      have hk' : k < rest.length := by simpa using hk
      have hq' : q < rest.getD k 0 := by simpa using hq
      have hd := drop_sum_eq rest k hk'
      have hle := drop_sum_le rest k
      have hlt : ¬ rest.sum ≤ (rest.drop (k + 1)).sum + q := by omega
      simp only [List.drop_succ_cons]
      simp only [locate, hlt, ↓reduceIte, ih k hk' hq']

theorem sum_map_mul (l : List Nat) (r : Nat) : (l.map (fun w => w * r)).sum = l.sum * r := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

theorem sum_map_div (l : List Nat) (d : Nat) (h : ∀ w ∈ l, w % d = 0) :
    (l.map (fun w => w / d)).sum = l.sum / d := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : x % d = 0 := h x (by simp)
    rw [ih (fun w hw => h w (by simp [hw]))]
    have hx' : x = d * (x / d) := by
      have := Nat.div_add_mod x d
      omega
    by_cases hd : d = 0
    · subst hd
      simp
    · conv => rhs; rw [hx']
      rw [Nat.mul_add_div (by omega)]

theorem laneCount_of_nonneg (c : Config) (h : 0 ≤ c.ratioBits) : laneCount c = 1 := by
  unfold laneCount
  have : (-c.ratioBits).toNat = 0 := by omega
  simp [this]

theorem ratioUp_of_neg (c : Config) (h : c.ratioBits < 0) : ratioUp c = 1 := by
  unfold ratioUp
  have : c.ratioBits.toNat = 0 := by omega
  simp [this]

theorem scaleB_of_nonneg (c : Config) (h : 0 ≤ c.ratioBits) (w : Nat) :
    scaleB c w = w * ratioUp c := by
  simp [scaleB, laneCount_of_nonneg c h]

theorem scaleB_of_neg (c : Config) (h : c.ratioBits < 0) (w : Nat) :
    scaleB c w = w / laneCount c := by
  simp [scaleB, ratioUp_of_neg c h]

theorem permuteA_neg (c : Config) (h : permuteA c = true) : c.ratioBits < 0 := by
  simp only [permuteA, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem permuteB_pos (c : Config) (h : permuteB c = true) : 0 < c.ratioBits := by
  simp only [permuteB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem chunk_facts (c : Config) (h : c.Legal) :
    (chunkWidths c).sum = totalWidth c ∧ (chunkWidths c).length = chunkCount c ∧
    (∀ w ∈ chunkWidths c, 0 < w ∧ w % laneCount c = 0) ∧ 0 < chunkCount c := by
  obtain ⟨h1, h2, h3, h4, _⟩ := configuration_chunk_partition c h
  exact ⟨h1, h2, h3, h4⟩

theorem bChunk_length (c : Config) (h : c.Legal) : (bChunkWidths c).length = chunkCount c := by
  simp [bChunkWidths, (chunk_facts c h).2.1]

theorem bChunk_sum (c : Config) (h : c.Legal) : (bChunkWidths c).sum = bTotalWidth c := by
  obtain ⟨hs, _, hw, _⟩ := chunk_facts c h
  by_cases hr : 0 ≤ c.ratioBits
  · have hf : scaleB c = fun w => w * ratioUp c := by
      funext w
      exact scaleB_of_nonneg c hr w
    simp only [bChunkWidths, bTotalWidth, hf, sum_map_mul, hs]
  · have hr' : c.ratioBits < 0 := by omega
    have hf : scaleB c = fun w => w / laneCount c := by
      funext w
      exact scaleB_of_neg c hr' w
    simp only [bChunkWidths, bTotalWidth, hf]
    rw [sum_map_div _ _ (fun w hw' => (hw w hw').2), hs]

theorem aChunkWidth_mem (c : Config) (h : c.Legal) (k : Nat) (hk : k < chunkCount c) :
    aChunkWidth c k ∈ chunkWidths c := by
  have hl : k < (chunkWidths c).length := by rw [(chunk_facts c h).2.1]; exact hk
  simp only [aChunkWidth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
    Option.getD_some]
  exact List.getElem_mem hl

theorem aChunkWidth_pos (c : Config) (h : c.Legal) (k : Nat) (hk : k < chunkCount c) :
    0 < aChunkWidth c k ∧ aChunkWidth c k % laneCount c = 0 :=
  (chunk_facts c h).2.2.1 _ (aChunkWidth_mem c h k hk)

theorem bChunkWidth_scaled (c : Config) (k : Nat) : bChunkWidth c k = scaleB c (aChunkWidth c k) := by
  unfold bChunkWidth bChunkWidths aChunkWidth
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (chunkWidths c)[k]? <;> simp [scaleB]

theorem aChunk_offset_bound (c : Config) (h : c.Legal) (k : Nat) (hk : k < chunkCount c) :
    aChunkOffset c k + aChunkWidth c k ≤ totalWidth c := by
  have hl : k < (chunkWidths c).length := by rw [(chunk_facts c h).2.1]; exact hk
  have hd := drop_sum_eq (chunkWidths c) k hl
  have hle := drop_sum_le (chunkWidths c) k
  have hs := (chunk_facts c h).1
  unfold aChunkOffset aChunkWidth
  omega

theorem bChunk_offset_bound (c : Config) (h : c.Legal) (k : Nat) (hk : k < chunkCount c) :
    bChunkOffset c k + bChunkWidth c k ≤ bTotalWidth c := by
  have hl : k < (bChunkWidths c).length := by rw [bChunk_length c h]; exact hk
  have hd := drop_sum_eq (bChunkWidths c) k hl
  have hle := drop_sum_le (bChunkWidths c) k
  have hs := bChunk_sum c h
  unfold bChunkOffset bChunkWidth
  omega

/-- Tile widths of the two ports: with nonnegative ratio bits the B tile holds
`ratioUp` A words; with negative ratio bits the A tile holds `laneCount` B words. -/
theorem tile_width_relation (c : Config) (h : c.Legal) (k : Nat) (hk : k < chunkCount c) :
    (0 ≤ c.ratioBits → bChunkWidth c k = aChunkWidth c k * ratioUp c ∧
      bTotalWidth c = totalWidth c * ratioUp c) ∧
    (c.ratioBits < 0 → aChunkWidth c k = bChunkWidth c k * laneCount c ∧
      totalWidth c = bTotalWidth c * laneCount c) := by
  constructor
  · intro hr
    exact ⟨by rw [bChunkWidth_scaled, scaleB_of_nonneg c hr],
      by rw [bTotalWidth, scaleB_of_nonneg c hr]⟩
  · intro hr
    have hw := (aChunkWidth_pos c h k hk).2
    have ht := h.2.2.2.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · rw [bChunkWidth_scaled, scaleB_of_neg c hr, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hw)]
    · rw [bTotalWidth, scaleB_of_neg c hr, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ht)]

/-- Every A word bit lies in exactly one tile position, and `pack_a` puts that
word bit there (`unpack_a` reads it back). -/
theorem aLane_spec (c : Config) (h : c.Legal) (i : Nat) (hi : i < totalWidth c) :
    (aLaneOf c i).1 < chunkCount c ∧ (aLaneOf c i).2 < aChunkWidth c (aLaneOf c i).1 ∧
      aWordBit c (aLaneOf c i).1 (aLaneOf c i).2 = i := by
  obtain ⟨hs, hl, _, _⟩ := chunk_facts c h
  by_cases hp : permuteA c = true
  · have hr := permuteA_neg c hp
    have hL := laneCount_pos c
    have hWB : totalWidth c = bTotalWidth c * laneCount c := by
      have := (tile_width_relation c h 0 (chunk_facts c h).2.2.2).2 hr
      exact this.2
    have hBpos : 0 < bTotalWidth c := by
      rcases Nat.eq_zero_or_pos (bTotalWidth c) with h0 | h0
      · rw [h0] at hWB; omega
      · exact h0
    have hr' : i % bTotalWidth c < (bChunkWidths c).sum := by
      rw [bChunk_sum c h]; exact Nat.mod_lt _ hBpos
    obtain ⟨k1, k2, k3⟩ := locate_spec (bChunkWidths c) (i % bTotalWidth c) hr'
    simp only [aLaneOf, hp, ↓reduceIte]
    generalize hk : (locate (bChunkWidths c) (i % bTotalWidth c)).1 = k at k1 k2 k3
    generalize hq : (locate (bChunkWidths c) (i % bTotalWidth c)).2 = q0 at k1 k2 k3
    have hkc : k < chunkCount c := by rw [bChunk_length c h] at k1; exact k1
    have hwB : q0 < bChunkWidth c k := by simpa [bChunkWidth] using k2
    have hrel := ((tile_width_relation c h k hkc).2 hr).1
    have hlane : i / bTotalWidth c < laneCount c := by
      apply (Nat.div_lt_iff_lt_mul hBpos).2
      rw [Nat.mul_comm, ← hWB]; exact hi
    refine ⟨hkc, ?_, ?_⟩
    · rw [hrel]
      have : i / bTotalWidth c + 1 ≤ laneCount c := hlane
      calc i / bTotalWidth c * bChunkWidth c k + q0
          < i / bTotalWidth c * bChunkWidth c k + bChunkWidth c k := by omega
        _ = (i / bTotalWidth c + 1) * bChunkWidth c k := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ laneCount c * bChunkWidth c k := Nat.mul_le_mul_right _ this
        _ = bChunkWidth c k * laneCount c := Nat.mul_comm _ _
    · have hwpos : 0 < bChunkWidth c k := by omega
      simp only [aWordBit, hp, ↓reduceIte]
      have hd : (i / bTotalWidth c * bChunkWidth c k + q0) / bChunkWidth c k = i / bTotalWidth c := by
        rw [Nat.mul_comm, Nat.mul_add_div hwpos, Nat.div_eq_of_lt hwB, Nat.add_zero]
      have hm : (i / bTotalWidth c * bChunkWidth c k + q0) % bChunkWidth c k = q0 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hwB]
      rw [hd, hm]
      have := Nat.div_add_mod i (bTotalWidth c)
      have hoff : bChunkOffset c k + q0 = i % bTotalWidth c := by simpa [bChunkOffset] using k3
      rw [Nat.mul_comm (bTotalWidth c)] at this
      omega
  · have hp' : permuteA c = false := by simpa using hp
    have hi' : i < (chunkWidths c).sum := by rw [hs]; exact hi
    obtain ⟨k1, k2, k3⟩ := locate_spec (chunkWidths c) i hi'
    simp only [aLaneOf, hp', Bool.false_eq_true, ↓reduceIte, aWordBit]
    refine ⟨by rw [← hl]; exact k1, by simpa [aChunkWidth] using k2, by simpa [aChunkOffset] using k3⟩

/-- Every B word bit lies in exactly one tile position (`pack_b`/`unpack_b`). -/
theorem bLane_spec (c : Config) (h : c.Legal) (j : Nat) (hj : j < bTotalWidth c) :
    (bLaneOf c j).1 < chunkCount c ∧ (bLaneOf c j).2 < bChunkWidth c (bLaneOf c j).1 ∧
      bWordBit c (bLaneOf c j).1 (bLaneOf c j).2 = j := by
  obtain ⟨hs, hl, _, hc⟩ := chunk_facts c h
  by_cases hp : permuteB c = true
  · have hr := permuteB_pos c hp
    have hr0 : 0 ≤ c.ratioBits := by omega
    have hWB : bTotalWidth c = totalWidth c * ratioUp c :=
      ((tile_width_relation c h 0 hc).1 hr0).2
    have hApos : 0 < totalWidth c := h.2.2.2.2.2.2.1
    have hr' : j % totalWidth c < (chunkWidths c).sum := by rw [hs]; exact Nat.mod_lt _ hApos
    obtain ⟨k1, k2, k3⟩ := locate_spec (chunkWidths c) (j % totalWidth c) hr'
    simp only [bLaneOf, hp, ↓reduceIte]
    generalize hk : (locate (chunkWidths c) (j % totalWidth c)).1 = k at k1 k2 k3
    generalize hq : (locate (chunkWidths c) (j % totalWidth c)).2 = q0 at k1 k2 k3
    have hkc : k < chunkCount c := by rw [hl] at k1; exact k1
    have hwA : q0 < aChunkWidth c k := by simpa [aChunkWidth] using k2
    have hrel := ((tile_width_relation c h k hkc).1 hr0).1
    have hlane : j / totalWidth c < ratioUp c := by
      apply (Nat.div_lt_iff_lt_mul hApos).2
      rw [Nat.mul_comm, ← hWB]; exact hj
    refine ⟨hkc, ?_, ?_⟩
    · rw [hrel]
      have : j / totalWidth c + 1 ≤ ratioUp c := hlane
      calc j / totalWidth c * aChunkWidth c k + q0
          < j / totalWidth c * aChunkWidth c k + aChunkWidth c k := by omega
        _ = (j / totalWidth c + 1) * aChunkWidth c k := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ ratioUp c * aChunkWidth c k := Nat.mul_le_mul_right _ this
        _ = aChunkWidth c k * ratioUp c := Nat.mul_comm _ _
    · have hwpos : 0 < aChunkWidth c k := by omega
      simp only [bWordBit, hp, ↓reduceIte]
      have hd : (j / totalWidth c * aChunkWidth c k + q0) / aChunkWidth c k = j / totalWidth c := by
        rw [Nat.mul_comm, Nat.mul_add_div hwpos, Nat.div_eq_of_lt hwA, Nat.add_zero]
      have hm : (j / totalWidth c * aChunkWidth c k + q0) % aChunkWidth c k = q0 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hwA]
      rw [hd, hm]
      have := Nat.div_add_mod j (totalWidth c)
      have hoff : aChunkOffset c k + q0 = j % totalWidth c := by simpa [aChunkOffset] using k3
      rw [Nat.mul_comm (totalWidth c)] at this
      omega
  · have hp' : permuteB c = false := by simpa using hp
    have hj' : j < (bChunkWidths c).sum := by rw [bChunk_sum c h]; exact hj
    obtain ⟨k1, k2, k3⟩ := locate_spec (bChunkWidths c) j hj'
    simp only [bLaneOf, hp', Bool.false_eq_true, ↓reduceIte, bWordBit]
    refine ⟨by rw [bChunk_length c h] at k1; exact k1, by simpa [bChunkWidth] using k2,
      by simpa [bChunkOffset] using k3⟩

/-- Every B tile bit carries a B word bit (`pack_b` is onto the tile bits). -/
theorem bWordBit_lt (c : Config) (h : c.Legal) (k q : Nat) (hk : k < chunkCount c)
    (hq : q < bChunkWidth c k) : bWordBit c k q < bTotalWidth c := by
  by_cases hp : permuteB c = true
  · have hr := permuteB_pos c hp
    have hr0 : 0 ≤ c.ratioBits := by omega
    obtain ⟨hrel, hWB⟩ := (tile_width_relation c h k hk).1 hr0
    have hwpos := (aChunkWidth_pos c h k hk).1
    have hb := aChunk_offset_bound c h k hk
    simp only [bWordBit, hp, ↓reduceIte]
    have hlane : q / aChunkWidth c k < ratioUp c := by
      apply (Nat.div_lt_iff_lt_mul hwpos).2
      rw [Nat.mul_comm, ← hrel]; exact hq
    have hmod := Nat.mod_lt q hwpos
    have : q / aChunkWidth c k + 1 ≤ ratioUp c := hlane
    have h2 : (q / aChunkWidth c k + 1) * totalWidth c ≤ ratioUp c * totalWidth c :=
      Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at h2
    rw [hWB, Nat.mul_comm (totalWidth c)]
    omega
  · have hp' : permuteB c = false := by simpa using hp
    simp only [bWordBit, hp', Bool.false_eq_true, ↓reduceIte]
    have := bChunk_offset_bound c h k hk
    omega

theorem indexed_widths_reconstruct (widths : List Nat) :
    (List.range widths.length).map (fun i => (widths[i]?).getD 0) = widths := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [List.getElem?_eq_getElem hi']

/-- Lookup of a physical MSB-first field. A nonexistent field has width zero,
so its bit argument is uninhabited rather than silently selecting another bit. -/
def fieldAt {A : Type} : (widths : List Nat) → Fields A widths →
    (chunk : Nat) → Bits A ((widths[chunk]?).getD 0)
  | [], _, _ => fun bit => Fin.elim0 bit
  | _ :: _, fields, 0 => fields.1
  | _ :: widths, fields, chunk + 1 => fieldAt widths fields.2 chunk

/-- Public packed naturals are indexed from the most-significant bit here;
the physical RAM bit memory uses the opposite, least-significant-first order. -/
def natMsbBits (width word : Nat) : Bits Bool width :=
  fun bit => word.testBit (width - 1 - bit.val)

def natChunkFields : (widths : List Nat) → Nat → Fields Bool widths
  | [], _ => PUnit.unit
  | width :: widths, word =>
      (fun bit => word.testBit (widths.sum + width - 1 - bit.val),
        natChunkFields widths word)

/-- The generic bus_expand interpreter agrees with arithmetic bit slicing,
including a short leading chunk and arbitrary zero-width internal fields. -/
theorem splitFields_natMsb (widths : List Nat) (word : Nat) :
    splitFields widths (natMsbBits widths.sum word) = natChunkFields widths word := by
  induction widths with
  | nil => rfl
  | cons width widths ih =>
      change (highBits (natMsbBits (width + widths.sum) word),
        splitFields widths (lowBits (natMsbBits (width + widths.sum) word))) =
        (fun bit => word.testBit (widths.sum + width - 1 - bit.val), natChunkFields widths word)
      apply Prod.ext
      · funext bit
        simp only [highBits, natMsbBits]
        congr 1
        omega
      · have hl : lowBits (a := width) (b := widths.sum)
            (natMsbBits (width + widths.sum) word) = natMsbBits widths.sum word := by
          funext bit
          simp only [lowBits, natMsbBits]
          congr 1
          have hb := bit.isLt
          omega
        rw [hl, ih]

theorem fieldAt_natChunkFields (widths : List Nat) (word chunk : Nat)
    (bit : Fin ((widths[chunk]?).getD 0)) :
    fieldAt widths (natChunkFields widths word) chunk bit =
      word.testBit ((widths.drop (chunk + 1)).sum + (widths[chunk]?).getD 0 - 1 - bit.val) := by
  induction widths generalizing chunk with
  | nil => exact Fin.elim0 bit
  | cons width widths ih =>
      cases chunk with
      | zero => rfl
      | succ chunk => exact ih chunk bit

def reverseBitIndex {width : Nat} (bit : Fin width) : Fin width :=
  ⟨width - 1 - bit.val, by have hb := bit.isLt; omega⟩

/-- The runtime's little-endian bit address is exactly the corresponding
MSB-first field from the proved splitFields child, not an unrelated slice. -/
theorem splitFields_runtime_bit (widths : List Nat) (word chunk : Nat)
    (bit : Fin ((widths[chunk]?).getD 0)) :
    fieldAt widths (splitFields widths (natMsbBits widths.sum word)) chunk
        (reverseBitIndex bit) = word.testBit ((widths.drop (chunk + 1)).sum + bit.val) := by
  rw [splitFields_natMsb, fieldAt_natChunkFields]
  congr 1
  simp only [reverseBitIndex]
  have hb := bit.isLt
  omega

theorem chunk_offset_width_le (widths : List Nat) (chunk : Nat) :
    (widths.drop (chunk + 1)).sum + (widths[chunk]?).getD 0 ≤ widths.sum := by
  induction widths generalizing chunk with
  | nil => simp
  | cons width widths ih =>
      cases chunk with
      | zero => simp [Nat.add_comm]
      | succ chunk =>
          simp only [List.drop_succ_cons, List.getElem?_cons_succ, List.sum_cons]
          have hh := ih chunk
          omega

/-- No physical RAM input bit lies outside its declared public data word. -/
theorem ram_input_offsets_in_range (c : Config) (chunk : Nat)
    (bitA : Fin (aChunkWidth c chunk)) (bitB : Fin (bChunkWidth c chunk)) :
    aChunkOffset c chunk + bitA.val < totalWidth c ∧
    bChunkOffset c chunk + bitB.val < (bChunkWidths c).sum := by
  have ha := chunk_offset_width_le (chunkWidths c) chunk
  have hb := chunk_offset_width_le (bChunkWidths c) chunk
  have hs : (chunkWidths c).sum = totalWidth c := splitWidths_sum _ _
  change aChunkOffset c chunk + aChunkWidth c chunk ≤ (chunkWidths c).sum at ha
  change bChunkOffset c chunk + bChunkWidth c chunk ≤ (bChunkWidths c).sum at hb
  have hia := bitA.isLt
  have hib := bitB.isLt
  omega

/-- Executable independently delayed data pins are composed from the exact
bus_expand children. Each source cycle and each bit index is preserved. -/
theorem ram_input_data_splitFields {M : Type} (c : Config)
    (ha : permuteA c = false) (hb : permuteB c = false)
    (input : Nat → PublicInput M) (bank chunk time : Nat)
    (bitA : Fin (aChunkWidth c chunk)) (bitB : Fin (bChunkWidth c chunk)) :
    (ramPins c input bank chunk time).a.data bitA =
      fieldAt (chunkWidths c)
        (splitFields (chunkWidths c) (natMsbBits (chunkWidths c).sum
          (clockDelay 0 (aDataDelay c) (fun t => (input t).dina) time))) chunk
        (reverseBitIndex bitA) ∧
    (ramPins c input bank chunk time).b.data bitB =
      fieldAt (bChunkWidths c)
        (splitFields (bChunkWidths c) (natMsbBits (bChunkWidths c).sum
          (clockDelay 0 (bDataDelay c) (fun t => (input t).dinb) time))) chunk
        (reverseBitIndex bitB) := by
  constructor
  · simp only [ramPins, aWordBit, ha, Bool.false_eq_true, ↓reduceIte]
    exact (splitFields_runtime_bit (chunkWidths c) _ chunk bitA).symm
  · simp only [ramPins, bWordBit, hb, Bool.false_eq_true, ↓reduceIte]
    exact (splitFields_runtime_bit (bChunkWidths c) _ chunk bitB).symm

/-! ## Public word shape -/

/-- Collection succeeds only with all responses present. FilterMap therefore
keeps every tile in its original position, including collision responses. -/
theorem combineResponses_preserves_chunk_order (c : Config) (b : Nat)
    (f : Nat → Option ReadResponse) (o : ResponseOrigin) (ho : collectOrigin c b f = some o) :
    o.bank = b ∧ b < bankCount c ∧ o.tiles.length = chunkCount c ∧
      ∀ k < chunkCount c, o.tiles[k]? = f k := by
  simp only [collectOrigin] at ho
  split at ho
  · rename_i h
    cases ho
    have hall := h.2
    have he : ∀ rs : List (Option ReadResponse), rs.all Option.isSome = true →
        (rs.filterMap id).map some = rs := by
      intro rs
      induction rs with
      | nil => simp
      | cons a rs ih =>
        cases a with
        | none => simp
        | some a =>
          intro ha
          simp at ha
          simp [ih (List.all_eq_true.mpr ha)]
    have hx := he _ hall
    have hl := congrArg List.length hx
    simp only [List.length_map, List.length_range] at hl
    refine ⟨rfl, h.1, hl, ?_⟩
    intro k hk
    have hk' := congrArg (fun rs => rs[k]?) hx
    simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some] at hk'
    rw [List.getElem?_eq_getElem (by omega : k < ((List.range (chunkCount c)).map f |>.filterMap id).length),
      Option.map_some, Option.some.injEq] at hk'
    simpa only [List.getElem?_eq_getElem (show k < ((List.range (chunkCount c)).map f |>.filterMap id).length
      from by omega)] using hk'
  · cases ho

theorem combineResponses_shape (c : Config) (b : Nat)
    (f : Nat → Option ReadResponse) (o : ResponseOrigin) (ho : collectOrigin c b f = some o) :
    o.identities.length = chunkCount c ∧
    ∀ k < chunkCount c, o.identities[k]? = (f k).map ReadResponse.identity := by
  obtain ⟨_, _, hl, he⟩ := combineResponses_preserves_chunk_order c b f o ho
  exact ⟨by simp [ResponseOrigin.identities, hl],
    fun k hk => by simp [ResponseOrigin.identities, he k hk]⟩

theorem both_public_identity_counts {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (t : Nat) (a b : ResponseOrigin)
    (ha : responseOriginA c initial input t = some a)
    (hb : responseOriginB c initial input t = some b) :
    a.identities.length = chunkCount c ∧ b.identities.length = chunkCount c :=
  ⟨(combineResponses_shape c _ _ _ ha).1, (combineResponses_shape c _ _ _ hb).1⟩



theorem msbWord_length (width : Nat) (bits : Nat → Option Bool) :
    (msbWord width bits).length = width := by
  simp [msbWord]

theorem public_output_shape {M : Type} (c : Config) (miscZero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (time : Nat) :
    (∀ word, (execute c miscZero initial input time).a = some word →
      word.length = totalWidth c) ∧
    (∀ word, (execute c miscZero initial input time).b = some word →
      word.length = bTotalWidth c) := by
  constructor
  · intro word hw
    simp only [execute, Option.map_eq_some_iff] at hw
    obtain ⟨bus, _, rfl⟩ := hw
    exact msbWord_length _ _
  · intro word hw
    simp only [execute, Option.map_eq_some_iff] at hw
    obtain ⟨bus, _, rfl⟩ := hw
    exact msbWord_length _ _

/-- Raw integer interpretation of a completely known MSB-first public word.
The result is absent when any bit is unknown (a write collision). -/
def knownUnsigned : List (Option Bool) → Option Nat
  | [] => some 0
  | bit :: bits => do
      let value ← bit
      let lower ← knownUnsigned bits
      pure ((if value then 2 ^ bits.length else 0) + lower)

theorem knownUnsigned_bound (bits : List (Option Bool)) (value : Nat)
    (h : knownUnsigned bits = some value) : value < 2 ^ bits.length := by
  induction bits generalizing value with
  | nil =>
      have hv : value = 0 := by simpa [knownUnsigned] using h.symm
      simp [hv]
  | cons bit bits ih =>
      cases hb : bit with
      | none => simp [knownUnsigned, hb] at h
      | some b =>
          cases hr : knownUnsigned bits with
          | none => simp [knownUnsigned, hb, hr] at h
          | some lower =>
              have hv : (if b then 2 ^ bits.length else 0) + lower = value := by
                simpa [knownUnsigned, hb, hr] using h
              have hl := ih lower hr
              rw [← hv]
              simp only [List.length_cons, Nat.pow_succ]
              cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem public_known_values_in_range {M : Type} (c : Config) (miscZero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (time : Nat)
    (a b : List (Option Bool)) (valueA valueB : Nat)
    (ha : (execute c miscZero initial input time).a = some a)
    (hb : (execute c miscZero initial input time).b = some b)
    (hva : knownUnsigned a = some valueA) (hvb : knownUnsigned b = some valueB) :
    valueA < 2 ^ totalWidth c ∧ valueB < 2 ^ bTotalWidth c := by
  have hsa := (public_output_shape c miscZero initial input time).1 a ha
  have hsb := (public_output_shape c miscZero initial input time).2 b hb
  constructor
  · simpa [hsa] using knownUnsigned_bound a valueA hva
  · simpa [hsb] using knownUnsigned_bound b valueB hvb

theorem unknown_bit_not_coerced_to_zero (bits : List (Option Bool)) :
    knownUnsigned (none :: bits) = none := by
  simp [knownUnsigned]

end Casper.BusDualPortRam
