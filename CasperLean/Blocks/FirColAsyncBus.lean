import CasperLean.Blocks.FirColAsyncConfig

/-!
# Packed-port interpretation

Concatenation is MSB-first. `sliceOffsets` is explicit resolved vendor metadata:
the source fixes Slice width and upper-bit offset, but omits the Slice mode.
All bit extraction below is integer arithmetic, with signed decoding by exact
two's-complement wrap. Neither MATLAB nor a vendor default is an oracle.
-/

namespace CasperLean.FirColAsync

open CasperLean.FirTapAsync

def packDigits (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + base * packDigits base xs

def unpackDigits (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, bits => bits % base :: unpackDigits base n (bits / base)

def packBus (width : Nat) (fields : List Nat) : Nat :=
  packDigits (2 ^ width) fields.reverse

def unpackBus (width count bits : Nat) : List Nat :=
  (unpackDigits (2 ^ width) count bits).reverse

theorem unpackDigits_length (base count bits : Nat) :
    (unpackDigits base count bits).length = count := by
  induction count generalizing bits with
  | zero => rfl
  | succ n ih => simp [unpackDigits, ih]

theorem unpackDigits_packDigits (base : Nat) (hb : 0 < base) (xs : List Nat)
    (h : ∀ x ∈ xs, x < base) :
    unpackDigits base xs.length (packDigits base xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : x < base := h x (by simp)
      have ht : ∀ y ∈ xs, y < base := fun y hy => h y (by simp [hy])
      have hm : (x + base * packDigits base xs) % base = x := by
        simp [Nat.add_mod, Nat.mod_eq_of_lt hx]
      have hd : (x + base * packDigits base xs) / base = packDigits base xs := by
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, Nat.zero_add]
      simp only [packDigits, List.length_cons, unpackDigits, hm, hd]
      rw [ih ht]

theorem packed_bus_roundtrip (width : Nat) (fields : List Nat)
    (h : ∀ x ∈ fields, x < 2 ^ width) :
    unpackBus width fields.length (packBus width fields) = fields := by
  have hr : ∀ x ∈ fields.reverse, x < 2 ^ width := by
    intro x hx
    exact h x (by simpa using hx)
  have hb : 0 < 2 ^ width := Nat.pow_pos (by decide)
  unfold unpackBus packBus
  simpa only [List.length_reverse, List.reverse_reverse] using
    congrArg List.reverse (unpackDigits_packDigits _ hb fields.reverse hr)

theorem packDigits_bound (base : Nat) (_hb : 0 < base) (xs : List Nat)
    (h : ∀ x ∈ xs, x < base) : packDigits base xs < base ^ xs.length := by
  induction xs with
  | nil => simp [packDigits]
  | cons x xs ih =>
      have hx : x < base := h x (by simp)
      have hr := ih (fun y hy => h y (by simp [hy]))
      have hm := Nat.mul_le_mul_left base (Nat.succ_le_of_lt hr)
      simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hm
      change x + base * packDigits base xs < base ^ (xs.length + 1)
      rw [Nat.pow_succ, Nat.mul_comm (base ^ xs.length) base]
      omega

theorem packed_bus_width (width : Nat) (fields : List Nat)
    (h : ∀ x ∈ fields, x < 2 ^ width) :
    packBus width fields < 2 ^ (width * fields.length) := by
  have hr : ∀ x ∈ fields.reverse, x < 2 ^ width := by
    intro x hx
    exact h x (by simpa using hx)
  simpa only [packBus, List.length_reverse, Nat.pow_mul] using
    packDigits_bound (2 ^ width) (Nat.pow_pos (by decide)) fields.reverse hr

theorem unpackBus_length (width count bits : Nat) :
    (unpackBus width count bits).length = count := by
  simp [unpackBus, unpackDigits_length]

def rawField (width lowerBit packed : Nat) : Nat :=
  packed / 2 ^ lowerBit % 2 ^ width

theorem raw_field_exact (width lowerBit packed : Nat) :
    rawField width lowerBit packed = packed / 2 ^ lowerBit % 2 ^ width := rfl

def decodeField (format : WordFormat) (bits : Nat) : Fixed :=
  ⟨overflowCode .wrap format (bits : Int), format.point⟩

def encodeField (format : WordFormat) (value : Fixed) : Nat :=
  (value.code % format.modulus).toNat

theorem encodeField_width (format : WordFormat) (value : Fixed) :
    encodeField format value < 2 ^ format.width := by
  have hp := format.modulus_positive
  have hn : 0 ≤ value.code % format.modulus := Int.emod_nonneg _ (by omega)
  have hl := Int.emod_lt_of_pos value.code hp
  have hm : format.modulus = ((2 ^ format.width : Nat) : Int) := by
    simp [WordFormat.modulus, powerTwo]
  unfold encodeField
  rw [hm] at hn hl ⊢
  omega

theorem rawField_width (width lowerBit packed : Nat) :
    rawField width lowerBit packed < 2 ^ width := by
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem decodeField_format (format : WordFormat) (bits : Nat) :
    format.Contains (decodeField format bits).code ∧
    (decodeField format bits).point = format.point := by
  exact ⟨overflowCode_range .wrap format _, rfl⟩

structure ColumnInput where
  front : Nat → Pair
  back : Nat → Pair
  frontBus : Nat
  backBus : Nat

def inputPair (c : ColumnConfig) (x : ColumnInput) (back : Bool) (i : Nat) : Pair :=
  if c.busInput then
    let raw := if back then x.backBus else x.frontBus
    let offset := c.policies.sliceOffsets (2 * c.size) c.inputFormat.width
    ⟨decodeField c.inputFormat (rawField c.inputFormat.width (offset (2 * i)) raw),
     decodeField c.inputFormat (rawField c.inputFormat.width (offset (2 * i + 1)) raw)⟩
  else if back then x.back i else x.front i

def tapInput (c : ColumnConfig) (x : ColumnInput) (i : Nat) : Frame :=
  let front := inputPair c x false i
  let back := inputPair c x true (reverseLane c.size i)
  ⟨front.real, front.imag, back.real, back.imag⟩

def pairFields (pairs : List Pair) : List Fixed :=
  pairs.flatMap fun p => [p.real, p.imag]

def packedPairs (format : WordFormat) (pairs : List Pair) : Nat :=
  packBus format.width ((pairFields pairs).map (encodeField format))

theorem pairFields_length (pairs : List Pair) :
    (pairFields pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
      change (p.real :: p.imag :: pairFields ps).length = 2 * (ps.length + 1)
      simp only [List.length_cons]
      omega

theorem packedPairs_width (format : WordFormat) (pairs : List Pair) :
    packedPairs format pairs < 2 ^ (2 * pairs.length * format.width) := by
  have h := packed_bus_width format.width ((pairFields pairs).map (encodeField format))
    (by
      intro x hx
      obtain ⟨value, _, rfl⟩ := List.mem_map.mp hx
      exact encodeField_width format value)
  simpa only [packedPairs, List.length_map, pairFields_length,
    Nat.mul_comm format.width (2 * pairs.length)] using h

theorem scalar_input_routes (c : ColumnConfig) (x : ColumnInput) (i : Nat)
    (h : c.busInput = false) :
    tapInput c x i =
      ⟨(x.front i).real, (x.front i).imag,
       (x.back (reverseLane c.size i)).real, (x.back (reverseLane c.size i)).imag⟩ := by
  simp [tapInput, inputPair, h]

theorem bus_input_has_declared_format (c : ColumnConfig) (x : ColumnInput)
    (back : Bool) (i : Nat) (h : c.busInput = true) :
    c.inputFormat.Contains (inputPair c x back i).real.code ∧
    c.inputFormat.Contains (inputPair c x back i).imag.code ∧
    (inputPair c x back i).real.point = c.inputFormat.point ∧
    (inputPair c x back i).imag.point = c.inputFormat.point := by
  simp only [inputPair, h, ↓reduceIte]
  exact ⟨(decodeField_format _ _).1, (decodeField_format _ _).1, rfl, rfl⟩

theorem bus_slices_preserve_pair_order (c : ColumnConfig) (x : ColumnInput)
    (back : Bool) (i : Nat) (h : c.busInput = true) :
    inputPair c x back i =
      ⟨decodeField c.inputFormat
        (rawField c.inputFormat.width
          (c.policies.sliceOffsets (2 * c.size) c.inputFormat.width (2 * i))
          (if back then x.backBus else x.frontBus)),
       decodeField c.inputFormat
        (rawField c.inputFormat.width
          (c.policies.sliceOffsets (2 * c.size) c.inputFormat.width (2 * i + 1))
          (if back then x.backBus else x.frontBus))⟩ := by
  simp [inputPair, h]

/-- The MSB-first interpretation directly in terms of the packed integer. -/
theorem msb_lane_unpacking (c : ColumnConfig) (x : ColumnInput) (back : Bool) (i : Nat)
    (hi : i < c.size) (bus : c.busInput = true)
    (layout : c.policies.sliceOffsets = msbSliceOffset) :
    let w := c.inputFormat.width
    let bits := if back then x.backBus else x.frontBus
    let j := c.size - 1 - i
    inputPair c x back i =
      ⟨decodeField c.inputFormat (bits / 2 ^ ((2 * j + 1) * w) % 2 ^ w),
       decodeField c.inputFormat (bits / 2 ^ (2 * j * w) % 2 ^ w)⟩ := by
  obtain ⟨hr, him⟩ := msb_pair_offsets c.size c.inputFormat.width i hi
  change c.policies.sliceOffsets = exactColumnPolicies.sliceOffsets at layout
  rw [bus_slices_preserve_pair_order c x back i bus, layout, hr, him, raw_field_exact, raw_field_exact]

end CasperLean.FirColAsync
