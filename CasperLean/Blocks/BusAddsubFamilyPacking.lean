import Std
import Lean.Elab.Tactic.Omega

/-!
MSB-first bus packing for the bus_addsub family.

The first width describes the highest field. Each field is independently masked,
missing list values supply zero, and surplus list values are ignored. `unpack`
reads the low `width widths` bits. Zero-bit fields remain explicit zero entries.
These operations model the represented Slice/Reinterpret/Concat children; their
source correspondence and vendor implementation boundaries are documented in
the family contract.
-/
namespace Casper.BusAddsubFamily.Packing

def width : List Nat → Nat
  | [] => 0
  | w :: ws => w + width ws

def pack : List Nat → List Nat → Nat
  | [], _ => 0
  | w :: ws, xs => (xs.headD 0 % 2 ^ w) * 2 ^ width ws + pack ws xs.tail

def unpack : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, bus => (bus / 2 ^ width ws % 2 ^ w) :: unpack ws (bus % 2 ^ width ws)

def slice (widths : List Nat) (bus index : Nat) : Nat :=
  (unpack widths bus).getD index 0

/-- Independent per-position payload normalization, including padding/truncation. -/
def canonicalize : List Nat → List Nat → List Nat
  | [], _ => []
  | w :: ws, xs => (xs.headD 0 % 2 ^ w) :: canonicalize ws xs.tail

/-- Exact shape and a field-wise word bound, independent of pack and unpack. -/
def Canonical : List Nat → List Nat → Prop
  | [], [] => True
  | w :: ws, x :: xs => x < 2 ^ w ∧ Canonical ws xs
  | _, _ => False

/-- All-or-nothing lane collection: a flag/absence at any lane propagates None. -/
def collect : List (Option Nat) → Option (List Nat)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (collect xs).map (x :: ·)

@[simp] theorem width_nil : width [] = 0 := rfl
@[simp] theorem width_cons (w : Nat) (ws : List Nat) : width (w :: ws) = w + width ws := rfl
@[simp] theorem pack_nil (xs : List Nat) : pack [] xs = 0 := rfl
@[simp] theorem unpack_nil (bus : Nat) : unpack [] bus = [] := rfl

/-- Concatenating width lists adds their exact total bit counts. -/
theorem width_append (as bs : List Nat) : width (as ++ bs) = width as + width bs := by
  induction as with
  | nil => simp [width]
  | cons w ws ih => simp [width, ih, Nat.add_assoc]

private theorem radix_positive (w : Nat) : 0 < 2 ^ w := Nat.pow_pos (by decide)

private theorem radix_pair_bound {a b high low : Nat}
    (hh : high < a) (hl : low < b) : high * b + low < a * b := by
  have hm := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hh)
  simp only [Nat.succ_mul] at hm
  omega

/-- Every encoded bus fits its exact total width, even for missing, oversized or
surplus input values. No canonical-input hypothesis is needed. -/
theorem pack_bound (ws xs : List Nat) : pack ws xs < 2 ^ width ws := by
  induction ws generalizing xs with
  | nil => simp [pack, width]
  | cons w ws ih =>
      change (xs.headD 0 % 2 ^ w) * 2 ^ width ws + pack ws xs.tail < 2 ^ (w + width ws)
      rw [Nat.pow_add]
      exact radix_pair_bound (Nat.mod_lt _ (radix_positive w)) (ih xs.tail)

/-- The suffix occupies precisely the low bits below the first field. -/
theorem pack_tail_mod (w : Nat) (ws xs : List Nat) :
    pack (w :: ws) xs % 2 ^ width ws = pack ws xs.tail := by
  simp only [pack, Nat.mul_add_mod_self_right]
  exact Nat.mod_eq_of_lt (pack_bound ws xs.tail)

/-- The first field is at the high end of the packed word. -/
theorem pack_head_div (w : Nat) (ws xs : List Nat) :
    pack (w :: ws) xs / 2 ^ width ws = xs.headD 0 % 2 ^ w := by
  change ((xs.headD 0 % 2 ^ w) * 2 ^ width ws + pack ws xs.tail) / 2 ^ width ws = _
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (radix_positive (width ws)),
    Nat.div_eq_of_lt (pack_bound ws xs.tail), Nat.zero_add]

@[simp] theorem unpack_length (ws : List Nat) (bus : Nat) :
    (unpack ws bus).length = ws.length := by
  induction ws generalizing bus with
  | nil => rfl
  | cons w ws ih => simp [unpack, ih]

@[simp] theorem canonicalize_length (ws xs : List Nat) :
    (canonicalize ws xs).length = ws.length := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih => simp [canonicalize, ih]

/-- Exact arbitrary-input roundtrip: each output position is its corresponding
input modulo that field's radix, with the documented zero padding. -/
theorem unpack_pack (ws xs : List Nat) :
    unpack ws (pack ws xs) = canonicalize ws xs := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih =>
      simp only [unpack, pack_head_div, pack_tail_mod, Nat.mod_mod, canonicalize, ih]

theorem canonicalize_canonical (ws xs : List Nat) :
    Canonical ws (canonicalize ws xs) := by
  induction ws generalizing xs with
  | nil => trivial
  | cons w ws ih => exact ⟨Nat.mod_lt _ (radix_positive w), ih xs.tail⟩

theorem unpack_canonical (ws : List Nat) (bus : Nat) : Canonical ws (unpack ws bus) := by
  induction ws generalizing bus with
  | nil => trivial
  | cons w ws ih =>
      exact ⟨Nat.mod_lt _ (radix_positive w), ih (bus % 2 ^ width ws)⟩

theorem canonicalize_eq (ws xs : List Nat) (h : Canonical ws xs) :
    canonicalize ws xs = xs := by
  induction ws generalizing xs with
  | nil => cases xs <;> simp_all [Canonical, canonicalize]
  | cons w ws ih =>
      cases xs with
      | nil => cases h
      | cons x xs =>
          rcases h with ⟨hx, hxs⟩
          simp [canonicalize, Nat.mod_eq_of_lt hx, ih xs hxs]

/-- In particular, exactly shaped canonical fields are recovered without loss. -/
theorem unpack_pack_canonical (ws xs : List Nat) (h : Canonical ws xs) :
    unpack ws (pack ws xs) = xs := by
  rw [unpack_pack, canonicalize_eq ws xs h]

private theorem split_mod (a b n : Nat) (ha : 0 < a) (hb : 0 < b) :
    (n / b % a) * b + n % b = n % (a * b) := by
  have hbound := radix_pair_bound (Nat.mod_lt (n / b) ha) (Nat.mod_lt n hb)
  have hm : (n / b * b) % (a * b) = ((n / b % a) * b) % (a * b) := by
    rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]
  calc
    (n / b % a) * b + n % b = ((n / b % a) * b + n % b) % (a * b) :=
      (Nat.mod_eq_of_lt hbound).symm
    _ = (n / b * b + n % b) % (a * b) :=
      (Nat.add_mod_eq_add_mod_right (n % b) hm).symm
    _ = n % (a * b) := by rw [Nat.div_add_mod']

/-- Unpacking and repacking preserves exactly the represented low bus width. -/
theorem pack_unpack (ws : List Nat) (bus : Nat) :
    pack ws (unpack ws bus) = bus % 2 ^ width ws := by
  induction ws generalizing bus with
  | nil => simp [pack, width, Nat.mod_one]
  | cons w ws ih =>
      simp only [unpack, pack, List.headD_cons, List.tail_cons, Nat.mod_mod, ih, width]
      rw [Nat.pow_add]
      exact split_mod (2 ^ w) (2 ^ width ws) bus (radix_positive w) (radix_positive (width ws))

/-- A canonical input bus is unchanged by a complete Slice/Concat roundtrip. -/
theorem pack_unpack_of_bound (ws : List Nat) (bus : Nat) (h : bus < 2 ^ width ws) :
    pack ws (unpack ws bus) = bus := by
  rw [pack_unpack, Nat.mod_eq_of_lt h]

/-- Normalizing fields does not change their encoded bus. -/
theorem pack_canonicalize (ws xs : List Nat) :
    pack ws (canonicalize ws xs) = pack ws xs := by
  rw [← unpack_pack, pack_unpack, Nat.mod_eq_of_lt (pack_bound ws xs)]

/-- Two field groups concatenate high group first. The length premise only fixes
where the input-list split lies; payloads need not already fit their widths. -/
theorem pack_append (as bs xs ys : List Nat) (h : xs.length = as.length) :
    pack (as ++ bs) (xs ++ ys) = pack as xs * 2 ^ width bs + pack bs ys := by
  induction as generalizing xs with
  | nil =>
      have hx : xs = [] := List.length_eq_zero_iff.mp h
      subst xs
      simp [pack]
  | cons w ws ih =>
      cases xs with
      | nil => simp at h
      | cons x xs =>
          have hxs : xs.length = ws.length := by simpa using h
          simp [pack, width_append, ih xs hxs, Nat.pow_add, Nat.add_mul,
            Nat.mul_assoc, Nat.add_assoc]

/-- Field i is exactly the corresponding normalized payload, including for
noncanonical words and missing input positions. -/
theorem slice_pack (ws xs : List Nat) (i : Nat) :
    slice ws (pack ws xs) i = (canonicalize ws xs).getD i 0 := by
  simp [slice, unpack_pack]

theorem slice_pack_canonical (ws xs : List Nat) (i : Nat) (h : Canonical ws xs) :
    slice ws (pack ws xs) i = xs.getD i 0 := by
  rw [slice_pack, canonicalize_eq ws xs h]

theorem slice_bound (ws : List Nat) (bus i : Nat) (h : i < ws.length) :
    slice ws bus i < 2 ^ ws.getD i 0 := by
  induction ws generalizing bus i with
  | nil => simp at h
  | cons w ws ih =>
      cases i with
      | zero => simpa [slice, unpack] using Nat.mod_lt (bus / 2 ^ width ws) (radix_positive w)
      | succ i =>
          have hi : i < ws.length := by simpa using h
          simpa [slice, unpack] using ih (bus % 2 ^ width ws) i hi

theorem slice_out_of_range (ws : List Nat) (bus i : Nat) (h : ws.length ≤ i) :
    slice ws bus i = 0 := by
  have hn : (unpack ws bus)[i]? = none := List.getElem?_eq_none (by simpa using h)
  simp [slice, hn]

@[simp] theorem pack_single (w x : Nat) : pack [w] [x] = x % 2 ^ w := by
  simp [pack, width]

@[simp] theorem unpack_single (w bus : Nat) : unpack [w] bus = [bus % 2 ^ w] := by
  simp [unpack, width]

@[simp] theorem zero_width_head (ws xs : List Nat) :
    pack (0 :: ws) xs = pack ws xs.tail := by simp [pack, Nat.mod_one]

@[simp] theorem zero_width_unpacked (ws : List Nat) (bus : Nat) :
    (unpack (0 :: ws) bus).headD 1 = 0 := by simp [unpack, Nat.mod_one]

/-- Empty payload lists contribute only zero bits, for every width profile. -/
theorem pack_missing (ws : List Nat) : pack ws [] = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [pack, ih]

/-- A short packed example distinguishes MSB-first ordering from a reversal. -/
theorem msb_first_witness : pack [2, 3] [1, 6] = 14 ∧ unpack [2, 3] 14 = [1, 6] := by decide

@[simp] theorem collect_nil : collect [] = some [] := rfl

theorem collect_map_some (xs : List Nat) : collect (xs.map some) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collect, ih]

/-- None is produced exactly when a lane is absent/flagged, with no hidden gate. -/
theorem collect_none_iff (xs : List (Option Nat)) : collect xs = none ↔ none ∈ xs := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
      cases x with
      | none => simp [collect]
      | some x =>
          cases hc : collect xs with
          | none =>
              have hm := ih.mp hc
              simp [collect, hc, hm]
          | some ys =>
              have hn : ¬ none ∈ xs := by
                intro hm
                have hh := ih.mpr hm
                rw [hc] at hh
                cases hh
              simp [collect, hc, hn]

/-- Successful collection preserves the exact lane sequence, including equal
payloads and repeated values. -/
theorem collect_some_map (xs : List (Option Nat)) (ys : List Nat)
    (h : collect xs = some ys) : ys.map some = xs := by
  induction xs generalizing ys with
  | nil =>
      have hy : ys = [] := by simpa [collect] using h.symm
      subst ys
      rfl
  | cons x xs ih =>
      cases x with
      | none => simp [collect] at h
      | some x =>
          cases hc : collect xs with
          | none => simp [collect, hc] at h
          | some zs =>
              have hy : x :: zs = ys := by simpa [collect, hc] using h
              subst ys
              simp only [List.map_cons]
              rw [ih zs hc]

theorem collect_some_iff (xs : List (Option Nat)) (ys : List Nat) :
    collect xs = some ys ↔ ys.map some = xs := by
  constructor
  · exact collect_some_map xs ys
  · intro h
    rw [← h]
    exact collect_map_some ys

theorem collect_length (xs : List (Option Nat)) (ys : List Nat)
    (h : collect xs = some ys) : ys.length = xs.length := by
  have he := congrArg List.length (collect_some_map xs ys h)
  simpa using he

/-- The positional normalization formula holds at every index. Out-of-range
widths read as zero, making the right side modulo one and therefore zero. -/
theorem canonicalize_getD (ws xs : List Nat) (i : Nat) :
    (canonicalize ws xs).getD i 0 = xs.getD i 0 % 2 ^ ws.getD i 0 := by
  induction ws generalizing xs i with
  | nil => simp [canonicalize, Nat.mod_one]
  | cons w ws ih =>
      cases i with
      | zero => cases xs <;> rfl
      | succ i =>
          cases xs with
          | nil => simpa [canonicalize] using ih [] i
          | cons x xs => simpa [canonicalize] using ih xs i

/-- A source lane's index is preserved exactly; packing cannot hide a wrong
field behind an equal aggregate length. No canonical-input premise is needed. -/
theorem slice_pack_field (ws xs : List Nat) (i : Nat) :
    slice ws (pack ws xs) i = xs.getD i 0 % 2 ^ ws.getD i 0 := by
  rw [slice_pack, canonicalize_getD]

/-- Canonical payload lists have a unique encoded bus for their width profile.
Together with slice_pack_field this rules out field loss and silent permutation. -/
theorem pack_injective_canonical (ws xs ys : List Nat)
    (hx : Canonical ws xs) (hy : Canonical ws ys) :
    pack ws xs = pack ws ys ↔ xs = ys := by
  constructor
  · intro h
    calc
      xs = unpack ws (pack ws xs) := (unpack_pack_canonical ws xs hx).symm
      _ = unpack ws (pack ws ys) := congrArg (unpack ws) h
      _ = ys := unpack_pack_canonical ws ys hy
  · intro h
    subst ys
    rfl

/-- The represented bank of per-lane zero-initialized registers packs to the
all-zero bus, for arbitrary heterogeneous widths and any number of lanes. -/
theorem pack_replicate_zero (ws : List Nat) :
    pack ws (List.replicate ws.length 0) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [pack, List.replicate_succ, ih]

/-- Initialization contains present zero words, rather than absent lane results. -/
theorem collect_replicate_zero (n : Nat) :
    collect (List.replicate n (some 0)) = some (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, collect, ih]

end Casper.BusAddsubFamily.Packing
