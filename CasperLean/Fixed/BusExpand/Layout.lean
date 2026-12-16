import CasperLean.Fixed.BusExpand.Validation

namespace Casper.Fixed.BusExpand

/-- The block number descends in original field order. Rank counts retained
fields only and starts at one. The bit cursor advances on every iteration. -/
structure Slot where
  lane : Lane
  block : Nat
  rank : Nat
  offset : Nat
  deriving DecidableEq

def layoutFrom (acc port : Nat) : List Lane → List Slot
  | [] => []
  | l::ls =>
    if l.kept then
      ⟨l,ls.length+1,port,acc⟩ :: layoutFrom (acc + l.width) (port+1) ls
    else layoutFrom (acc + l.width) port ls

def layout (ls : List Lane) := layoutFrom 0 1 ls
def retained (ls : List Lane) := (ls.filter Lane.kept).length

theorem layout_lanes (ls : List Lane) (a p : Nat) :
    (layoutFrom a p ls).map Slot.lane = ls.filter Lane.kept := by
  induction ls generalizing a p with
  | nil => rfl
  | cons l ls ih => cases h : l.kept <;> simp [layoutFrom, h, ih]

theorem layout_size (ls : List Lane) : (layout ls).length = retained ls := by
  rw [retained, ← layout_lanes ls 0 1, List.length_map]
  rfl

theorem slot_at (pre post : List Lane) (l : Lane) (h : l.kept = true) (a p : Nat) :
    (layoutFrom a p (pre ++ l::post))[retained pre]? =
      some ⟨l,post.length+1,p + retained pre,a + total pre⟩ := by
  induction pre generalizing a p with
  | nil => simp [layoutFrom, retained, total, h]
  | cons x xs ih =>
    cases hx : x.kept <;> simp [layoutFrom, hx, retained] at ih ⊢
    · simpa only [Nat.add_assoc] using ih (a + x.width) p
    · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (a + x.width) (p+1)

/-- Contract for every split, including a kept field after any number of gaps. -/
theorem original_position (pre post : List Lane) (l : Lane) (h : l.kept = true) :
    (layout (pre ++ l::post))[retained pre]? =
      some ⟨l,post.length+1,retained pre+1,total pre⟩ := by
  simpa [layout, Nat.add_comm] using slot_at pre post l h 0 1

theorem interval_bound (pre post : List Lane) (l : Lane)
    (h : Legal (pre ++ l::post)) :
    total pre + l.width ≤ total (pre ++ l::post) ∧ total pre + l.width ≤ maxBits := by
  have ht := h.2
  rw [total_append, total_cons] at ht ⊢
  omega

theorem slots_bounded (ls : List Lane) (a p : Nat) (x : Slot)
    (hx : x ∈ layoutFrom a p ls) :
    x.lane ∈ ls ∧ x.lane.kept = true ∧ x.offset + x.lane.width ≤ a + total ls ∧
    1 ≤ x.block ∧ x.block ≤ ls.length := by
  induction ls generalizing a p with
  | nil => contradiction
  | cons l ls ih =>
    rw [layoutFrom] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl|ht
      · exact ⟨by simp, by assumption, by simp [← Nat.add_assoc], by simp, by simp⟩
      · obtain ⟨hm,hk,hw,hi,hb⟩ := ih _ _ ht
        exact ⟨List.mem_cons_of_mem _ hm,hk,by rw [total_cons]; omega,hi,by simp; omega⟩
    · obtain ⟨hm,hk,hw,hi,hb⟩ := ih _ _ hx
      exact ⟨List.mem_cons_of_mem _ hm,hk,by rw [total_cons]; omega,hi,by simp; omega⟩

def nbits (w : Nat) := (UInt64.ofNat w).toNat
def bit1 (off : Nat) := (-(Int64.ofNat (UInt64.ofNat off).toNat)).toInt

theorem uint_exact (n : Nat) (hn : n ≤ maxBits) : nbits n = n := by
  unfold maxBits at hn
  exact UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (by omega))

theorem signed_exact (o : Nat) (h : o ≤ maxBits) : bit1 o = -(o : Int) := by
  change (-(Int64.ofNat (nbits o))).toInt = _
  rw [uint_exact o h, Int64.toInt_neg, Int64.toInt_ofNat']
  unfold maxBits at h
  rw [Int.bmod_eq_of_le (m := Int64.size) (n := (o : Int)) (by unfold Int64.size; omega)
    (by unfold Int64.size; omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem slice_arguments (ls : List Lane) (h : Legal ls) (x : Slot) (hx : x ∈ layout ls) :
    nbits x.lane.width = x.lane.width ∧ bit1 x.offset = -(x.offset : Int) ∧
    toString (nbits x.lane.width) = toString x.lane.width ∧
    toString (bit1 x.offset) = toString (-(x.offset : Int)) := by
  have hb := (slots_bounded ls 0 1 x hx).2.2.1
  have ht := h.2
  rw [uint_exact _ (by omega), signed_exact _ (by omega)]
  simp

theorem unsigned_accumulator (a w : Nat) (h : a + w ≤ maxBits) :
    (UInt64.ofNat a + UInt64.ofNat w).toNat = a + w := by
  have ha := uint_exact a (by omega)
  have hw := uint_exact w (by omega)
  unfold nbits at ha hw
  rw [UInt64.toNat_add, ha, hw]
  unfold maxBits at h
  exact Nat.mod_eq_of_lt (by omega)

end Casper.Fixed.BusExpand
