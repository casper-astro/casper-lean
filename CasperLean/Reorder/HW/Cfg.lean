/-
  Block parameters and the input-side blocks shared by every drawing of `reorder_init.m`.
-/
import CasperLean.Reorder.HW.Prims

namespace Reorder
namespace HW

/-- One instance of the `reorder` block, with its stimulus.
  * `N = length(map) = 2^map_bits` (the generator errors otherwise, line 134);
  * `ni` = `n_inputs` lanes of type `β` (`din0..`, `dout0..`), `rep = rep_latency`
    (`log2(n_inputs)`, line 140; the theorems hold for any `rep`);
  * `ml, bl, fl` = `map_latency`, `bram_latency`, `fanout_latency`;
  * `nbits0` = (`n_bits == 0`): Single Port RAM (true) or `bus_single_port_ram` (false);
  * `z` = the power-up value of the data registers;
  * `cr t old` = what `current_map` port B returns in a cycle `t` in which port A writes the
    same address (cross-port collision); UG573 READ_FIRST gives `old`.  Kept arbitrary.
  * `inp t` = ports `sync`, `en`, `din0..din(ni-1)` in cycle `t`;
  * `cm0` = power-up contents of `current_map`. `reorder_init.m` passes `init_vector
    [0:2^map_bits-1]'` (line 449), but `bus_dual_port_ram` converts it with
    `doubles2unsigned`, which quantises to a *signed* `map_bits`-bit range and saturates, so
    the generated contents are `genCm0` = `min(i, 2^(map_bits-1)-1)` (checked in the c1 and
    o3n4 netlists).  Kept arbitrary;
  * `ram0` = power-up contents of the data RAMs (`buf<l>`, and the two banks of `dbl_buffer`),
    the same in every lane: zeros for `bus_single_port_ram` (`n_bits > 0`, line 348), the
    Single Port RAM default `round(sin(pi*(0:15)/16))` (then zeros) for `n_bits = 0`.  Kept
    arbitrary.  (The order-1 `delay_bram_en_plus` RAM powers up to `z`.) -/
structure Cfg (N ni : ℕ) (β : Type) where
  v      : Variant
  map    : Fin N → Fin N
  ml     : ℕ
  bl     : ℕ
  fl     : ℕ
  rep    : ℕ
  nbits0 : Bool
  z      : β
  cr     : ℕ → Fin N → Fin N
  inp    : ℕ → Inp (Fin ni → β)
  cm0    : Fin N → Fin N
  ram0   : Fin N → β

/-- The `current_map` power-up contents the generator actually produces (see `Cfg.cm0`). -/
def genCm0 (N : ℕ) [NeZero N] (i : Fin N) : Fin N :=
  ⟨min i.val (N / 2 - 1), lt_of_le_of_lt (Nat.min_le_left _ _) i.isLt⟩

namespace Cfg

variable {N ni : ℕ} {β : Type} [NeZero N] (c : Cfg N ni β)

def en (t : ℕ) : Bool := (c.inp t).en
def sync (t : ℕ) : Bool := (c.inp t).sync
def din (l : Fin ni) (t : ℕ) : β := (c.inp t).din l

/-- The buffer RAM `buf<l>` as drawn (lines 330-358): latency `bram_latency+fanout_latency`
  (n_bits = 0) or fanout registers + BRAM (n_bits > 0); both are `spram (bl+fl)`. -/
def bufRam (we : ℕ → Bool) (addr : ℕ → Fin N) (d : ℕ → β) : ℕ → β :=
  if c.nbits0 then spram (c.bl + c.fl) c.z c.ram0 we addr d
  else spram c.bl c.z c.ram0 (dly c.fl false we) (dly c.fl 0 addr) (dly c.fl c.z d)

theorem bufRam_eq (we : ℕ → Bool) (addr : ℕ → Fin N) (d : ℕ → β) (s : ℕ)
    (hs : c.bl + c.fl ≤ s) :
    c.bufRam we addr d s = spram (c.bl + c.fl) c.z c.ram0 we addr d s := by
  unfold bufRam; split_ifs
  · rfl
  · exact spram_fan _ _ _ _ _ _ _ _ _ hs

/-! ### Control (orders > 1): `Counter` low bits and `sync_seen`. -/
def cnt (t : ℕ) : Fin N := (ctl (N := N) c.v c.inp t).1
def seen (t : ℕ) : Bool := (ctl (N := N) c.v c.inp t).2
/-- `Counter/1` (rst) and `dsync/1`: `address_sync` (patched) or `sync` (stock). -/
def asy (t : ℕ) : Bool := addrSync c.v (c.seen t) (c.cnt t) (c.inp t)

theorem cnt_zero : c.cnt 0 = 0 := rfl
theorem seen_zero : c.seen 0 = false := rfl
theorem cnt_succ (t : ℕ) : c.cnt (t + 1) = cntNext (c.asy t) (c.en t) (c.cnt t) := rfl
theorem seen_succ (t : ℕ) : c.seen (t + 1) = (c.seen t || c.sync t) := rfl

end Cfg
end HW
end Reorder
