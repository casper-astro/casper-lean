/-
  L4: algorithm-level model of CASPER `reorder` (mlib_devel reorder_init.m).

  Abstraction: one cycle of the model = one clock cycle at the block input.
  All pipeline delays (pre_delay, map_latency, bram_latency, fanout, mux) are
  removed; the data RAM is read at an address and written at the same address
  in the same step (Single Port RAM, write_mode 'Read Before Write').  The
  output of an enabled cycle is reported in that cycle; the hardware reports it
  D cycles later on `valid`/`dout` (C3.2).  See CORRESPONDENCE.md.
-/
import CasperLean.Mathlib

namespace Reorder

/-- Per-cycle block inputs: ports `sync` (1), `en` (2), `din0` (3). -/
structure Inp (α : Type) where
  sync : Bool
  en   : Bool
  din  : α

variable {N : ℕ} {α : Type}

/-! ## Counter (xbsIndex Counter, Free Running, en=on, rst=on; rst wins over en) -/

/-- Increment modulo `N` (the low `map_bits` bits of the counter). -/
def incr [NeZero N] (c : Fin N) : Fin N :=
  if h : c.val + 1 < N then ⟨c.val + 1, h⟩ else 0

/-- Next counter value: synchronous reset to 0 has priority over enable. -/
def cntNext [NeZero N] (rst en : Bool) (c : Fin N) : Fin N :=
  if rst then 0 else if en then incr c else c

/-! ## The sync filter (patched reorder_init.m lines 213-274) -/

/-- `address_sync = sync & (~sync_seen | (en ? cnt_low != N-1 : (cnt_low != 0 & cnt_low != N-1)))`.
  `cnt` is `sync_address` = `Counter[map_bits-1:0]` in the same cycle. -/
def patchedFilter (seen : Bool) (cnt : Fin N) (i : Inp α) : Bool :=
  i.sync && (!seen ||
    (if i.en then decide (cnt.val ≠ N - 1)
     else (decide (cnt.val ≠ 0) && decide (cnt.val ≠ N - 1))))

/-- The two generator variants. -/
inductive Variant
  | stock    -- Counter/1 and dsync/1 are driven by `sync`
  | patched  -- Counter/1 and dsync/1 are driven by `address_sync`
  deriving DecidableEq

/-- The net driving `Counter/1` (rst) and `dsync/1`. -/
def addrSync (v : Variant) (seen : Bool) (cnt : Fin N) (i : Inp α) : Bool :=
  match v with
  | .stock => i.sync
  | .patched => patchedFilter seen cnt i

/-! ## In-place path (order > 2, double_buffer = 0)

  State: `Counter` (map_bits bits), `map_src` register, `current_map` RAM,
  data RAM `buf0`, and `sync_seen` (patched only; the stock variant ignores it). -/
structure IP (N : ℕ) (α : Type) where
  cnt  : Fin N           -- Counter
  src  : Bool            -- map_src
  cm   : Fin N → Fin N   -- current_map (port A written, port B read)
  ram  : Fin N → α       -- buf0 (Single Port RAM, read before write)
  seen : Bool            -- sync_seen

namespace IP

/-- `map_mux`: sel = dmap_src; d0 = daddr1 (the counter), d1 = current_map port B. -/
def addr (s : IP N α) (j : Fin N) : Fin N := if s.src then s.cm j else j

/-- Output reported for this cycle (`valid`, `dout0` after the fixed latency). -/
def out (s : IP N α) (i : Inp α) : Option α :=
  if i.en then some (s.ram (s.addr s.cnt)) else none

/-- One clock cycle.
  * rst = address_sync (patched) or sync (stock);
  * data RAM read before write at `a = map_mux` (dout = old word);
  * current_map port A: addr = daddr1 (= cnt), din = dnew_map = map_mod(map_mux) = map a,
    we = den (= en);
  * map_src: rst = dsync (wins), en = din = falling edge of the counter msb,
    which (rst aside) happens exactly when an enabled cycle wraps N-1 -> 0;
  * sync_seen' = sync_seen | sync. -/
def step [NeZero N] (v : Variant) (map : Equiv.Perm (Fin N)) (s : IP N α) (i : Inp α) :
    IP N α :=
  let rst := addrSync v s.seen s.cnt i
  let a := s.addr s.cnt
  { cnt  := cntNext rst i.en s.cnt
    src  := if rst then false
            else if i.en && decide (s.cnt.val = N - 1) then true else s.src
    cm   := if i.en then Function.update s.cm s.cnt (map a) else s.cm
    ram  := if i.en then Function.update s.ram a i.din else s.ram
    seen := s.seen || i.sync }

end IP

/-! ## Order-2 path (order == 2, double_buffer = 0)

  Counter has map_bits+1 bits: `Slice1` (upper bit) = `sel`, `Slice2` (lower bits) = `cnt`.
  Mux: sel=0 -> delay_d0 (cnt); sel=1 -> map1 ROM (map cnt). -/
structure O2 (N : ℕ) (α : Type) where
  sel  : Bool
  cnt  : Fin N
  ram  : Fin N → α
  seen : Bool

namespace O2

def addr (map : Equiv.Perm (Fin N)) (s : O2 N α) (j : Fin N) : Fin N :=
  if s.sel then map j else j

def out (map : Equiv.Perm (Fin N)) (s : O2 N α) (i : Inp α) : Option α :=
  if i.en then some (s.ram (s.addr map s.cnt)) else none

def step [NeZero N] (v : Variant) (map : Equiv.Perm (Fin N)) (s : O2 N α) (i : Inp α) :
    O2 N α :=
  let rst := addrSync v s.seen s.cnt i
  let a := s.addr map s.cnt
  { sel  := if rst then false
            else if i.en && decide (s.cnt.val = N - 1) then !s.sel else s.sel
    cnt  := cntNext rst i.en s.cnt
    ram  := if i.en then Function.update s.ram a i.din else s.ram
    seen := s.seen || i.sync }

end O2

/-- Run a machine from `s0` over an input stream; `run step s0 inp t` is the state
  at the start of cycle `t`. -/
def run {S : Type} (step : S → Inp α → S) (s0 : S) (inp : ℕ → Inp α) : ℕ → S
  | 0 => s0
  | t + 1 => step (run step s0 inp t) (inp t)

/-! ## The contract (CONTRACT.md C1-C3; transliterated from reorder_ref.contract) -/

/-- C1.2b: the sync at `en=0` cycle `t` is part of a held run: sync stays high on every
  cycle from `t` up to and including the next enabled cycle (`held_cycle`). -/
def HeldCycle (inp : ℕ → Inp α) (t : ℕ) : Prop :=
  ∃ u, t ≤ u ∧ (inp u).en = true ∧ (inp u).sync = true ∧
    ∀ v, t ≤ v → v < u → (inp v).en = false ∧ (inp v).sync = true

/-- Contract framing state. -/
structure CS (N : ℕ) (α : Type) where
  pos      : Fin N                  -- position in the current frame (`pos`)
  seen     : Bool                   -- `seen_sync`
  cur      : Fin N → α              -- samples of the current frame (valid below `pos`)
  prev     : Option (Fin N → α)     -- previous frame if complete and in the same epoch
  idleSync : Bool                   -- previous cycle had sync=1, en=0 (for `held_end`)

/-- How the contract reads a cycle's sync (evaluated after the cycle's sample). -/
inductive Kind
  | none           -- no sync
  | heldIdle       -- C1.2b: en=0 cycle of a held run, ignored
  | gapBeforeLast  -- C1.2c / C2.6: later en=0 sync just before the last sample, aligned
  | aligned        -- on the existing boundary (C2.2, C2.5)
  | epochStart     -- first sync, or misaligned (C1.5, C2.4): starts an epoch
  deriving DecidableEq

namespace CS

variable [NeZero N]

/-- Position after this cycle's sample. -/
def posA (c : CS N α) (i : Inp α) : Fin N := if i.en then incr c.pos else c.pos

/-- Classification of this cycle's sync; `hb` = HeldCycle at this cycle. -/
def kind (c : CS N α) (i : Inp α) (hb : Bool) : Kind :=
  if !i.sync then .none
  else if !i.en && hb then .heldIdle
  else if !i.en && c.seen && decide ((c.posA i).val = N - 1) then .gapBeforeLast
  else if c.seen && decide ((c.posA i).val = 0) then .aligned
  else .epochStart

/-- The contract's promised output for this cycle (C3.1), `none` = undefined (C3.5). -/
def expected (map : Equiv.Perm (Fin N)) (c : CS N α) (i : Inp α) (hb : Bool) : Option α :=
  if i.en then
    (if c.idleSync && decide (c.kind i hb = .epochStart) then none
     else c.prev.map (fun P => P (map c.pos)))
  else none

def step (c : CS N α) (i : Inp α) (hb : Bool) : CS N α :=
  let cur' := if i.en then Function.update c.cur c.pos i.din else c.cur
  let wrap := i.en && decide (c.pos.val = N - 1)
  let prev' := if wrap then some cur' else c.prev
  let k := c.kind i hb
  if k = .epochStart then
    { pos := 0, seen := true, cur := cur', prev := none, idleSync := i.sync && !i.en }
  else
    { pos := c.posA i, seen := c.seen, cur := cur', prev := prev',
      idleSync := i.sync && !i.en }

end CS

/-- Contract state at power-up: frames count from cycle 0 (C1.4), nothing seen. -/
def CS.init (cur0 : Fin N → α) [NeZero N] : CS N α :=
  { pos := 0, seen := false, cur := cur0, prev := none, idleSync := false }

/-- Contract run, given the held-cycle oracle `hb`. -/
def crun [NeZero N] (hb : ℕ → Bool) (c0 : CS N α) (inp : ℕ → Inp α) : ℕ → CS N α
  | 0 => c0
  | t + 1 => (crun hb c0 inp t).step (inp t) (hb t)

/-- `hb` is the held-cycle predicate (only consulted on sync=1, en=0 cycles). -/
def HbSpec (inp : ℕ → Inp α) (hb : ℕ → Bool) : Prop :=
  ∀ t, (inp t).sync = true → (inp t).en = false → (hb t = true ↔ HeldCycle inp t)

end Reorder
