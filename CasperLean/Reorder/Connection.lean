/-
  The connection between the casper_lean drawing of `reorder` (`Casper.Blocks.reorder`, a
  transcription of stock `reorder_init.m`) and the cycle-accurate model `Reorder.HW.Cfg` whose
  theorems live in `CasperLean/Reorder/HW/*`.

  * `mkP c` is the block's mask-parameter record, `mkCfg c inp` the model instance for the same
    parameters: stock variant, READ_FIRST cross-port collisions, the generator's `current_map`
    power-up table (`genCm0`), registers powering up as 0, data RAMs powering up to SysGen's
    default `round(sin(pi k/16))` for `n_bits = 0` (8-bit unsigned data) and to 0 otherwise.
  * The bridge "`Netlist.run (reorder (mkP c))` on an input stream equals `valid`, `sync_out` and
    `dout` of `mkCfg c inp`, cycle for cycle" is CHECKED, not proved: `validation/ReorderCheck.lean`
    runs 14 configurations (all four drawings, lanes 1-2, `n_bits` 0/4/8, `map_latency` 1-2,
    `bram_latency` 1-2, `fanout_latency` 0-1, the N = 4 hazard map) on 4 pseudo-random streams
    each (6296 cycles at the default length, 0 differences; `validation/tier3r/check_T100.log`).
  * `block_C3_stock` below is then what `Reorder.HW.Cfg.reorder_C3_stock` says about the drawing:
    on stock-legal sync cadence (Memo #25: every sync is an epoch start or sits on a multiple of
    `r·N` enabled samples, `r` even for the order-2 and double-buffered drawings), for every
    drawing under its hypothesis (`C3Hyp`: identity map for order 1, involution for order 2,
    `N ≥ 2·map_latency + 3` for the in-place drawing, nothing for the double buffer), every lane
    and every input stream, each contract-defined output appears on `dout` with `valid` high
    exactly `D` cycles after its input cycle. The stock sync behaviour outside that cadence (the
    issue the pending PR's `address_sync` filter fixes) and the in-place `N ≤ 2·map_latency + 2`
    hazard are the known caveats, not new findings.
-/
import CasperLean.Blocks.Reorder
import CasperLean.Reorder.HW.Top

namespace Reorder.Connection

open Casper.HW Casper.Blocks

/-- One configuration of the block: the mask parameters the model sees. -/
structure RCfg where
  name : String
  map : List ℕ
  ml : ℕ := 2
  bl : ℕ := 1
  fl : ℕ := 0
  ni : ℕ := 1
  nBits : ℕ := 0
  db : Bool := false
  T : ℕ := 48

/-- The mask parameters handed to `reorder_init.m` (`software_controlled` off, `bram_map` on). -/
def mkP (c : RCfg) : ReorderP where
  map := c.map.map (fun x => (x : ℤ))
  nBits := c.nBits
  mapLatency := c.ml
  bramLatency := c.bl
  fanoutLatency := c.fl
  nInputs := c.ni
  doubleBuffer := if c.db then 1 else 0

/-- The model for the same parameters: stock variant, READ_FIRST collisions, the generator's
  `current_map` power-up contents, data RAMs and registers powering up as 0. -/
def mkCfg (c : RCfg) (hN : c.map.length ≠ 0) (inp : ℕ → Reorder.Inp (Fin c.ni → ℕ)) :
    Reorder.HW.Cfg c.map.length c.ni ℕ :=
  haveI : NeZero c.map.length := ⟨hN⟩
  { v := .stock
    map := fun i => ⟨c.map.getD i.val 0 % c.map.length, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
    ml := c.ml
    bl := c.bl
    fl := c.fl
    rep := Nat.log2 c.ni
    nbits0 := c.nBits = 0
    z := 0
    cr := fun _ o => o
    inp := inp
    cm0 := Reorder.HW.genCm0 c.map.length
    -- the `n_bits = 0` buffers of the order-2 and in-place drawings power up to SysGen's default
    -- table; `dbl_buffer`'s banks and `bus_single_port_ram` power up to 0 (Simulink agrees,
    -- `validation/tier3r/sim*.json`)
    ram0 := fun a => if c.nBits = 0 ∧ !c.db then (spramDefaultInit c.map.length { w := 8 }).getD a.val 0 else 0 }

/-- The drawing `reorder_init.m` emits for these parameters (`drawingOf`), from `compute_order`. -/
def drawing (c : RCfg) : Reorder.HW.Drawing :=
  Reorder.HW.drawingOf c.db ((computeOrder c.map).getD 0)

/-- **C3 for the casper_lean block model, stock, on stock-legal inputs** (an instance of
  `Reorder.HW.Cfg.reorder_C3_stock` at `mkCfg`). Read together with the checked bridge above it
  says: the drawing `reorder (mkP c)`, run on `inp`, reports every contract-defined output
  `w` of input cycle `t` on `dout` with `valid` high at cycle `t + D`. -/
theorem block_C3_stock (c : RCfg) (hN : c.map.length ≠ 0) (inp : ℕ → Reorder.Inp (Fin c.ni → ℕ))
    (d : Reorder.HW.Drawing) (hN2 : 2 ≤ c.map.length) (map : Equiv.Perm (Fin c.map.length))
    (hmap : (mkCfg c hN inp).map = map)
    (hyp : haveI : NeZero c.map.length := ⟨hN⟩; (mkCfg c hN inp).C3Hyp map d) (r : ℕ)
    (hr : map ^ r = 1) (h2r : d = .order2 ∨ d = .dbl → 2 ∣ r)
    (hL : haveI : NeZero c.map.length := ⟨hN⟩; Reorder.StockLegal c.map.length r inp)
    (hb : ℕ → Bool) (hspec : Reorder.HbSpec inp hb) (cur0 : Fin c.map.length → Fin c.ni → ℕ) :
    haveI : NeZero c.map.length := ⟨hN⟩
    ∀ t w, (Reorder.crun hb (Reorder.CS.init cur0) inp t).expected map (inp t) (hb t) = some w →
      (mkCfg c hN inp).valid d (t + (mkCfg c hN inp).D d) = true ∧
        ∀ l, (mkCfg c hN inp).dout (fun _ => (mkCfg c hN inp).map) d l
          (t + (mkCfg c hN inp).D d) = w l :=
  haveI : NeZero c.map.length := ⟨hN⟩
  (mkCfg c hN inp).reorder_C3_stock d hN2 map hmap rfl hyp r hr h2r hL hb hspec cur0

end Reorder.Connection
