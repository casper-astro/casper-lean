/-
  `casper_library_reorder/reorder` (`reorder_init.m`, stock upstream m2021a @ 0b8150e7e, sha256
  47ddbb49…), transcribed line by line. The four drawings:

  * order 1 (`map` = identity): `delay_din<k>` → `delay_bram_en_plus` per lane (a pure delay);
  * order 2, `double_buffer = 0`: a `map_bits+1`-bit `Counter`; its upper bit (`Slice1`) selects
    between the count (`Slice2`) and the `map1` ROM; one `Single Port RAM` (or
    `bus_single_port_ram` when `n_bits > 0`) per lane, read before write;
  * order > 2, `double_buffer = 0` (in place): the address comes from the `current_map` dual-port
    RAM once `map_src` is set (after the first frame); `current_map[cnt] := map(addr)` closes the
    loop through `map_mux`, `map_mod` (ROM) and `dnew_map`;
  * `double_buffer = 1` (forced by `software_controlled`): order 2 control with a
    `dbl_buffer` (two banks) per lane; the map is the `map1` ROM or a `shared_bram`.

  Every sub-block the script draws by library path is a `Prim.lib` whose meaning is either another
  transcription (`bus_replicate`, `bus_expand`, `edge_detect`, `sync_delay_en`) or a stream
  function written from the library drawing (`ROM`, `bus_single_port_ram`, `bus_dual_port_ram`,
  `delay_bram_en_plus`, `dbl_buffer`; the last two are static subsystems read with `slx`).

  The cycle-accurate meaning of the whole block is proved separately in `CasperLean/Reorder/HW/*`
  (`Reorder.HW.Cfg`); `validation/ReorderCheck.lean` compares this drawing's `Netlist.run`
  against that model.
-/
import CasperLean.Core.Netlist
import CasperLean.Blocks.Bus
import CasperLean.Blocks.Timing
import CasperLean.Blocks.Delay

namespace Casper.Blocks

open Casper.HW

inductive ReorderV
  | sync | en | din (k : ℕ) | syncOut | valid | dout (k : ℕ)
  | delayWe0 | delayWe1 | delayWe2 | delayValid | weReplicate | weExpand
  | preSyncDelay | orB | syncDelayEn | postSyncDelay
  | delayDin (k : ℕ) | delayDinBram (k : ℕ)
  | counter | slice1 | slice2 | delaySel | delayD0 | addrReplicate | addrExpand
  | buf (k : ℕ) | mux | map1 | delayMap1
  | dsync | msb | edgeDetect | mapSrc | dmapSrc | mapMux | daddr0 | currentMap | term
  | blank | never | den | daddr1 | mapMod | dnewMap
  | dblBuffer (k : ℕ) | zero | swBramSlice
  deriving DecidableEq, Repr

structure ReorderP where
  map : List ℤ := [0, 7, 1, 3, 2, 5, 6, 4]
  nBits : ℕ := 0
  mapLatency : ℕ := 2
  bramLatency : ℕ := 1
  fanoutLatency : ℕ := 0
  nInputs : ℕ := 1
  doubleBuffer : ℤ := 0
  softwareControlled : Bool := false
  bramMap : Bool := true
  deriving Repr

/-- `compute_order.m`: the lcm over `i` of the length of the cycle of `map` through `i`
  (`map` must be a permutation; a non-permutation loops in MATLAB, here it gives `none`). -/
def computeOrder (map : List ℕ) : Option ℕ := Id.run do
  let n := map.length
  let mut order := 1
  for i in List.range n do
    let mut j := map.getD i 0
    let mut cur := 1
    let mut fuel := n
    while j ≠ i ∧ fuel > 0 do
      j := map.getD j 0
      cur := cur + 1
      fuel := fuel - 1
    if j ≠ i then return none
    order := Nat.lcm order cur
  return some order

/-! ### Stream meanings of the library sub-blocks -/

/-- Bits of input `j` in cycle `t`, if present. -/
private def getIn (ins : Array (Array (Option TV))) (j t : ℕ) : Option TV :=
  (ins.getD j #[]).getD t none

/-- `xbsIndex_r4/ROM` of `depth` words `tbl`, output type `ty`, latency `lat` (output register
  powers up as 0): `dout[t+lat] = tbl[addr[t] mod depth]`. -/
def romSem (tbl : List ℕ) (ty : Ty) (lat : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  let depth := tbl.length
  let rd (t : ℕ) : Option TV := (getIn ins 0 t).map fun a => ⟨ty, tbl.getD (a.bits % depth) 0⟩
  #[(Array.range (T + 1)).map fun t => if t < lat then some ⟨ty, 0⟩ else rd (t - lat)]

/-- A stream delayed by `f` cycles (power-up value: 0 of the stream's type in cycle 0). -/
private def delayStream (f : ℕ) (s : Array (Option TV)) (T : ℕ) : Array (Option TV) :=
  (Array.range (T + 1)).map fun t =>
    if t < f then (s.getD 0 none).map fun v => { v with bits := 0 } else s.getD (t - f) none

/-- `casper_library_bus/bus_single_port_ram` (one field, `misc`/`async` off): `addr`, `din`, `we`
  each registered `fanLat` times, then a Block RAM of `depth` words, read before write, latency
  `bramLat`, contents all 0 at power-up (the script's `init_vector` of zeros). -/
def busSpramSem (nBits depth bramLat fanLat : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  -- `bus_expand` takes the top `n_bits` of the data bus; `bus_create` returns them unsigned
  let field (v : Option TV) : Option TV := v.map fun v =>
    ⟨{ w := nBits }, v.bits / 2 ^ (v.ty.w - nBits) % 2 ^ nBits⟩
  let d := (List.range 3).toArray.map fun j => delayStream fanLat (ins.getD j #[]) T
  spramSem depth bramLat false (d.set! 1 ((d.getD 1 #[]).map field)) T

/-- A `Single Port RAM` drawn without `initVector` (the `n_bits = 0` buffers) powers up to
  SysGen's default `sin(pi*(0:15)/16)`, quantised (round to nearest) to the data type: word `k`
  is `round(sin(pi k/16) * 2^bp)` in `ty` (only the first `depth` words are used). -/
def spramDefaultInit (depth : ℕ) (ty : Ty) : List ℕ :=
  (List.range depth).map fun k =>
    let x := Float.sin (3.141592653589793 * k.toFloat / 16) * (2 : Float) ^ ty.bp.toNat.toFloat
    (x.round.toUInt64.toNat) % 2 ^ ty.w

/-- `spramSem` with power-up contents from `init` (a function of the data type, known only when
  the data stream is). -/
def spramInitSem (depth lat : ℕ) (init : Ty → List ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  let get (j t : ℕ) : Option TV := (ins.getD j #[]).getD t none
  let dinTy : Ty := match get 1 0 with | some v => v.ty | none => { w := 1 }
  let step (st : Array ℕ × Array (Option TV)) (t : ℕ) : Array ℕ × Array (Option TV) :=
    let (mem, rd) := st
    match get 0 t, get 1 t, get 2 t with
    | some a, some d, some we =>
      let addr := a.bits % depth
      let r := mem.getD addr 0
      let mem' := if we.bits != 0 then mem.set! addr d.bits else mem
      (mem', rd.push (some ⟨dinTy, r⟩))
    | _, _, _ => (mem, rd.push none)
  let m0 := (Array.range depth).map fun k => (init dinTy).getD k 0
  let rd := ((List.range (T + 1)).foldl step (m0, #[])).2
  #[(Array.range (T + 1)).map fun t =>
    if t < lat then some ⟨dinTy, 0⟩ else rd.getD (t - lat) none]

/-- `casper_library_bus/bus_dual_port_ram` as `current_map` draws it: port A (`addra`, `dina`,
  `wea`; `addra` and `wea` registered `fanLat` times, `dina` not) writes; port B (`addrb`, and
  `dinb`/`web` tied to 0 for Block RAM) reads with latency `bramLat`. Both ports read before
  write (a port-B read of the address port A writes in the same cycle returns the old word).
  Outputs: `douta` (port A's read, latency `bramLat`), `doutb`. Power-up contents `init`. -/
def busDpramSem (init : List ℕ) (ty : Ty) (bramLat fanLat : ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) : Array (Array (Option TV)) :=
  let depth := init.length
  let addra := delayStream fanLat (ins.getD 0 #[]) T
  let wea := delayStream fanLat (ins.getD 2 #[]) T
  let step (st : Array ℕ × Array (Option TV) × Array (Option TV)) (t : ℕ) :
      Array ℕ × Array (Option TV) × Array (Option TV) :=
    let (mem, ra, rb) := st
    let rdB := (getIn ins 3 t).map fun b => (⟨ty, mem.getD (b.bits % depth) 0⟩ : TV)
    match addra.getD t none, getIn ins 1 t, wea.getD t none with
    | some a, some d, some w =>
      let rdA : TV := ⟨ty, mem.getD (a.bits % depth) 0⟩
      let mem' := if w.bits != 0 then mem.set! (a.bits % depth) (d.bits % 2 ^ ty.w) else mem
      (mem', ra.push (some rdA), rb.push rdB)
    | _, _, _ => (mem, ra.push none, rb.push rdB)
  let (_, ra, rb) := (List.range (T + 1)).foldl step (init.toArray, #[], #[])
  let out (r : Array (Option TV)) : Array (Option TV) := (Array.range (T + 1)).map fun t =>
    if t < bramLat then some ⟨ty, 0⟩ else r.getD (t - bramLat) none
  #[out ra, out rb]

/-- `casper_library_delays/delay_bram_en_plus` (static subsystem, read with `slx`): a
  Count-Limited `Counter` `0 .. DelayLen-1` enabled by `we` (input 2) addresses a `Single Port
  RAM` (read before write, latency `bramLat`, contents 0) written with `din` (input 1) when `we`. -/
def delayBramEnPlusSem (delayLen bramLat : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  let w := max 1 (Nat.log2 (delayLen - 1) + 1)
  let cnt := (countLimitedSem w (delayLen - 1) true #[ins.getD 1 #[]] T).getD 0 #[]
  spramSem delayLen bramLat false #[cnt, ins.getD 0 #[], ins.getD 1 #[]] T

/-- `casper_library_reorder/dbl_buffer` (static subsystem `system_2`, read with `slx`): inputs
  `rw_mode` (1), `wr_addr` (2), `rd_addr` (3), `din1` (4), `we` (5). `Mux1` = rw ? we : 0 → `bram1`
  we; `Mux3` = rw ? 0 : we → `bram0` we; `Mux2` = rw ? wr : rd → `bram1` addr; `Mux4` = rw ? rd : wr
  → `bram0` addr (all latency 1); `din1` through `Delay`/`Delay1` (1) to both; `bram0`/`bram1`:
  Single Port RAM of `depth` words, read before write, latency `csp`; `Mux5` (latency 1):
  sel = `Delay2` (csp+1) of `rw_mode`, d0 = `bram1`, d1 = `bram0`. -/
def dblBufferSem (depth csp : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  let rw (t : ℕ) : Option Bool := (getIn ins 0 t).map (·.bits != 0)
  let sel (t : ℕ) (a b : Option TV) : Option TV := (rw t).bind fun r => if r then a else b
  let zeroOf (v : Option TV) : Option TV := v.map fun v => { v with bits := 0 }
  let m1 := delayStream 1 ((Array.range (T + 1)).map fun t => sel t (getIn ins 4 t) (zeroOf (getIn ins 4 t))) T
  let m3 := delayStream 1 ((Array.range (T + 1)).map fun t => sel t (zeroOf (getIn ins 4 t)) (getIn ins 4 t)) T
  let m2 := delayStream 1 ((Array.range (T + 1)).map fun t => sel t (getIn ins 1 t) (getIn ins 2 t)) T
  let m4 := delayStream 1 ((Array.range (T + 1)).map fun t => sel t (getIn ins 2 t) (getIn ins 1 t)) T
  let din := delayStream 1 (ins.getD 3 #[]) T
  let b1 := (spramSem depth csp false #[m2, din, m1] T).getD 0 #[]
  let b0 := (spramSem depth csp false #[m4, din, m3] T).getD 0 #[]
  let rwD := delayStream (csp + 1) (ins.getD 0 #[]) T
  let o := (Array.range (T + 1)).map fun t =>
    (rwD.getD t none).bind fun r => if r.bits != 0 then b0.getD t none else b1.getD t none
  #[delayStream 1 o T]

/-- The `current_map` power-up contents the generator produces (`init_vector [0:N-1]'` through
  `bus_dual_port_ram`'s `doubles2unsigned`, which saturates to the signed `map_bits`-bit range):
  `min(i, N/2 - 1)`; see `Reorder.HW.genCm0`. -/
def reorderCm0 (N : ℕ) : List ℕ := (List.range N).map fun i => min i (N / 2 - 1)

/-- `reorder_init(blk, 'map', .., 'n_bits', .., 'map_latency', .., 'bram_latency', ..,
  'fanout_latency', .., 'n_inputs', .., 'double_buffer', .., 'software_controlled', ..,
  'bram_map', ..)`. -/
def reorder (p : ReorderP) : Except String (Netlist ReorderV) := do
  let name : ReorderV → String
    | .sync => "sync" | .en => "en" | .din k => s!"din{k}" | .syncOut => "sync_out"
    | .valid => "valid" | .dout k => s!"dout{k}"
    | .delayWe0 => "delay_we0" | .delayWe1 => "delay_we1" | .delayWe2 => "delay_we2"
    | .delayValid => "delay_valid" | .weReplicate => "we_replicate" | .weExpand => "we_expand"
    | .preSyncDelay => "pre_sync_delay" | .orB => "or" | .syncDelayEn => "sync_delay_en"
    | .postSyncDelay => "post_sync_delay"
    | .delayDin k => s!"delay_din{k}" | .delayDinBram k => s!"delay_din_bram{k}"
    | .counter => "Counter" | .slice1 => "Slice1" | .slice2 => "Slice2" | .delaySel => "delay_sel"
    | .delayD0 => "delay_d0" | .addrReplicate => "addr_replicate" | .addrExpand => "addr_expand"
    | .buf k => s!"buf{k}" | .mux => "Mux" | .map1 => "map1" | .delayMap1 => "delay_map1"
    | .dsync => "dsync" | .msb => "msb" | .edgeDetect => "edge_detect" | .mapSrc => "map_src"
    | .dmapSrc => "dmap_src" | .mapMux => "map_mux" | .daddr0 => "daddr0"
    | .currentMap => "current_map" | .term => "term" | .blank => "blank" | .never => "never"
    | .den => "den" | .daddr1 => "daddr1" | .mapMod => "map_mod" | .dnewMap => "dnew_map"
    | .dblBuffer k => s!"dbl_buffer{k}" | .zero => "zero" | .swBramSlice => "sw_bram_slice"
  -- `isempty(map)`: delete_lines + clean_blocks leaves nothing
  if p.map = [] then return Netlist.mk [] [] name
  let mapN : List ℕ := p.map.map (·.toNat)
  let mapLength := p.map.length
  let mapBits := Nat.log2 (mapLength - 1) + 1  -- ceil(log2(map_length)) for map_length ≥ 2
  let mapBits := if mapLength = 1 then 0 else mapBits
  let ml := p.mapLatency
  let bl := p.bramLatency
  let fl := p.fanoutLatency
  let ni := p.nInputs
  let muxLatency := 1
  let mut doubleBuffer := p.doubleBuffer
  if p.softwareControlled then
    doubleBuffer := 1
    if ml < 1 then throw "map_latency must be >=1"
    if ml > 3 then throw "map_latency must be <=3 when using a software-defined memory map"
    -- F14 (candidate): with the m2021a xps_library the `reuse_block` of `map1`
    -- (`xps_library/Memory/shared_bram`) fails: the mask has no `desc_str` parameter, so every
    -- `software_controlled = on` configuration is an init error in MATLAB (reproduced
    -- `validation/tier3r`, cases sw_ml1..3). The drawing below is what the script would draw.
    throw "SubSystem block (mask) does not have a parameter named 'desc_str'"
  let order ← if doubleBuffer = 1 then pure 2 else
    match computeOrder mapN with
    | some o => pure o
    | none => throw "compute_order: map is not a permutation (MATLAB does not return)"
  let orderBits := Nat.log2 (order - 1) + 1  -- ceil(log2(order)), order ≥ 2 below
  let mapMemoryType := if p.bramMap then "Block RAM" else "Distributed memory"
  -- `optimize` (Speed/Area) is a ROM parameter not vouched for here
  if doubleBuffer < 0 ∨ doubleBuffer > 1 then throw "Double Buffer must be 0 or 1"
  if 2 ^ mapBits ≠ mapLength then throw "Reorder currently only supports maps which are 2^? long."
  -- `rep_latency = log2(n_inputs)` (an integer only for a power of two)
  if ni = 0 ∨ 2 ^ Nat.log2 ni ≠ ni then throw "n_inputs must be a power of two (log2 latency)"
  let rep := Nat.log2 ni
  let preDelay := if doubleBuffer = 0 then (if order = 2 then ml + muxLatency else 1 + muxLatency + ml)
    else ml
  let db2 : ℕ := if doubleBuffer = 1 then 2 else 0
  let outLat := bl + db2 + fl
  let dly (L : ℕ) : Prim := .delay L true
  let mapStr := mat2str p.map
  let addrTy : Ty := { w := mapBits }
  let mapTy : Ty := { w := mapBits }
  let boolTy : Ty := { w := 1, bool := true }
  let replicateN (r l : ℕ) : Prim := .lib "casper_library_bus/bus_replicate"
    [("replication", toString r), ("csp_latency", toString l), ("misc", "off")] 1 1
    (Netlist.sem 64 (busReplicate ⟨r, l, false, false⟩))
  let expandN (n : ℕ) (w : ℕ) (ty : ℤ) : Prim := .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", toString n), ("outputWidth", toString w),
     ("outputBinaryPt", "0"), ("outputArithmeticType", toString ty)] 1 n
    (Netlist.sem 64 (busExpand ⟨true, n, [w], [0], [ty]⟩))
  let romPrim : Prim := .romLoop mapN mapTy ml
    [("depth", toString mapLength), ("initVector", mapStr), ("latency", toString ml),
     ("arith_type", "Unsigned"), ("n_bits", toString mapBits), ("bin_pt", "0"),
     ("distributed_mem", mapMemoryType)]
  -- en, valid, we fan-out (lines 139-176)
  let mut blocks : List (ReorderV × Prim) :=
    [(.en, .inport 2), (.delayWe0, dly (preDelay + rep)), (.delayWe1, dly (preDelay + rep)),
     (.delayWe2, dly preDelay), (.delayValid, dly outLat), (.valid, .outport 2),
     (.weReplicate, replicateN ni rep), (.weExpand, expandN ni 1 2),
     -- sync path (lines 177-196)
     (.sync, .inport 1), (.preSyncDelay, dly (preDelay + rep)), (.orB, .logical .or 2 0),
     (.syncDelayEn, .lib "casper_library_delays/sync_delay_en" [("DelayLen", toString mapLength)]
        2 1 (Netlist.sem 64 (syncDelay "sync_delay_en" mapLength))),
     (.postSyncDelay, dly outLat), (.syncOut, .outport 1)]
  let mut wires : List (Wire ReorderV) :=
    [⟨.en, 1, .delayWe0, 1⟩, ⟨.en, 1, .delayWe1, 1⟩, ⟨.en, 1, .delayWe2, 1⟩,
     ⟨.delayWe1, 1, .delayValid, 1⟩, ⟨.delayValid, 1, .valid, 1⟩, ⟨.delayWe2, 1, .weReplicate, 1⟩,
     ⟨.weReplicate, 1, .weExpand, 1⟩,
     ⟨.sync, 1, .preSyncDelay, 1⟩, ⟨.delayWe0, 1, .orB, 2⟩, ⟨.preSyncDelay, 1, .orB, 1⟩,
     ⟨.orB, 1, .syncDelayEn, 2⟩, ⟨.preSyncDelay, 1, .syncDelayEn, 1⟩,
     ⟨.syncDelayEn, 1, .postSyncDelay, 1⟩, ⟨.postSyncDelay, 1, .syncOut, 1⟩]
  -- data ports (lines 198-209)
  for k in List.range ni do
    blocks := blocks ++ [(.din k, .inport (3 + k)), (.delayDin k, dly (preDelay + rep)),
      (.dout k, .outport (3 + k))]
    wires := wires ++ [⟨.din k, 1, .delayDin k, 1⟩]
  if order ≠ 1 then
    if order = 2 then
      blocks := blocks ++ [(.counter, .counter { w := mapBits + orderBits, rst := true, en := true }),
        (.slice2, .sliceL mapBits 0 false)]
      wires := wires ++ [⟨.sync, 1, .counter, 1⟩, ⟨.en, 1, .counter, 2⟩, ⟨.counter, 1, .slice2, 1⟩]
      let latency := if doubleBuffer = 0 then (order - 1) * ml else (order - 1) * ml + rep
      blocks := blocks ++ [(.delaySel, dly latency), (.delayD0, dly latency)]
      wires := wires ++ [⟨.slice2, 1, .delayD0, 1⟩]
    blocks := blocks ++ [(.addrReplicate, replicateN ni rep), (.addrExpand, expandN ni mapBits 0)]
    wires := wires ++ [⟨.addrReplicate, 1, .addrExpand, 1⟩]
  if order = 1 then
    for k in List.range ni do
      blocks := blocks ++ [(.delayDinBram k, .lib "casper_library_delays/delay_bram_en_plus"
        -- the script writes mask expressions; `DelayLen` is stored as written, `bram_latency`
        -- is compared evaluated (`validation/diff_netlists.py` mask arithmetic)
        [("DelayLen", "length(map)"), ("bram_latency", toString (bl + fl))] 2 1
        (delayBramEnPlusSem mapLength (bl + fl)))]
      wires := wires ++ [⟨.delayDin k, 1, .delayDinBram k, 1⟩, ⟨.delayDinBram k, 1, .dout k, 1⟩,
        ⟨.weExpand, k + 1, .delayDinBram k, 2⟩]
  else if doubleBuffer = 0 then
    for k in List.range ni do
      let bram : Prim := if p.nBits = 0 then
          .lib "xbsIndex_r4/Single Port RAM"
            [("depth", toString (2 ^ mapBits)), ("optimize", "Speed"),
             ("write_mode", "Read Before Write"), ("latency", toString (bl + fl))] 3 1
            (spramInitSem (2 ^ mapBits) (bl + fl) (spramDefaultInit (2 ^ mapBits)))
        else
          let m := p.nBits / 64
          let nBitsIn := s!"[repmat(64, 1, {m})]"
          let (n, nBitsIn) := if m * 64 ≠ p.nBits then (m + 1, s!"[{nBitsIn}, {p.nBits - m * 64}]")
            else (m, nBitsIn)
          .lib "casper_library_bus/bus_single_port_ram"
            [("n_bits", nBitsIn), ("bin_pts", s!"[zeros(1, {n})]"),
             ("init_vector", s!"[zeros({2 ^ mapBits},{n})]"), ("max_fanout", "1"),
             ("mem_type", "Block RAM"), ("bram_optimization", "Speed"), ("async", "off"),
             ("misc", "off"), ("bram_latency", toString bl), ("fan_latency", toString fl),
             ("addr_register", "on"), ("addr_implementation", "core"), ("din_register", "on"),
             ("din_implementation", "behavioral"), ("we_register", "on"),
             ("we_implementation", "core"), ("en_register", "off"),
             ("en_implementation", "behavioral")] 3 1 (busSpramSem p.nBits (2 ^ mapBits) bl fl)
      blocks := blocks ++ [(.buf k, bram)]
      wires := wires ++ [⟨.weExpand, k + 1, .buf k, 3⟩, ⟨.addrExpand, k + 1, .buf k, 1⟩,
        ⟨.delayDin k, 1, .buf k, 2⟩, ⟨.buf k, 1, .dout k, 1⟩]
    if order = 2 then
      blocks := blocks ++ [(.slice1, .sliceU orderBits 0 false), (.mux, .mux order muxLatency),
        (.map1, romPrim), (.delayMap1, dly ((order - 2) * ml))]
      wires := wires ++ [⟨.counter, 1, .slice1, 1⟩, ⟨.slice1, 1, .delaySel, 1⟩,
        ⟨.delaySel, 1, .mux, 1⟩, ⟨.delayD0, 1, .mux, 2⟩, ⟨.mux, 1, .addrReplicate, 1⟩,
        ⟨.slice2, 1, .map1, 1⟩, ⟨.map1, 1, .delayMap1, 1⟩, ⟨.delayMap1, 1, .mux, 3⟩]
    else
      -- in place (lines 405-503)
      let dpNin := if p.bramMap then 6 else 4
      blocks := blocks ++ [(.counter, .counter { w := mapBits, rst := true, en := true }),
        (.dsync, dly 1), (.msb, .sliceU 1 0 true),
        (.edgeDetect, .lib "casper_library_misc/edge_detect"
          [("edge", "Falling"), ("polarity", "Active High")] 1 1
          (Netlist.sem 64 (edgeDetect "Falling" "Active High"))),
        (.mapSrc, .regRE true true 0), (.dmapSrc, dly ml), (.mapMux, .mux 2 muxLatency),
        (.daddr0, dly 1),
        (.currentMap, .lib "casper_library_bus/bus_dual_port_ram"
          [("n_bits", toString mapBits), ("bin_pts", "0"),
           ("init_vector", s!"[0:{2 ^ mapBits - 1}]'"), ("max_fanout", "1"),
           ("mem_type", mapMemoryType), ("bram_optimization", "Speed"), ("async_a", "off"),
           ("async_b", "off"), ("misc", "off"), ("bram_latency", toString ml),
           ("fan_latency", toString (1 + ml + 1)), ("addra_register", "on"),
           ("dina_register", "off"), ("dina_implementation", "behavioral"),
           ("wea_register", "on"), ("wea_implementation", "core"), ("addrb_register", "off"),
           ("addra_implementation", "behavioral"), ("dinb_register", "off"),
           ("dinb_implementation", "behavioral"), ("web_register", "off"),
           ("web_implementation", "behavioral")] dpNin 2
          (busDpramSem (reorderCm0 (2 ^ mapBits)) mapTy ml (1 + ml + 1))),
        (.term, .lib "Terminator" [] 1 0 fun _ _ => #[])]
      wires := wires ++ [⟨.sync, 1, .counter, 1⟩, ⟨.en, 1, .counter, 2⟩, ⟨.sync, 1, .dsync, 1⟩,
        ⟨.counter, 1, .msb, 1⟩, ⟨.msb, 1, .edgeDetect, 1⟩, ⟨.edgeDetect, 1, .mapSrc, 1⟩,
        ⟨.dsync, 1, .mapSrc, 2⟩, ⟨.edgeDetect, 1, .mapSrc, 3⟩, ⟨.mapSrc, 1, .dmapSrc, 1⟩,
        ⟨.dmapSrc, 1, .mapMux, 1⟩, ⟨.mapMux, 1, .addrReplicate, 1⟩, ⟨.counter, 1, .daddr0, 1⟩,
        ⟨.daddr0, 1, .currentMap, 4⟩, ⟨.currentMap, 2, .mapMux, 3⟩, ⟨.currentMap, 1, .term, 1⟩]
      if p.bramMap then
        blocks := blocks ++ [(.blank, .constant addrTy 0 "0"), (.never, .constant boolTy 0 "0")]
        wires := wires ++ [⟨.blank, 1, .currentMap, 5⟩, ⟨.never, 1, .currentMap, 6⟩]
      blocks := blocks ++ [(.den, dly (1 + ml)), (.daddr1, dly ml), (.mapMod, romPrim),
        (.dnewMap, dly 1)]
      wires := wires ++ [⟨.en, 1, .den, 1⟩, ⟨.den, 1, .currentMap, 3⟩, ⟨.daddr0, 1, .daddr1, 1⟩,
        ⟨.daddr1, 1, .mapMux, 2⟩, ⟨.daddr1, 1, .currentMap, 1⟩, ⟨.mapMux, 1, .mapMod, 1⟩,
        ⟨.mapMod, 1, .dnewMap, 1⟩, ⟨.dnewMap, 1, .currentMap, 2⟩]
  else
    -- double buffered (lines 504-566)
    blocks := blocks ++ [(.slice1, .sliceU 1 0 false)]
    wires := wires ++ [⟨.counter, 1, .slice1, 1⟩, ⟨.slice1, 1, .delaySel, 1⟩]
    for k in List.range ni do
      blocks := blocks ++ [(.dblBuffer k, .lib "casper_library_reorder/dbl_buffer"
        [("depth", toString (2 ^ mapBits)), ("csp_latency", toString (bl + fl))] 5 1
        (dblBufferSem (2 ^ mapBits) (bl + fl)))]
    if p.softwareControlled then
      -- the shared BRAM holds `map` (software writes are not modelled: it reads as a ROM)
      blocks := blocks ++ [(.map1, .lib "xps_library/Memory/shared_bram"
          [("addr_width", toString mapBits), ("init_vals", "map"), ("data_width", "32"),
           ("arith_type", "Unsigned"), ("data_bin_pt", "0"), ("type_desc", "uint32"),
           ("reg_prim_output", Prim.onOff (ml ≥ 2)), ("reg_core_output", Prim.onOff (ml ≥ 3))]
          3 1 (romSem mapN { w := 32 } ml)),
        (.never, .constant boolTy 0 "0"), (.zero, .constant { w := 32 } 0 "0"),
        (.swBramSlice, .sliceL mapBits 0 false)]
      wires := wires ++ [⟨.never, 1, .map1, 3⟩, ⟨.zero, 1, .map1, 2⟩, ⟨.map1, 1, .swBramSlice, 1⟩,
        ⟨.swBramSlice, 1, .addrReplicate, 1⟩]
    else
      blocks := blocks ++ [(.map1, romPrim)]
      wires := wires ++ [⟨.map1, 1, .addrReplicate, 1⟩]
    wires := wires ++ [⟨.slice2, 1, .map1, 1⟩]
    for k in List.range ni do
      wires := wires ++ [⟨.delayD0, 1, .dblBuffer k, 2⟩, ⟨.addrExpand, k + 1, .dblBuffer k, 3⟩,
        ⟨.weExpand, k + 1, .dblBuffer k, 5⟩, ⟨.delaySel, 1, .dblBuffer k, 1⟩,
        ⟨.delayDin k, 1, .dblBuffer k, 4⟩, ⟨.dblBuffer k, 1, .dout k, 1⟩]
  return (Netlist.mk blocks wires name).clean

end Casper.Blocks
