/-
  `casper_library_delays/delay_bram` (`delay_bram_init.m`, drawn) and
  `casper_library_bus/bus_delay` (`bus_delay_init.m`, drawn): one (optionally enabled) `Delay`
  per bus field between a `bus_expand` and a `bus_create` (26 drawings, spec and 12 Simulink
  runs checked; see `validation/tier2/*busdelay*`).

  A delay of `DelayLen` cycles through a Single Port RAM in "Read before write" mode addressed by
  a Count-Limited counter. The counter runs `0 .. DelayLen - bram_latency - 1` (so the ring has
  `DelayLen - bram_latency` words) and the RAM adds `bram_latency` cycles. In the `async` variant
  (`en` port) the RAM is drawn with latency 1 and `bram_latency - 1` enabled `Delay`s follow it
  (the Vivado 2019.1 SPRAM-enable work-around in the init script).

  The Count-Limited `Counter` and the `Single Port RAM` are not typed primitives of
  `Casper.HW.Prim` yet; they are drawn as `.lib` blocks with their stored parameters vouched for
  and their meaning given as stream functions (`countLimitedSem`, `spramSem`). The init script
  writes `cnt_to`/`latency` as mask expressions; the stored (dumped) values are the evaluated numbers.
-/
import CasperLean.Core.Netlist
import CasperLean.Blocks.BusArith

namespace Casper.Blocks

open Casper.HW

inductive DelayBramV | din | en | const | counter | ram | dout | d (k : ℕ)
  deriving DecidableEq, Repr

structure DelayBramP where
  delayLen : ℤ := 0
  bramLatency : ℕ := 2
  useDsp48 : Bool := false
  async : Bool := false
  deriving Repr

/-- `bitwidth = max(ceil(log2(DelayLen)), 2)`: the least `b ≥ 2` with `DelayLen ≤ 2^b`. -/
def delayBramBitwidth (D : ℕ) : ℕ := max 2 (Nat.log2 (D - 1) + 1)

/-- Stream meaning of a Count-Limited up counter of width `w` with limit `lim` and optional
`en` (input 1): `cnt[0] = 0`, then `cnt[t+1] = if cnt[t] = lim then 0 else cnt[t] + 1` when
enabled, held otherwise. -/
def countLimitedSem (w lim : ℕ) (en : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  let step (st : ℕ × Array (Option TV)) (t : ℕ) : ℕ × Array (Option TV) :=
    let (c, out) := st
    let enabled : Bool := !en || (match (ins.getD 0 #[]).getD t none with
      | some v => v.bits != 0 | none => false)
    let c' := if enabled then (if c = lim then 0 else (c + 1) % 2 ^ w) else c
    (c', out.push (some ⟨{ w := w }, c⟩))
  #[((List.range (T + 1)).foldl step (0, #[])).2]

/-- The actual library's optional input lookup. -/
def spramInput (ins : Array (Array (Option TV))) (j t : ℕ) : Option TV :=
  (ins.getD j #[]).getD t none

/-- The output format is latched from the initial data sample, with the model's fallback. -/
def spramInitialTy (ins : Array (Array (Option TV))) : Ty :=
  match spramInput ins 1 0 with | some v => v.ty | none => {w:=1}

/-- A missing optional enable is low. Without an enable port every edge is admitted. -/
def spramEnabled (en : Bool) (ins : Array (Array (Option TV))) (t : ℕ) : Bool :=
  !en || (match spramInput ins 3 t with
    | some v => v.bits != 0 | none => false)

/-- Memory and most recent unpipelined read. The read occurs before the write;
missing inputs preserve memory and yield none, while a disabled complete input holds the read. -/
def spramAdvance (depth : ℕ) (en : Bool) (ins : Array (Array (Option TV))) (t : ℕ)
    (st : Array ℕ × Option TV) : Array ℕ × Option TV :=
  match spramInput ins 0 t, spramInput ins 1 t, spramInput ins 2 t with
  | some a, some d, some we =>
    let addr := a.bits % depth
    if spramEnabled en ins t then
      (if we.bits != 0 then st.1.set! addr d.bits else st.1,
       some ⟨spramInitialTy ins,st.1.getD addr 0⟩)
    else st
  | _,_,_ => (st.1,none)

/-- Shift oldest-first on an admitted edge only. The empty pipeline bypasses storage. -/
def spramShift (lat : ℕ) (enabled : Bool) (pipe : Array (Option TV)) (rd : Option TV) :=
  if enabled && lat != 0 then (pipe.extract 1 lat).push rd else pipe

/-- Port, read pipeline and accumulated output prefix for one simulation edge. -/
def spramStep (depth lat : ℕ) (en : Bool) (ins : Array (Array (Option TV)))
    (st : (Array ℕ × Option TV) × Array (Option TV) × Array (Option TV)) (t : ℕ) :=
  let (port, pipe, out) := st
  let next := spramAdvance depth en ins t port
  let visible := if lat = 0 then next.2 else pipe.getD 0 none
  (next, spramShift lat (spramEnabled en ins t) pipe next.2, out.push visible)

/-- A zero-initialized read-before-write RAM. At positive latency the visible word is the
oldest stage before the current edge. A low enable suppresses writes and freezes every
stage, even if another input is missing. An admitted incomplete read shifts in none.
Latency zero exposes the original unregistered observation from `spramAdvance`. -/
def spramSem (depth lat : ℕ) (en : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  let zero : Option TV := some ⟨spramInitialTy ins, 0⟩
  let init := ((Array.replicate depth 0, zero), Array.replicate lat zero, #[])
  #[((List.range (T + 1)).foldl (spramStep depth lat en ins) init).2.2]

/-- Enabled one-cycle `Delay` (input 1 data, input 2 `en`) as a stream function. -/
def delayEnSem (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  let get (j t : ℕ) : Option TV := (ins.getD j #[]).getD t none
  let ty : Ty := match get 0 0 with | some v => v.ty | none => { w := 1 }
  let step (st : Option TV × Array (Option TV)) (t : ℕ) : Option TV × Array (Option TV) :=
    let (q, out) := st
    let enabled : Bool := match get 1 t with | some v => v.bits != 0 | none => false
    ((if enabled then get 0 t else q), out.push q)
  #[((List.range (T + 1)).foldl step (some ⟨ty, 0⟩, #[])).2]

/-- `delay_bram_init(blk, 'DelayLen', .., 'bram_latency', .., 'use_dsp48', .., 'async', ..)`. -/
def delayBram (p : DelayBramP) : Except String (Netlist DelayBramV) := do
  let name : DelayBramV → String
    | .din => "din" | .en => "en" | .const => "constant" | .counter => "counter" | .ram => "ram"
    | .dout => "dout" | .d k => s!"d{k}"
  -- DelayLen == 0: delete_lines + clean_blocks leaves nothing
  if p.delayLen = 0 then return Netlist.mk [] [] name
  if p.delayLen ≤ p.bramLatency + 1 then
    throw "delay_bram_init: delay value must be greater than BRAM Latency + 1"
  let D := p.delayLen.toNat
  let bw := delayBramBitwidth D
  let lim := D - p.bramLatency - 1
  let onOff := Prim.onOff
  let hdl := onOff (!p.useDsp48)
  let counterParams : List (String × String) :=
    [("cnt_type", "Count Limited"), ("operation", "Up"), ("cnt_to", toString lim),
     ("start_count", "0"), ("cnt_by_val", "1"), ("en", onOff p.async), ("use_behavioral_HDL", hdl),
     ("n_bits", toString bw), ("bin_pt", "0"), ("use_rpm", onOff p.useDsp48),
     ("implementation", if p.useDsp48 then "DSP48" else "Fabric")]
  let ramLat := if p.async then 1 else p.bramLatency
  let ramParams : List (String × String) :=
    [("depth", toString (2 ^ bw)), ("initVector", "0"), ("distributed_mem", "Block RAM"),
     ("write_mode", "Read Before Write"), ("en", onOff p.async), ("optimize", "Area"),
     ("latency", toString ramLat)]
  let nDelays := if p.async then p.bramLatency - 1 else 0
  let blocks : List (DelayBramV × Prim) :=
    [(.din, .inport 1)] ++
    (if p.async then [(.en, .inport 2)]
     else [(.const, .constant { w := 1, bool := true } 1 "1")]) ++
    [(.counter, .lib "xbsIndex_r4/Counter" counterParams (if p.async then 1 else 0) 1
        (countLimitedSem bw lim p.async)),
     (.ram, .lib "xbsIndex_r4/Single Port RAM" ramParams (if p.async then 4 else 3) 1
        (spramSem (2 ^ bw) ramLat p.async))] ++
    (List.range nDelays).map (fun k => (.d (k + 1),
        .lib "xbsIndex_r4/Delay" [("latency", "1"), ("en", "on"), ("reg_retiming", "on")] 2 1
          delayEnSem)) ++
    -- async with bram_latency = 1: the delay loop runs zero times and `dout` is never drawn
    (if p.async ∧ nDelays = 0 then [] else [(.dout, .outport 1)])
  let wires : List (Wire DelayBramV) :=
    [⟨.counter, 1, .ram, 1⟩, ⟨.din, 1, .ram, 2⟩] ++
    (if p.async then [⟨.en, 1, .counter, 1⟩, ⟨.en, 1, .ram, 3⟩, ⟨.en, 1, .ram, 4⟩]
     else [⟨.const, 1, .ram, 3⟩]) ++
    (if p.async then
      (List.range nDelays).map (fun k => ⟨.en, 1, .d (k + 1), 2⟩) ++
      (List.range nDelays).map (fun k =>
        if k = 0 then ⟨.ram, 1, .d 1, 1⟩ else ⟨.d k, 1, .d (k + 1), 1⟩) ++
      (if nDelays = 0 then [] else [⟨.d nDelays, 1, .dout, 1⟩])
     else [⟨.ram, 1, .dout, 1⟩])
  return Netlist.mk blocks wires name

/-! ### bus_delay -/

inductive BusDelayV | din | en | misci | dinExpand | enExpand | del (k : ℕ) | dmisc | doutCompress
  | dout | misco
  deriving DecidableEq, Repr

structure BusDelayP where
  nBits : List ℤ := [8, 8]
  cmplx : Bool := false
  enable : Bool := false  -- the mask default; `bus_delay_init` lists `enable` as `on` in `defaults`, but the mask value wins
  latency : ℤ := -1  -- the mask default (the library block is saved in its "do nothing" state); `defaults` says 1
  misc : Bool := false
  regRetiming : Bool := true
  deriving Repr

/-- `latency` enable-gated one-cycle delays in series, all on the same `en` (input 2). -/
def delayEnLSem (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  (List.range L).foldl (fun acc _ => delayEnSem #[acc.getD 0 #[], ins.getD 1 #[]] T) (#[ins.getD 0 #[]])

/-- `bus_delay_init`: `din` → `bus_expand` (fields `n_bits`, doubled when `cmplx`) → one `Delay`
of `csp_latency` per field (enabled by the matching bit of `en`, itself split by a `bus_expand`)
→ `bus_create` → `dout`; `misci` → plain `Delay` → `misco`. `csp_latency = -1` draws nothing;
other negative latencies, and latency 0 with `enable`, are refused by the `Delay` mask.

The library block carries `csp_latency = -1` in its mask, so a `bus_delay` whose latency is never
set (as in a `dump_blocks.m` case that omits `csp_latency`) stays empty: that is the init
script's "default state, do nothing" path, not a dumper fault. The mask parameter values, not the
`defaults` cell, are what `get_var` reads once the mask has been evaluated. -/
def busDelay (p : BusDelayP) : Except String (Netlist BusDelayV) := do
  let name : BusDelayV → String
    | .din => "din" | .en => "en" | .misci => "misci" | .dinExpand => "din_expand"
    | .enExpand => "en_expand" | .del k => s!"del{k}" | .dmisc => "dmisc"
    | .doutCompress => "dout_compress" | .dout => "dout" | .misco => "misco"
  if p.latency = -1 then return Netlist.mk [] [] name
  let L := p.latency.toNat
  let nb := if p.cmplx then p.nBits.map (2 * ·) else p.nBits
  let len := nb.length
  -- the Xilinx `Delay` mask rejects the first `del1` (after `delete_lines`): a negative latency,
  -- or latency 0 with an enable port ("Latency must be a positive integer if an enable port is
  -- specified"); both reproduced in MATLAB (`cases_busdelay.json`)
  if len > 0 ∧ p.latency < 0 then
    throw s!"Delay: Latency is set to a value of {p.latency}, but the value must be greater than or equal to 0"
  if len > 0 ∧ p.enable ∧ L = 0 then
    throw "Delay: Latency must be a positive integer if an enable port is specified"
  let zeros : List ℤ := nb.map fun _ => 0
  let enPort := 2
  let miscPort := if p.enable then 3 else 2
  let delPrim : Prim := if p.enable then
      .lib "xbsIndex_r4/Delay" [("latency", toString L), ("en", "on"),
        ("reg_retiming", Prim.onOff p.regRetiming)] 2 1 (delayEnLSem L)
    else .delay L p.regRetiming
  let blocks : List (BusDelayV × Prim) :=
    [(.din, .inport 1)] ++ (if p.enable then [(.en, .inport enPort)] else []) ++
    (if p.misc then [(.misci, .inport miscPort)] else []) ++
    [(.dinExpand, debusPrim nb zeros zeros bracketNum)] ++
    (if p.enable then [(.enExpand, .lib "casper_library_flow_control/bus_expand"
      [("mode", "divisions of equal size"), ("outputNum", toString len), ("outputWidth", "1"),
       ("outputBinaryPt", "0"), ("outputArithmeticType", "2")] 1 len
      (Netlist.sem 64 (busExpand ⟨true, len, [1], [0], [2]⟩)))] else []) ++
    (List.range len).map (fun k => (.del (k + 1), delPrim)) ++
    (if p.misc then [(.dmisc, .delay L true)] else []) ++
    [(.doutCompress, bussifyPrim len), (.dout, .outport 1)] ++
    (if p.misc then [(.misco, .outport 2)] else [])
  let wires : List (Wire BusDelayV) :=
    [⟨.din, 1, .dinExpand, 1⟩] ++ (if p.enable then [⟨.en, 1, .enExpand, 1⟩] else []) ++
    (List.range len).map (fun k => ⟨.dinExpand, k + 1, .del (k + 1), 1⟩) ++
    (if p.enable then (List.range len).map (fun k => ⟨.enExpand, k + 1, .del (k + 1), 2⟩) else []) ++
    (if p.misc then [⟨.misci, 1, .dmisc, 1⟩, ⟨.dmisc, 1, .misco, 1⟩] else []) ++
    (List.range len).map (fun k => ⟨.del (k + 1), 1, .doutCompress, k + 1⟩) ++
    [⟨.doutCompress, 1, .dout, 1⟩]
  return Netlist.mk blocks wires name

end Casper.Blocks
