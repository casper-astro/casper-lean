/- `biplex_cplx_unscrambler_init.m` at
casper-astro/mlib_devel 0b8150e7eac330f9a32a30974579a92c6bc01218,
SHA-256 894dccc6120ace7ab525a42413c5c57d79b10d0e299ae10d996b5fd66f665d05.

Both barrel children use the actual n_inputs=1 generated drawing. Both reorder
children execute the existing `reorder` transcription with the exact source maps;
that transcription's nested primitives have their existing semantics and the
separate ideal-model-to-Netlist.run bridge is not claimed here. The source does
not set the synchronous Constant's `const` mask, so its effective Boolean value
is supplied explicitly in `syncEnableDefault`. This makes the reused/default
library state boundary visible. No new Simulink validation is claimed.
-/
import CasperLean.Blocks.BiplexCplxUnscramblerBarrel
import CasperLean.Blocks.BitReverseProofs
import CasperLean.Blocks.Reorder

namespace Casper.Blocks
open Casper.HW

/-- Source mask defaults; `syncEnableDefault` is the effective unspecified
Constant mask from the reused/default library block, not a source assignment. -/
structure BiplexCplxUnscramblerP where
  FFTSize : ℕ := 2
  bramLatency : ℕ := 2
  coeffsBitLimit : ℕ := 8
  async : Bool := false
  syncEnableDefault : Bool := true
  deriving Repr

inductive BiplexCplxUnscramblerV
  | even | odd | sync | en
  | counter | constant1 | relational | convert | barrel
  | reorder | reorder1 | term0
  | constant2 | counter1 | relational1 | convert1 | barrel1
  | pol1 | pol2 | syncOut | valid | term1 | term2 | enableConst
  deriving DecidableEq, Repr

def biplexCplxUnscramblerName : BiplexCplxUnscramblerV → String
  | .even => "even" | .odd => "odd" | .sync => "sync" | .en => "en"
  | .counter => "Counter" | .constant1 => "Constant1" | .relational => "Relational"
  | .convert => "Convert" | .barrel => "barrel_switcher" | .reorder => "reorder"
  | .reorder1 => "reorder1" | .term0 => "T0" | .constant2 => "Constant2"
  | .counter1 => "Counter1" | .relational1 => "Relational1" | .convert1 => "Convert1"
  | .barrel1 => "barrel_switcher1" | .pol1 => "pol1" | .pol2 => "pol2"
  | .syncOut => "sync_out" | .valid => "dvalid" | .term1 => "T1" | .term2 => "T2"
  | .enableConst => "Constant"

/-- Source's bit_reverse(0:2^(FFTSize-1)-1, FFTSize-1). -/
def bcuHalfMap (p : BiplexCplxUnscramblerP) : List ℤ :=
  (List.range (2^(p.FFTSize-1))).map fun i => reverseBits (p.FFTSize-1) i

def bcuMap (p : BiplexCplxUnscramblerP) (second : Bool) : List ℤ :=
  let m := bcuHalfMap p
  let hi := m.map fun x => x+((2^(p.FFTSize-1) : ℕ) : ℤ)
  if second then hi ++ m else m ++ hi

/-- Source map-storage threshold and its special multi-BRAM latency. -/
def bcuBramMap (p : BiplexCplxUnscramblerP) : Bool :=
  2^(p.FFTSize-1)*(p.FFTSize-1) ≥ 2^p.coeffsBitLimit

def bcuMapLatency (p : BiplexCplxUnscramblerP) : ℕ :=
  if bcuBramMap p then if p.FFTSize-1>11 then 3 else 2 else 0

def bcuReorderParams (p : BiplexCplxUnscramblerP) (second : Bool) : ReorderP :=
  { map:=bcuMap p second, bramLatency:=p.bramLatency,
    mapLatency:=bcuMapLatency p, bramMap:=bcuBramMap p }

def bcuBarrelPrim (p : BiplexCplxUnscramblerP) : Prim :=
  .lib "casper_library_reorder/barrel_switcher"
    [("n_inputs","1"),("async",Prim.onOff p.async)]
    (if p.async then 5 else 4) (if p.async then 4 else 3)
    (Netlist.sem 64 (biplexBarrel p.async))

def bcuReorderPrim (p : BiplexCplxUnscramblerP) (second : Bool) : Prim :=
  .lib "casper_library_reorder/reorder"
    [("map",mat2str (bcuMap p second)),("bram_latency","bram_latency"),
      ("map_latency",toString (bcuMapLatency p)),("bram_map",Prim.onOff (bcuBramMap p))]
    3 3 (Netlist.sem 64 (reorder (bcuReorderParams p second)))

def bcuCounter (p : BiplexCplxUnscramblerP) : Prim :=
  .counter {w:=p.FFTSize,rst:=true,en:=p.async}

def bcuThreshold (p : BiplexCplxUnscramblerP) : Prim :=
  .constant {w:=p.FFTSize} (2^(p.FFTSize-1)) "2^(FFTSize-1)"

def bcuConvert : Prim := .xconvert .unsigned 1 0 .truncate .wrap 0

def bcuEnableConstant (p : BiplexCplxUnscramblerP) : Prim :=
  .constant {w:=1,bool:=true} (if p.syncEnableDefault then 1 else 0)
    (if p.syncEnableDefault then "1" else "0")

/-- Source creation and physical wiring order before cleanup. -/
def biplexCplxUnscramblerRaw (p : BiplexCplxUnscramblerP) : Netlist BiplexCplxUnscramblerV :=
  ⟨[(.even,.inport 1),(.odd,.inport 2),(.sync,.inport 3)] ++
    (if p.async then [(.en,.inport 4)] else []) ++
    [(.counter,bcuCounter p),(.constant1,bcuThreshold p),(.relational,.relational "a<=b" 0),
     (.convert,bcuConvert),(.barrel,bcuBarrelPrim p),(.reorder,bcuReorderPrim p false),
     (.reorder1,bcuReorderPrim p true),(.term0,.sink "Terminator" []),
     (.constant2,bcuThreshold p),(.counter1,bcuCounter p),(.relational1,.relational "a<=b" 0),
     (.convert1,bcuConvert),(.barrel1,bcuBarrelPrim p),(.pol1,.outport 1),(.pol2,.outport 2),
     (.syncOut,.outport 3)] ++
    (if p.async then [(.valid,.outport 4)] else
      [(.term1,.sink "Terminator" []),(.term2,.sink "Terminator" []),(.enableConst,bcuEnableConstant p)]),
   [⟨.sync,1,.counter,1⟩,⟨.counter,1,.relational,2⟩,⟨.constant1,1,.relational,1⟩,
    ⟨.relational,1,.convert,1⟩,⟨.even,1,.barrel,3⟩,⟨.odd,1,.barrel,4⟩,
    ⟨.sync,1,.barrel,2⟩,⟨.convert,1,.barrel,1⟩] ++
    (if p.async then [⟨.en,1,.counter,2⟩,⟨.en,1,.barrel,5⟩] else []) ++
    [⟨.reorder1,1,.term0,1⟩,⟨.barrel,1,.reorder,1⟩,⟨.barrel,1,.reorder1,1⟩,
     ⟨.barrel,2,.reorder,3⟩,⟨.barrel,3,.reorder1,3⟩,
     ⟨.reorder,1,.counter1,1⟩,⟨.reorder,1,.barrel1,2⟩,
     ⟨.reorder,3,.barrel1,3⟩,⟨.reorder1,3,.barrel1,4⟩,
     ⟨.constant2,1,.relational1,1⟩,⟨.counter1,1,.relational1,2⟩,
     ⟨.relational1,1,.convert1,1⟩,⟨.convert1,1,.barrel1,1⟩,
     ⟨.barrel1,2,.pol1,1⟩,⟨.barrel1,3,.pol2,1⟩,⟨.barrel1,1,.syncOut,1⟩] ++
    (if p.async then
      [⟨.barrel,4,.reorder,2⟩,⟨.barrel,4,.reorder1,2⟩,
       ⟨.reorder,2,.counter1,2⟩,⟨.reorder1,2,.barrel1,5⟩,⟨.barrel1,4,.valid,1⟩]
     else [⟨.reorder1,2,.term1,1⟩,⟨.reorder,2,.term2,1⟩,
       ⟨.enableConst,1,.reorder,2⟩,⟨.enableConst,1,.reorder1,2⟩]),
   biplexCplxUnscramblerName⟩

/-- Nonempty source branch with generated reorder children. The zero-size
branch deletes wires in the prior drawing and is explicitly outside this
state-free model, rather than claiming a particular cleanup of prior state. -/
def biplexCplxUnscrambler (p : BiplexCplxUnscramblerP) : Except String (Netlist BiplexCplxUnscramblerV) := do
  if p.FFTSize=0 then throw "model domain: zero-size cleanup depends on prior drawing"
  let _ ← reorder (bcuReorderParams p false)
  let _ ← reorder (bcuReorderParams p true)
  pure (biplexCplxUnscramblerRaw p).clean

end Casper.Blocks
