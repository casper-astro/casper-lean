/-
  `casper_library_downconverter/cosin` (`cosin_init.m`): a cos/sin lookup table.

  `theta` (unsigned `table_bits`) addresses a `2^table_bits`-point table covering `1/2^fraction`
  of a cycle; the table stores `1/2^store` of a cycle (`store ≥ fraction`, at most a quarter unless
  `store = fraction` is forced) and two address translators (`add_convert0/1`, drawn by
  `add_convert_init`) fold each output function (`cos`, `-sin`, `-cos`, `sin`) onto the stored
  quadrant(s), with a negate flag folded in by `invert0/1` (`invert_init`). Storage: a `ROM` of
  packed words `[out0 ; out1]` (`pack = on`, values from `gen_vals` + `doubles2unsigned`), or a
  `Dual Port RAM` read on both ports with the `initVector` expression string (`pack = off`,
  quantized by System Generator).

  Transcribed here: the top level, both sub-subsystems, `gen_vals`, `doubles2unsigned` (the two
  column case) and `c_to_ri` (static library block). Not modelled: `floating_point = on`.
-/
import CasperLean.Blocks.Bus

namespace Casper.Blocks

open Casper.HW Casper.Fixed

structure CosinP where
  output0 : String := "cos"
  output1 : String := "-sin"
  indepTheta : Bool := false
  /-- Initial phase as a fraction of a cycle (a double in MATLAB). -/
  phase : Float := 0
  fraction : ℕ := 3
  store : ℕ := 3
  tableBits : ℕ := 5
  nBits : ℕ := 18
  binPt : ℕ := 17
  bramLatency : ℕ := 2
  addLatency : ℕ := 1
  muxLatency : ℕ := 1
  negLatency : ℕ := 1
  convLatency : ℕ := 1
  pack : Bool := false
  /-- `BRAM` or `distributed RAM`. -/
  bram : String := "BRAM"
  misc : Bool := false
  deriving Repr

/-! ### Table values

`gen_vals(func, phase, table_bits, subset, ..)`: `func(phase*2π + k*π*2/2^table_bits)` for
`k = 0..subset-1`, in double precision (the init script's `pi` and operation order). `cos`/`sin`
are the C library's; MATLAB's may differ in the last bit, which only matters on an exact
rounding tie (none occur for these angles at the widths used). -/

def mpi : Float := 3.141592653589793

/-- `func(phase*(2*pi) + k*pi*2/(2^fcb))`. -/
def genVal (func : String) (phase : Float) (fcb k : ℕ) : Float :=
  let th := phase * (2 * mpi) + k.toFloat * mpi * 2 / (2 ^ fcb : ℕ).toFloat
  match func with
  | "sin" => th.sin | "cos" => th.cos | "-sin" => -th.sin | "-cos" => -th.cos | _ => 0

/-- `x*(2*pi)/(2^fcb)*k` as the `Dual Port RAM` `initVector` expression evaluates it. -/
def genValExpr (func : String) (phase : Float) (fcb k : ℕ) : Float :=
  let th := phase * (2 * mpi) + (2 * mpi) / (2 ^ fcb : ℕ).toFloat * k.toFloat
  match func with
  | "sin" => th.sin | "cos" => th.cos | "-sin" => -th.sin | "-cos" => -th.cos | _ => 0

/-- MATLAB `round` (half away from zero) of a double to an integer. -/
def roundAway (x : Float) : ℤ :=
  let r := x.round
  if r < 0 then -((-r).toUInt64.toNat : ℤ) else (r.toUInt64.toNat : ℤ)

/-- `doubles2unsigned` on one value: `round(x/step)*step`, saturate to the signed range of
`n`/`bp`, wrap negatives into `[0, 2^n)`, shift up: the raw bits. -/
def d2u (n bp : ℕ) (x : Float) : ℕ :=
  let q := roundAway (x * (2 ^ bp : ℕ).toFloat)
  let top : ℤ := 2 ^ (n - 1) - 1
  let bot : ℤ := -(2 ^ (n - 1))
  let sat := if q > top then top else if q < bot then bot else q
  toBits n sat

/-- System Generator's quantization of an `initVector` double to Signed `n`/`bp`: nearest, half
away from zero, saturated (validated in `sim_cosin_prim`: ROM and Dual Port RAM cases). -/
def sgQuant (n bp : ℕ) (x : Float) : ℕ := d2u n bp x

/-- `mat2str` of an integer row vector. -/
def mat2strRow (xs : List ℕ) : String :=
  match xs with
  | [x] => toString x
  | _ => "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-! ### `c_to_ri` (static library contents) -/

inductive CR | c | sliceRe | sliceIm | forceRe | forceIm | re | im
  deriving DecidableEq, Repr

def cToRi (n bp : ℕ) : Netlist CR where
  blocks := [(.c, .inport 1), (.sliceRe, .sliceU n 0 false), (.sliceIm, .sliceL n 0 false),
    (.forceRe, .reinterpret .signed bp), (.forceIm, .reinterpret .signed bp),
    (.re, .outport 1), (.im, .outport 2)]
  wires := [⟨.c, 1, .sliceRe, 1⟩, ⟨.c, 1, .sliceIm, 1⟩, ⟨.sliceRe, 1, .forceRe, 1⟩,
    ⟨.sliceIm, 1, .forceIm, 1⟩, ⟨.forceRe, 1, .re, 1⟩, ⟨.forceIm, 1, .im, 1⟩]
  name
    | .c => "c" | .sliceRe => "slice_re" | .sliceIm => "slice_im" | .forceRe => "force_re"
    | .forceIm => "force_im" | .re => "re" | .im => "im"

/-! ### `add_convert_init` -/

inductive AC | theta | pad | fluff | add | newAdd | quadrant | dirOff | addSub5 | lookup | concat
  | delay14 | convert2 | backwards | const4 | addSub | mux | delay13 | negate | invert | negOff
  | addSub1 | delay2 | misci | delay1 | misco
  deriving DecidableEq, Repr

def acName : AC → String
  | .theta => "theta" | .pad => "pad" | .fluff => "fluff" | .add => "add" | .newAdd => "new_add"
  | .quadrant => "quadrant" | .dirOff => "direction_offset" | .addSub5 => "AddSub5"
  | .lookup => "lookup" | .concat => "Concat" | .delay14 => "Delay14" | .convert2 => "Convert2"
  | .backwards => "backwards" | .const4 => "Constant4" | .addSub => "AddSub" | .mux => "Mux"
  | .delay13 => "Delay13" | .negate => "negate" | .invert => "invert" | .negOff => "negate_offset"
  | .addSub1 => "AddSub1" | .delay2 => "Delay2" | .misci => "misci" | .delay1 => "Delay1"
  | .misco => "misco"

/-- The `AddSub` blocks here leave `arith_type`, `quantization` and `overflow` at the library
defaults: Unsigned, Truncate, Wrap (MATLAB drawing). -/
def acAddSub (sub : Bool) (n lat : ℕ) : Prim := .addSub sub .unsigned n 0 .truncate .wrap lat

/-- Position of a function in the quadrant reference `{cos, -sin, -cos, sin}` (1-based `find`). -/
def quadIdx (f : String) : ℕ :=
  match f with | "cos" => 1 | "-sin" => 2 | "-cos" => 3 | "sin" => 4 | _ => 0

def addConvert (p : CosinP) (fcb addrBits lb : ℕ) (lookupFn output : String) :
    Except String (Netlist AC) := do
  let padBits := fcb - addrBits
  let diffBits := fcb - lb
  let base := quadIdx lookupFn
  let offset := quadIdx output
  if base = 0 ∨ offset = 0 then throw "add_convert_init.m: unknown function"
  let directionOffset := (offset + 4 - base) % 4
  let negateOffset := if diffBits = 2 ∧ (lookupFn = "cos" ∨ lookupFn = "-cos") then
      (directionOffset + 1) % 4 else directionOffset
  let mut blocks : List (AC × Prim) := [(.theta, .inport 1)]
  let mut wires : List (Wire AC) := []
  if padBits ≠ 0 then
    blocks := blocks ++ [(.pad, .constant { w := padBits } 0 "0"), (.fluff, .concat 2)]
    wires := wires ++ [⟨.theta, 1, .fluff, 2⟩, ⟨.pad, 1, .fluff, 1⟩]
  blocks := blocks ++ [(.add, .outport 2), (.newAdd, .sliceL lb 0 false)]
  -- address translation
  let src : AC := if padBits = 0 then .theta else .fluff
  if ¬(directionOffset = 0 ∧ diffBits = 0) then
    blocks := blocks ++ [(.quadrant, .sliceU 2 0 false),
      (.dirOff, .constant { w := 2 } directionOffset (toString directionOffset)),
      (.addSub5, acAddSub false 2 0), (.lookup, .sliceL (fcb - 2) 0 false), (.concat, .concat 2)]
    wires := wires ++ [⟨src, 1, .quadrant, 1⟩, ⟨.dirOff, 1, .addSub5, 1⟩, ⟨.quadrant, 1, .addSub5, 2⟩,
      ⟨src, 1, .lookup, 1⟩, ⟨.lookup, 1, .concat, 2⟩, ⟨.addSub5, 1, .concat, 1⟩,
      ⟨.concat, 1, .newAdd, 1⟩]
  else
    -- `diff_bits == 0` here, so `theta` feeds `new_add` directly
    wires := wires ++ [⟨.theta, 1, .newAdd, 1⟩]
  blocks := blocks ++ [(.delay14, .delay p.addLatency false),
    (.convert2, .xconvert .unsigned lb 0 .truncate .saturate p.convLatency)]
  wires := wires ++ [⟨.newAdd, 1, .delay14, 1⟩, ⟨.convert2, 1, .add, 1⟩]
  -- backwards (quarter cycle only)
  if diffBits = 2 then
    blocks := blocks ++ [(.backwards, .sliceL 1 0 true),
      (.const4, .constant { w := lb + 1 } (2 ^ lb) (toString (2 ^ lb : ℕ))),
      (.addSub, acAddSub true (lb + 1) p.addLatency), (.mux, .mux 2 p.muxLatency),
      (.delay13, .delay p.addLatency false)]
    wires := wires ++ [⟨.addSub5, 1, .backwards, 1⟩, ⟨.backwards, 1, .delay13, 1⟩,
      ⟨.newAdd, 1, .addSub, 2⟩, ⟨.const4, 1, .addSub, 1⟩, ⟨.delay13, 1, .mux, 1⟩,
      ⟨.delay14, 1, .mux, 2⟩, ⟨.addSub, 1, .mux, 3⟩, ⟨.mux, 1, .convert2, 1⟩]
  else
    blocks := blocks ++ [(.delay13, .delay p.muxLatency true)]
    wires := wires ++ [⟨.delay14, 1, .delay13, 1⟩, ⟨.delay13, 1, .convert2, 1⟩]
  -- invert logic chain
  blocks := blocks ++ [(.negate, .outport 1)]
  if diffBits ≠ 0 then
    blocks := blocks ++ [(.invert, .sliceU 1 0 true)]
    if negateOffset ≠ directionOffset then
      blocks := blocks ++ [(.negOff, .constant { w := 2 } negateOffset (toString negateOffset)),
        (.addSub1, acAddSub false 2 0)]
      wires := wires ++ [⟨.negOff, 1, .addSub1, 1⟩, ⟨.quadrant, 1, .addSub1, 2⟩, ⟨.addSub1, 1, .invert, 1⟩]
    else
      wires := wires ++ [⟨.addSub5, 1, .invert, 1⟩]
    blocks := blocks ++ [(.delay2, .delay (p.addLatency + p.muxLatency + p.convLatency) true)]
    wires := wires ++ [⟨.invert, 1, .delay2, 1⟩, ⟨.delay2, 1, .negate, 1⟩]
  else
    blocks := blocks ++ [(.invert, .constant { w := 1, bool := true } 0 "0")]
    wires := wires ++ [⟨.invert, 1, .negate, 1⟩]
  -- misc chain
  blocks := blocks ++ [(.misci, .inport 2),
    (.delay1, .delay (p.muxLatency + p.addLatency + p.convLatency) true), (.misco, .outport 3)]
  wires := wires ++ [⟨.misci, 1, .delay1, 1⟩, ⟨.delay1, 1, .misco, 1⟩]
  return Netlist.mk blocks wires acName

/-! ### `invert_init` (masked subsystem `invert0`/`invert1`) -/

inductive IV | negate | inp | misci | delay21 | delay20 | neg | mux | delay1 | out | misco
  deriving DecidableEq, Repr

def invertNl (p : CosinP) : Netlist IV where
  blocks := [(.negate, .inport 1), (.inp, .inport 2), (.misci, .inport 3),
    (.delay21, .delay p.negLatency true), (.delay20, .delay p.negLatency true),
    (.neg, .negate p.nBits p.binPt .saturate p.negLatency), (.mux, .mux 2 p.muxLatency),
    (.delay1, .delay (p.muxLatency + p.negLatency) true), (.out, .outport 1), (.misco, .outport 2)]
  wires := [⟨.misci, 1, .delay1, 1⟩, ⟨.negate, 1, .delay21, 1⟩, ⟨.inp, 1, .neg, 1⟩,
    ⟨.inp, 1, .delay20, 1⟩, ⟨.delay21, 1, .mux, 1⟩, ⟨.delay20, 1, .mux, 2⟩, ⟨.neg, 1, .mux, 3⟩,
    ⟨.mux, 1, .out, 1⟩, ⟨.delay1, 1, .misco, 1⟩]
  name
    | .negate => "negate" | .inp => "in" | .misci => "misci" | .delay21 => "Delay21"
    | .delay20 => "Delay20" | .neg => "Negate" | .mux => "mux" | .delay1 => "Delay1"
    | .out => "out" | .misco => "misco"

/-! ### Top level -/

inductive CS | theta | assert | theta2 | assert2 | misci | const4 | addConvert0 | terminator
  | addConvert1 | delay | rom | terminator4 | cToRi | lookup | const | const2 | const1 | const3
  | delay8 | delay10 | const5 | invert0 | invert1 | terminator1 | out0 | out1 | misco
  deriving DecidableEq, Repr

/-- The parameters after the init script's forcing (`store`, `pack`), the lookup functions, and the
table geometry: `(store, pack, lookup0, lookup1, full_cycle_bits, lookup_bits)`. -/
def cosinDerived (p : CosinP) : ℕ × Bool × String × String × ℕ × ℕ :=
  let store := if p.store < p.fraction ∨ (p.fraction ≤ 2 ∧ p.store > 2) then p.fraction else p.store
  let fcb := p.tableBits + p.fraction
  let (store, pack) := if fcb < 3 ∨ p.fraction > 2 ∨ p.phase != 0 then (p.fraction, true) else (store, p.pack)
  let (l0, l1) := if pack then (p.output0, p.output1)
    else if store = 0 ∨ store = 1 then ("cos", "cos") else ("sin", "sin")
  (store, pack, l0, l1, fcb, fcb - store)

/-- The packed ROM word for table entry `k`: `[out0 ; out1]`, each quantized by
`doubles2unsigned`. -/
def cosinRomWord (p : CosinP) (fcb k : ℕ) : ℕ :=
  let re := d2u p.nBits p.binPt (genVal p.output0 p.phase fcb k)
  let im := d2u p.nBits p.binPt (genVal p.output1 p.phase fcb k)
  re * 2 ^ p.nBits + im

def cosin (p : CosinP) : Except String (Netlist CS) := do
  let name : CS → String
    | .theta => "theta" | .assert => "assert" | .theta2 => "theta2" | .assert2 => "assert2"
    | .misci => "misci" | .const4 => "Constant4" | .addConvert0 => "add_convert0"
    | .terminator => "Terminator" | .addConvert1 => "add_convert1" | .delay => "Delay"
    | .rom => "ROM" | .terminator4 => "Terminator4" | .cToRi => "c_to_ri" | .lookup => "lookup"
    | .const => "Constant" | .const2 => "Constant2" | .const1 => "Constant1" | .const3 => "Constant3"
    | .delay8 => "Delay8" | .delay10 => "Delay10" | .const5 => "Constant5" | .invert0 => "invert0"
    | .invert1 => "invert1" | .terminator1 => "Terminator1"
    | .out0 => if p.output0 = p.output1 then p.output0 ++ "0" else p.output0
    | .out1 => if p.output0 = p.output1 then p.output1 ++ "1" else p.output1
    | .misco => "misco"
  if p.tableBits = 0 then
    return (Netlist.mk [] [] name).clean
  let (store, pack, lookup0, lookup1, fcb, lb) := cosinDerived p
  let thetaTy : Ty := { w := p.tableBits }
  let mut blocks : List (CS × Prim) := [(.theta, .inport 1), (.assert, .assertTy thetaTy)]
  let mut wires : List (Wire CS) := [⟨.theta, 1, .assert, 1⟩]
  let mut portN := 2
  if p.indepTheta then
    blocks := blocks ++ [(.theta2, .inport 2), (.assert2, .assertTy thetaTy)]
    wires := wires ++ [⟨.theta2, 1, .assert2, 1⟩]
    portN := 3
  if p.misc then
    blocks := blocks ++ [(.misci, .inport portN)]
  else
    blocks := blocks ++ [(.misci, .constant { w := 1 } 0 "0")]
  -- draw_basic_partial_cycle
  if fcb < 3 then
    throw "cosin_init.m: full_cycle_bits < 3 (draw_basic_partial_cycle draws nothing; add_line fails)"
  let subSem {ι : Type} [DecidableEq ι] (nl : Except String (Netlist ι)) := Netlist.sem 64 nl
  blocks := blocks ++ [(.const4, .constant { w := 1 } 0 "0"),
    (.addConvert0, .lib "SubSystem" [] 2 3 (subSem (addConvert p fcb p.tableBits lb lookup0 p.output0))),
    (.terminator, .sink "Terminator" []),
    (.addConvert1, .lib "SubSystem" [] 2 3 (subSem (addConvert p fcb p.tableBits lb lookup1 p.output1)))]
  wires := wires ++ [⟨.assert, 1, .addConvert0, 1⟩, ⟨.const4, 1, .addConvert0, 2⟩,
    ⟨.addConvert0, 3, .terminator, 1⟩, ⟨.misci, 1, .addConvert1, 2⟩,
    ⟨(if p.indepTheta then .assert2 else .assert), 1, .addConvert1, 1⟩]
  -- ROM setup
  blocks := blocks ++ [(.delay, .delay p.bramLatency true)]
  wires := wires ++ [⟨.addConvert1, 3, .delay, 1⟩]
  let dist := p.bram = "distributed RAM"
  if ¬dist ∧ p.bram ≠ "BRAM" then throw "cosin_init.m: unknown bram setting"
  let vecLen := 2 ^ lb
  let depthStr := s!"2^({lb})"
  let dataTy : Ty := { w := p.nBits, arith := .signed, bp := p.binPt }
  if pack then
    let words := (List.range vecLen).map (cosinRomWord p fcb)
    blocks := blocks ++ [(.rom, .rom vecLen p.bramLatency { w := 2 * p.nBits } words.toArray depthStr
        (mat2strRow words) dist),
      (.terminator4, .sink "Terminator" []),
      (.cToRi, .lib "casper_library_misc/c_to_ri" [("n_bits", toString p.nBits), ("bin_pt", toString p.binPt)]
        1 2 (Netlist.sem 64 (pure (cToRi p.nBits p.binPt) : Except String _)))]
    wires := wires ++ [⟨.addConvert0, 2, .rom, 1⟩, ⟨.addConvert1, 2, .terminator4, 1⟩, ⟨.rom, 1, .cToRi, 1⟩]
  else
    let phaseStr := if p.phase == 0 then "0" else toString p.phase  -- `num2str(phase)`; 0 here
    let initStr := s!"{lookup0}(({phaseStr}*(2*pi))+(2*pi)/(2^{fcb})*(0:(2^{lb})-1))"
    let init := (List.range vecLen).map fun k => sgQuant p.nBits p.binPt (genValExpr lookup0 p.phase fcb k)
    blocks := blocks ++ [(.lookup, .dualPortRam vecLen p.bramLatency dataTy init.toArray depthStr initStr dist),
      (.const, .constant dataTy 0 "0" (some "Signed (2's comp)")),
      (.const2, .constant { w := 1, bool := true } 0 "0")]
    wires := wires ++ [⟨.addConvert0, 2, .lookup, 1⟩, ⟨.addConvert1, 2, .lookup, 4⟩,
      ⟨.const, 1, .lookup, 2⟩, ⟨.const2, 1, .lookup, 3⟩]
    if ¬dist then
      -- the script writes `arith_type` `Signed`, stored as the one-space `Signed (2's comp)`
      blocks := blocks ++ [(.const1, .constant dataTy 0 "0" (some "Signed (2's comp)")),
        (.const3, .constant { w := 1, bool := true } 0 "0")]
      wires := wires ++ [⟨.const1, 1, .lookup, 5⟩, ⟨.const3, 1, .lookup, 6⟩]
  -- delays for the negate outputs, data manipulation before output
  let invParams := [("n_bits", toString p.nBits), ("bin_pt", toString p.binPt),
    ("neg_latency", toString p.negLatency), ("mux_latency", toString p.muxLatency)]
  let invSem := Netlist.sem 64 (pure (invertNl p) : Except String _)
  blocks := blocks ++ [(.delay8, .delay p.bramLatency true), (.delay10, .delay p.bramLatency true),
    (.const5, .constant { w := 1 } 0 "0"), (.invert0, .lib "SubSystem" invParams 3 2 invSem),
    (.invert1, .lib "SubSystem" invParams 3 2 invSem), (.terminator1, .sink "Terminator" [])]
  let (src0, src1) : (CS × ℕ) × (CS × ℕ) := if pack then ((.cToRi, 1), (.cToRi, 2)) else ((.lookup, 1), (.lookup, 2))
  wires := wires ++ [⟨.addConvert1, 1, .delay8, 1⟩, ⟨.addConvert0, 1, .delay10, 1⟩,
    ⟨.delay10, 1, .invert0, 1⟩, ⟨.const5, 1, .invert0, 3⟩, ⟨src0.1, src0.2, .invert0, 2⟩,
    ⟨.delay8, 1, .invert1, 1⟩, ⟨src1.1, src1.2, .invert1, 2⟩, ⟨.invert0, 2, .terminator1, 1⟩,
    ⟨.delay, 1, .invert1, 3⟩]
  -- output ports
  blocks := blocks ++ [(.out0, .outport 1), (.out1, .outport 2)] ++
    (if p.misc then [(.misco, .outport 3)] else [(.misco, .sink "Terminator" [])])
  wires := wires ++ [⟨.invert0, 1, .out0, 1⟩, ⟨.invert1, 1, .out1, 1⟩, ⟨.invert1, 2, .misco, 1⟩]
  let _ := store
  return (Netlist.mk blocks wires name).clean

/-- The sub-subsystem drawings, by name, for comparison with MATLAB (`add_convert0/1`,
`invert0/1`): the top-level `cosin` dump is one level deep. -/
def cosinSubs (p : CosinP) : List (String × Except String (Netlist AC)) × List (String × Netlist IV) :=
  let (_, _, l0, l1, fcb, lb) := cosinDerived p
  if p.tableBits = 0 ∨ fcb < 3 then ([], [])
  else ([("add_convert0", addConvert p fcb p.tableBits lb l0 p.output0),
         ("add_convert1", addConvert p fcb p.tableBits lb l1 p.output1)],
        [("invert0", invertNl p), ("invert1", invertNl p)])

/-- Total latency from `theta` to the outputs. -/
def cosinLatency (p : CosinP) : ℕ :=
  p.addLatency + p.muxLatency + p.convLatency + p.bramLatency + p.negLatency + p.muxLatency

/-- `cosin` as a library block meaning (for `coeff_gen`), from its mask parameter strings. -/
def cosinOfParams (get : String → Option String) : Except String CosinP := do
  let nat (k : String) (d : ℕ) : ℕ := ((get k).bind String.toNat?).getD d
  let dflt : CosinP := {}
  let phaseStr := (get "phase").getD "0"
  -- `phase` is a decimal fraction of a cycle (e.g. `0.125`); parse it as a double
  let phase : Float :=
    match phaseStr.splitOn "." with
    | [i, f] => (i.toNat?.getD 0).toFloat + (f.toNat?.getD 0).toFloat / (10 ^ f.length : ℕ).toFloat
    | _ => (phaseStr.toNat?.getD 0).toFloat
  return { dflt with
    output0 := (get "output0").getD dflt.output0
    output1 := (get "output1").getD dflt.output1
    indepTheta := get "indep_theta" == some "on"
    phase := phase
    fraction := nat "fraction" dflt.fraction
    store := nat "store" dflt.store
    tableBits := nat "table_bits" dflt.tableBits
    nBits := nat "n_bits" dflt.nBits
    binPt := nat "bin_pt" dflt.binPt
    bramLatency := nat "bram_latency" dflt.bramLatency
    addLatency := nat "add_latency" dflt.addLatency
    muxLatency := nat "mux_latency" dflt.muxLatency
    negLatency := nat "neg_latency" dflt.negLatency
    convLatency := nat "conv_latency" dflt.convLatency
    pack := get "pack" == some "on"
    bram := (get "bram").getD dflt.bram
    misc := get "misc" == some "on" }

end Casper.Blocks
