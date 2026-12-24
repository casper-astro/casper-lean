/-
  Netlists, as CASPER init scripts draw them.

  An init script (`*_init.m`) draws a subsystem out of Xilinx System Generator primitives
  (`xbsIndex_r4/...`), Simulink ports, and other CASPER blocks. We transcribe each init script
  into a Lean function that returns the same drawing as a `Netlist`:

  * `Prim`: the primitives we use, with their parameters as typed values.
  * `Prim.kind`, `Prim.params`: the block's library path and parameter strings exactly as
    Simulink stores them. These are compared against drawings dumped from MATLAB
    (`validation/`), which is how we check that a transcription is faithful.
  * `Netlist.eval`: what the drawing computes, cycle by cycle, under SysGen's rules for each
    primitive (`Prim.evalComb`).

  Block identities are a structured type `ι` chosen per block (e.g. `slice k`), so proofs can
  reason about them; `Netlist.name` renders them to the names the init script uses.
-/
import CasperLean.Core.Fixed
import CasperLean.Core.WireType

namespace Casper.HW

open Casper.Fixed

/-- `Logical` block functions. -/
inductive LogicFn | and | or | xor | nand | nor | xnor
  deriving DecidableEq, Repr

def LogicFn.str : LogicFn → String
  | .and => "AND" | .or => "OR" | .xor => "XOR" | .nand => "NAND" | .nor => "NOR" | .xnor => "XNOR"

def quantStr : Quant → String
  | .truncate => "Truncate" | .roundInf => "Round  (unbiased: +/- Inf)"
  | .roundEven => "Round  (unbiased: Even Values)" | .roundZero => "Round  (unbiased: Zero)"
  | .roundOdd => "Round  (unbiased: Odd Values)" | .roundUp => "Round  (biased: Up)"
  | .roundDown => "Round  (biased: Down)"

def ovfStr : Ovf → String
  | .wrap => "Wrap" | .saturate => "Saturate"

/-- A free-running `Counter`: width `w` (unsigned), direction, step (`cnt_by_val`), start value,
and which of the optional ports it has. Ports in order: `load`, `din`, `rst`, `en`. -/
structure CounterCfg where
  w : ℕ
  up : Bool := true
  step : ℕ := 1
  start : ℕ := 0
  load : Bool := false
  rst : Bool := false
  en : Bool := false
  deriving DecidableEq, Repr

/-- The primitives init scripts draw, with the parameters that matter. -/
inductive Prim
  /-- Simulink `Inport` with port number. -/
  | inport (port : ℕ)
  /-- Simulink `Outport` with port number. -/
  | outport (port : ℕ)
  /-- `Slice`, mode "Upper Bit Location + Width" relative to "MSB of Input": the `nbits` bits
  whose top bit is `bit1` from the MSB (`bit1 ≤ 0`). -/
  | sliceU (nbits : ℕ) (bit1 : ℤ) (boolOut : Bool)
  /-- `Slice`, mode "Lower Bit Location + Width" relative to "LSB of Input" (bit `bit0` up), or
  with `fromMSB` relative to "MSB of Input" (lowest bit at `W - 1 + bit0`). -/
  | sliceL (nbits : ℕ) (bit0 : ℤ) (boolOut : Bool) (fromMSB : Bool := false)
  /-- `Slice`, mode "Two Bit Locations", top bit `bit1` relative to "MSB of Input" (bit
  `W - 1 + bit1`) down to bit `bit0` relative to "LSB of Input"; unsigned output. -/
  | sliceT (bit1 bit0 : ℤ)
  /-- `Reinterpret` forcing both arithmetic type and binary point. Bits are unchanged. -/
  | reinterpret (arith : Arith) (bp : ℤ)
  /-- `Reinterpret` forcing only the binary point. -/
  | reinterpretBp (bp : ℤ)
  /-- `Concat` with `n` inputs; input 1 lands in the most significant bits. -/
  | concat (n : ℕ)
  /-- `Delay` of `latency` cycles (power-up value 0). -/
  | delay (latency : ℕ) (retiming : Bool)
  /-- `Constant` of type `ty` with raw value `raw` (saturated into the type); `str` is the `const` parameter as drawn, and
  `arithTxt` the `arith_type` string when a script writes a nonstandard spelling (e.g.
  `coeff_gen_init.m`'s one-space `Signed (2's comp)`). -/
  | constant (ty : Ty) (raw : ℤ) (str : String) (arithTxt : Option String := none)
  /-- `Logical` with `n` inputs, full precision (bitwise on equal types). -/
  | logical (fn : LogicFn) (n : ℕ) (latency : ℕ)
  /-- `Inverter` (bitwise NOT). -/
  | inverter (latency : ℕ)
  /-- Xilinx `Convert` to `arith`/`n`/`bp`. -/
  | xconvert (arith : Arith) (n : ℕ) (bp : ℤ) (q : Quant) (o : Ovf) (latency : ℕ)
  /-- `AddSub` (addition) with user-defined output precision. -/
  | addUser (arith : Arith) (n : ℕ) (bp : ℤ) (q : Quant) (o : Ovf) (latency : ℕ)
  /-- `AddSub` in mode Addition or Subtraction (`sub`) with user-defined output precision. -/
  | addSub (sub : Bool) (arith : Arith) (n : ℕ) (bp : ℤ) (q : Quant) (o : Ovf) (latency : ℕ)
  /-- `Scale` by `2^sf`: the binary point moves down by `sf`, bits unchanged. -/
  | scale (sf : ℤ)
  /-- `Mux` with `n` data inputs after the select input (latency `latency`). -/
  | mux (n : ℕ) (latency : ℕ)
  /-- `Relational` comparison (`mode` as drawn, e.g. `a!=b`), Boolean output. -/
  | relational (mode : String) (latency : ℕ)
  /-- `Mult`, full precision: the exact product (widths and binary points add). -/
  | mult (latency : ℕ) (behavioral embedded : Bool)
  /-- `Mult` with user-defined output precision: the exact product quantized (`q`) to `bp` and
  fitted (`o`) into `arith`/`n`. -/
  | multUser (arith : Arith) (n : ℕ) (bp : ℤ) (q : Quant) (o : Ovf) (latency : ℕ)
      (behavioral embedded : Bool)
  /-- `Negate` with user-defined output precision (Signed, quantization Truncate): `-x`
  truncated to `bp` and fitted (`o`) into `n` bits. -/
  | negate (n : ℕ) (bp : ℤ) (o : Ovf) (latency : ℕ)
  /-- `AddSub`, full precision: the exact sum or difference (`sub`). -/
  | addFull (sub : Bool) (latency : ℕ)
  /-- `AddSub` (addition) full precision as `adder_tree` draws it: `use_behavioral_HDL`
  `behavioral`, `hw_selection` `hw`, no enable. Same meaning as `addFull false`. -/
  | addTree (latency : ℕ) (behavioral : Bool) (hw : String)
  /-- `Register` without enable or reset (power-up value 0): a one-cycle delay. -/
  | register
  /-- `Counter` (free running). Its output is the count, `start` at power-up. Each cycle: `rst`
  sets it to `start`; otherwise, with `en` high (or no `en` port), `load` loads `din` and else it
  counts by `step` (mod `2^w`); with `en` low it holds. -/
  | counter (c : CounterCfg)
  /-- `Register` with optional reset and enable ports (inputs `d`, `rst`, `en`) and power-up value
  `init`. Reset takes effect whatever `en` is. -/
  | regRE (rst en : Bool) (init : ℤ)
  /-- `Shift` with full precision: the bits move `k` places (`left` or right) within the input's
  type; bits shifted out are lost. -/
  | shift (left : Bool) (k : ℕ) (latency : ℕ)
  /-- `Mux` with user-defined precision: the selected input converted (truncate, wrap) to
  `arith`/`n`/`bp`. -/
  | muxUser (n : ℕ) (latency : ℕ) (arith : Arith) (w : ℕ) (bp : ℤ)
  /-- A value from outside the fabric, input stream `n` of the subsystem (beyond its inports), e.g. a
  software register written by the processor; drawn as `ref` with `params`, of type `ty`. -/
  | ext (n : ℕ) (ty : Ty) (ref : String) (params : List (String × String))
  /-- A sink observed from outside (e.g. a shared BRAM's write port, a software register read by the
  processor): drawn as `ref`; its `nin` input streams are reported as outports `base..`. It has
  `nout` output ports, which carry nothing. -/
  | tap (base : ℕ) (ref : String) (params : List (String × String)) (nin nout : ℕ)
  /-- A sink: `Terminator`, `Goto` and the like. -/
  | sink (ref : String) (params : List (String × String))
  /-- A block without ports that does nothing (e.g. `xbsReplacements_r4/Warning`). -/
  | inert (ref : String)
  /-- `ROM` with a static power-up output (reorder's `current_map` loop): the words `tbl`
  (`depth = tbl.length`), output type `ty` (`n_bits`, `arith_type`, `bin_pt`), output register
  latency `latency`; `ps` are its parameters as drawn. `dout[t] = tbl[addr[t - latency] mod depth]`,
  0 while `t < latency`. Unlike `rom` its power-up output needs no input (its type is a
  parameter), which lets a feedback loop through it start at cycle 0. -/
  | romLoop (tbl : List ℕ) (ty : Ty) (latency : ℕ) (ps : List (String × String))
  /-- `ROM`: `depth` words of type `ty` with contents `init` (raw bits, `initStr` as the
  `initVector` parameter is drawn, `depthStr` the `depth` parameter), read at the unsigned integer
  address input and registered `latency` times (power-up value 0); `dist` selects distributed
  memory. The address must be below `depth`. -/
  | rom (depth latency : ℕ) (ty : Ty) (init : Array ℕ) (depthStr initStr : String) (dist : Bool)
  /-- `Assert` with an explicit type (`assert_type` on, `type_source` Explicitly): the input passes
  through and must have type `ty` (a mismatch is a simulation error). -/
  | assertTy (ty : Ty)
  /-- Another library block, by path, mask parameters, number of input/output ports, and its
  meaning `sem ins T`: from the input streams `ins[j][t]` (port `j+1`, cycles `0..T`) the
  output streams, indexed the same way (from its own transcription; its drawing is checked
  separately). -/
  | lib (ref : String) (params : List (String × String)) (nin nout : ℕ)
      (sem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))

namespace Prim

def onOff (b : Bool) : String := if b then "on" else "off"

def arithStr : Arith → String
  | .unsigned => "Unsigned"
  | .signed => "Signed  (2's comp)"

/-- Library path (or Simulink `BlockType` for ports), as in the MATLAB dump. -/
def kind : Prim → String
  | inport _ => "Inport"
  | outport _ => "Outport"
  | sliceU .. | sliceL .. | sliceT .. => "xbsIndex_r4/Slice"
  | reinterpret .. | reinterpretBp _ => "xbsIndex_r4/Reinterpret"
  | concat _ => "xbsIndex_r4/Concat"
  | delay .. => "xbsIndex_r4/Delay"
  | constant .. => "xbsIndex_r4/Constant"
  | logical .. => "xbsIndex_r4/Logical"
  | inverter .. => "xbsIndex_r4/Inverter"
  | xconvert .. => "xbsIndex_r4/Convert"
  | addUser .. | addSub .. => "xbsIndex_r4/AddSub"
  | scale _ => "xbsIndex_r4/Scale"
  | mux .. => "xbsIndex_r4/Mux"
  | relational .. => "xbsIndex_r4/Relational"
  | register => "xbsIndex_r4/Register"
  | mult .. | multUser .. => "xbsIndex_r4/Mult"
  | negate .. => "xbsIndex_r4/Negate"
  | addFull .. | addTree .. => "xbsIndex_r4/AddSub"
  | counter _ => "xbsIndex_r4/Counter"
  | regRE .. => "xbsIndex_r4/Register"
  | shift .. => "xbsIndex_r4/Shift"
  | muxUser .. => "xbsIndex_r4/Mux"
  | inert ref | ext _ _ ref _ | tap _ ref .. | sink ref _ => ref
  | romLoop .. => "xbsIndex_r4/ROM"
  | lib ref .. => ref
  | rom .. => "xbsIndex_r4/ROM"
  | assertTy _ => "xbsIndex_r4/Assert"

/-- The parameters as Simulink stores them (only those the transcription vouches for). -/
def params : Prim → List (String × String)
  | inport p | outport p => [("Port", toString p)]
  | sliceU n b1 bo => [("mode", "Upper Bit Location + Width"), ("base1", "MSB of Input"),
      ("nbits", toString n), ("bit1", toString b1), ("boolean_output", onOff bo)]
  | sliceL n b0 bo m => [("mode", "Lower Bit Location + Width"),
      ("base0", if m then "MSB of Input" else "LSB of Input"),
      ("nbits", toString n), ("bit0", toString b0), ("boolean_output", onOff bo)]
  | sliceT b1 b0 => [("mode", "Two Bit Locations"), ("base1", "MSB of Input"),
      ("base0", "LSB of Input"), ("bit1", toString b1), ("bit0", toString b0)]
  | reinterpretBp bp => [("force_arith_type", "off"), ("force_bin_pt", "on"), ("bin_pt", toString bp)]
  | reinterpret a bp => [("force_arith_type", "on"), ("arith_type", arithStr a),
      ("force_bin_pt", "on"), ("bin_pt", toString bp)]
  | concat n => [("num_inputs", toString n)]
  | delay l r => [("latency", toString l), ("reg_retiming", onOff r)]
  | constant ty _ str atxt => [("const", str),
      ("arith_type", if ty.bool then "Boolean" else atxt.getD (arithStr ty.arith))] ++
      (if ty.bool then [] else [("n_bits", toString ty.w), ("bin_pt", toString ty.bp)])
  | logical fn n l => [("logical_function", fn.str), ("inputs", toString n),
      ("latency", toString l), ("precision", "Full")]
  | inverter l => [("latency", toString l)]
  | xconvert a n bp q o l => [("arith_type", arithStr a), ("n_bits", toString n),
      ("bin_pt", toString bp), ("quantization", quantStr q), ("overflow", ovfStr o),
      ("latency", toString l)]
  | addUser a n bp q o l => [("mode", "Addition"), ("precision", "User Defined"),
      ("arith_type", arithStr a), ("n_bits", toString n), ("bin_pt", toString bp),
      ("quantization", quantStr q), ("overflow", ovfStr o), ("latency", toString l)]
  | addSub sub a n bp q o l => [("mode", if sub then "Subtraction" else "Addition"),
      ("precision", "User Defined"),
      ("arith_type", arithStr a), ("n_bits", toString n), ("bin_pt", toString bp),
      ("quantization", quantStr q), ("overflow", ovfStr o), ("latency", toString l)]
  | scale sf => [("scale_factor", toString sf)]
  | mux n l => [("inputs", toString n), ("latency", toString l)]
  | relational m l => [("mode", m), ("latency", toString l)]
  | register => [("en", "off"), ("rst", "off"), ("init", "0")]
  | mult l b e => [("latency", toString l), ("precision", "Full"), ("en", "off"),
      ("use_behavioral_HDL", onOff b), ("use_embedded", onOff e)]
  | multUser a n bp q o l b e => [("latency", toString l), ("precision", "User Defined"),
      ("arith_type", arithStr a), ("n_bits", toString n), ("bin_pt", toString bp),
      ("quantization", quantStr q), ("overflow", ovfStr o), ("en", "off"),
      ("use_behavioral_HDL", onOff b), ("use_embedded", onOff e)]
  | negate n bp o l => [("precision", "User Defined"), ("arith_type", arithStr .signed),
      ("n_bits", toString n), ("bin_pt", toString bp), ("quantization", "Truncate"),
      ("overflow", ovfStr o), ("latency", toString l)]
  | addFull sub l => [("mode", if sub then "Subtraction" else "Addition"), ("precision", "Full"),
      ("latency", toString l), ("en", "off"), ("pipelined", "on"), ("use_behavioral_HDL", "on"),
      ("use_rpm", "on")]
  | addTree l b hw => [("mode", "Addition"), ("precision", "Full"), ("latency", toString l),
      ("en", "off"), ("pipelined", "on"), ("use_behavioral_HDL", onOff b), ("use_rpm", "on"),
      ("hw_selection", hw)]
  | counter c => [("cnt_type", "Free Running"), ("operation", if c.up then "Up" else "Down"),
      ("n_bits", toString c.w), ("arith_type", "Unsigned"), ("bin_pt", "0"),
      ("start_count", toString c.start), ("cnt_by_val", toString c.step),
      ("load_pin", onOff c.load), ("en", onOff c.en), ("rst", onOff c.rst)]
  | regRE r e i => [("rst", onOff r), ("en", onOff e), ("init", toString i)]
  | shift l k lat => [("shift_dir", if l then "Left" else "Right"), ("shift_bits", toString k),
      ("latency", toString lat), ("precision", "Full")]
  | muxUser n l a w bp => [("inputs", toString n), ("latency", toString l),
      ("precision", "User Defined"), ("arith_type", arithStr a), ("n_bits", toString w),
      ("bin_pt", toString bp), ("quantization", "Truncate"), ("overflow", "Wrap")]
  | inert _ => []
  | ext _ _ _ ps | tap _ _ ps .. | sink _ ps => ps
  | romLoop _ _ _ ps => ps
  | lib _ ps .. => ps
  | rom _ l ty _ ds is d => [("depth", ds), ("initVector", is), ("latency", toString l),
      ("arith_type", arithStr ty.arith), ("n_bits", toString ty.w), ("bin_pt", toString ty.bp),
      ("distributed_mem", if d then "Distributed memory" else "Block RAM")]
  | assertTy ty => [("assert_type", "on"), ("type_source", "Explicitly"),
      ("arith_type", arithStr ty.arith), ("n_bits", toString ty.w), ("bin_pt", toString ty.bp)]

/-- Number of data inputs. -/
def arity : Prim → ℕ
  | inport _ | constant .. | inert _ | ext .. => 0
  | outport _ | sliceU .. | sliceL .. | sliceT .. | reinterpret .. | reinterpretBp _ | delay .. | inverter _
  | xconvert .. | scale _ | register | shift .. | sink .. | negate .. | rom .. | assertTy _ | romLoop .. => 1
  | counter c => (if c.rst then 1 else 0) + (if c.load then 2 else 0) + (if c.en then 1 else 0)
  | regRE r e _ => 1 + (if r then 1 else 0) + (if e then 1 else 0)
  | muxUser n .. => n + 1
  | tap _ _ _ nin _ => nin
  | concat n | logical _ n _ => n
  | addUser .. | addSub .. | relational .. | mult .. | multUser .. | addFull .. | addTree .. => 2
  | mux n _ => n + 1
  | lib _ _ nin _ _ => nin

/-- Latency of the primitives with an output register (`Delay` is handled separately). -/
def latency : Prim → ℕ
  | logical _ _ l | inverter l | xconvert _ _ _ _ _ l | addUser _ _ _ _ _ l
  | addSub _ _ _ _ _ _ l | mux _ l | relational _ l => l
  | register => 1
  | mult l _ _ | addFull _ l | addTree l _ _ | shift _ _ l | muxUser _ l .. => l
  | multUser _ _ _ _ _ l _ _ | negate _ _ _ l => l
  | rom _ l .. => l
  | romLoop _ _ l _ => l
  | _ => 0

/-- Number of output ports. -/
def outPorts : Prim → ℕ
  | outport _ | inert _ | sink .. => 0
  | lib _ _ _ nout _ | tap _ _ _ _ nout => nout
  | _ => 1

/-- Concat accepts unsigned integers and Booleans. -/
def concatOk (v : TV) : Bool := v.ty.bool || (v.ty.arith == .unsigned && v.ty.bp == 0)

/-- Output type of a slice. -/
def sliceTy (n : ℕ) (bo : Bool) : Ty := if bo then { w := 1, bool := true } else { w := n }

/-- Full-precision `AddSub`: the exact sum or difference. Integer bits: the larger operand's plus
a carry/sign bit. Only mixed operands need an extra sign pad. Subtraction is always signed. -/
def addFullEval (sub : Bool) (x y : TV) : TV :=
  let s := x.ty.arith = .signed ∨ y.ty.arith = .signed
  let b := max x.ty.bp y.ty.bp
  let ib (t : Ty) : ℤ := (t.w : ℤ) - t.bp + (if s ∧ t.arith = .unsigned then 1 else 0)
  let w := (max (ib x.ty) (ib y.ty) + 1 + b).toNat
  let xv := x.val * 2 ^ (b - x.ty.bp).toNat
  let yv := y.val * 2 ^ (b - y.ty.bp).toNat
  -- Split on sub first so addition reduces definitionally to the original type.
  ⟨{ w := w, arith := if sub then .signed else if s then .signed else .unsigned, bp := b },
    toBits w (if sub then xv - yv else xv + yv)⟩

/-- SysGen semantics of the combinational primitives; `none` is a type/parameter error. -/
def evalComb : Prim → List TV → Option TV
  | sliceU n b1 bo, [x] =>
      let lo : ℤ := (x.ty.w : ℤ) + b1 - n
      if b1 ≤ 0 ∧ 0 ≤ lo ∧ (¬ bo ∨ n = 1) then
        some ⟨sliceTy n bo, x.bits / 2 ^ lo.toNat % 2 ^ n⟩ else none
  | sliceL n b0 bo m, [x] =>
      let lo : ℤ := if m then (x.ty.w : ℤ) - 1 + b0 else b0
      if 0 ≤ lo ∧ lo + n ≤ x.ty.w ∧ (¬ bo ∨ n = 1) then
        some ⟨sliceTy n bo, x.bits / 2 ^ lo.toNat % 2 ^ n⟩ else none
  | sliceT b1 b0, [x] =>
      let hi : ℤ := (x.ty.w : ℤ) - 1 + b1
      if 0 ≤ b0 ∧ b0 ≤ hi ∧ hi < x.ty.w then
        some ⟨sliceTy (hi - b0 + 1).toNat false, x.bits / 2 ^ b0.toNat % 2 ^ (hi - b0 + 1).toNat⟩
      else none
  | reinterpretBp bp, [x] => some ⟨{ x.ty with bp := bp }, x.bits⟩
  | reinterpret a bp, [x] => some ⟨{ x.ty with arith := a, bp := bp, bool := false }, x.bits⟩
  | concat n, xs =>
      if xs.length = n ∧ 2 ≤ n ∧ xs.all concatOk then
        some ⟨{ w := (xs.map (·.ty.w)).sum }, xs.foldl (fun acc v => acc * 2 ^ v.ty.w + v.bits) 0⟩
      else none
  | constant ty raw _ _, [] =>
      -- a value outside the type's range saturates (Simulink: `coeff_gen` with `Coeffs = [0]`
      -- stores 1 in Fix_18_17 as 1-2^-17, `validation/tier3t/sim2.json`)
      some ⟨ty, toBits ty.w (fit .saturate (ty.arith = .signed ∧ ¬ ty.bool) ty.w raw)⟩
  | logical fn _ _, x :: xs =>
      if xs.all (·.ty = x.ty) then
        let bit (v : TV) (i : ℕ) : Bool := v.bits / 2 ^ i % 2 = 1
        let f (i : ℕ) : Bool :=
          let bs := (x :: xs).map (bit · i)
          match fn with
          | .and => bs.all id | .or => bs.any id | .xor => bs.foldl xor false
          | .nand => !bs.all id | .nor => !bs.any id | .xnor => !(bs.foldl xor false)
        some ⟨x.ty, (List.range x.ty.w).foldl (fun a i => a + if f i then 2 ^ i else 0) 0⟩
      else none
  | inverter _, [x] => some ⟨x.ty, 2 ^ x.ty.w - 1 - x.bits⟩
  | xconvert a n bp q o _, [x] =>
      let s := a = .signed
      some ⟨{ w := n, arith := a, bp := bp }, toBits n (fit o s n (requant q x.val x.ty.bp bp))⟩
  | addUser a n bp q o _, [x, y] =>
      -- exact sum at the finer binary point, then quantize and fit
      let b := max x.ty.bp y.ty.bp
      let sum := x.val * 2 ^ (b - x.ty.bp).toNat + y.val * 2 ^ (b - y.ty.bp).toNat
      let s := a = .signed
      some ⟨{ w := n, arith := a, bp := bp }, toBits n (fit o s n (requant q sum b bp))⟩
  | addSub sub a n bp q o _, [x, y] =>
      let b := max x.ty.bp y.ty.bp
      let xv := x.val * 2 ^ (b - x.ty.bp).toNat
      let yv := y.val * 2 ^ (b - y.ty.bp).toNat
      let r := if sub then xv - yv else xv + yv
      some ⟨{ w := n, arith := a, bp := bp }, toBits n (fit o (a = .signed) n (requant q r b bp))⟩
  | scale sf, [x] => some ⟨{ x.ty with bp := x.ty.bp - sf }, x.bits⟩
  | mux n _, sel :: ds =>
      -- select is an unsigned index; the output has the full precision holding every input
      -- (fractional bits: the most; integer bits: the most, plus a sign bit for an unsigned input
      -- when any input is signed). Validated for unsigned/signed mixes in `sim_cosin_prim`.
      match ds with
      | d :: _ =>
        if ds.length = n ∧ sel.ty.bp = 0 ∧ sel.bits < n then
          if ds.all (·.ty = d.ty) then ds[sel.bits]?
          else
            let s := ds.any (·.ty.arith = .signed)
            let b := (ds.map (·.ty.bp)).foldl max d.ty.bp
            let ib (t : Ty) : ℤ := (t.w : ℤ) - t.bp + (if s ∧ t.arith = .unsigned then 1 else 0)
            let w := ((ds.map (ib ·.ty)).foldl max (ib d.ty) + b).toNat
            ds[sel.bits]?.map fun x =>
              ⟨{ w := w, arith := if s then .signed else .unsigned, bp := b },
                toBits w (x.val * 2 ^ (b - x.ty.bp).toNat)⟩
        else none
      | [] => none
  | relational m _, [x, y] =>
      let b := max x.ty.bp y.ty.bp
      let xv := x.val * 2 ^ (b - x.ty.bp).toNat
      let yv := y.val * 2 ^ (b - y.ty.bp).toNat
      let r : Option Bool := match m with
        | "a=b" => some (xv = yv) | "a!=b" => some (xv ≠ yv) | "a<b" => some (xv < yv)
        | "a>b" => some (xv > yv) | "a<=b" => some (xv ≤ yv) | "a>=b" => some (xv ≥ yv)
        | _ => none
      r.map fun r => ⟨{ w := 1, bool := true }, if r then 1 else 0⟩
  | register, [x] => some x
  | shift l k _, [x] =>
      some ⟨x.ty, if l then x.bits * 2 ^ k % 2 ^ x.ty.w else x.bits / 2 ^ k⟩
  | muxUser n _ a w bp, sel :: ds =>
      if ds.length = n ∧ sel.ty.bp = 0 ∧ sel.bits < n then
        ds[sel.bits]?.map fun d =>
          ⟨{ w := w, arith := a, bp := bp }, toBits w (fit .wrap (a = .signed) w (requant .truncate d.val d.ty.bp bp))⟩
      else none
  | mult .., [x, y] =>
      let s := x.ty.arith = .signed ∨ y.ty.arith = .signed
      let w := x.ty.w + y.ty.w
      some ⟨{ w := w, arith := if s then .signed else .unsigned, bp := x.ty.bp + y.ty.bp },
        toBits w (x.val * y.val)⟩
  | multUser a n bp q o _ _ _, [x, y] =>
      -- the exact product, then quantize and fit as a Convert would
      let s := a = .signed
      some ⟨{ w := n, arith := a, bp := bp },
        toBits n (fit o s n (requant q (x.val * y.val) (x.ty.bp + y.ty.bp) bp))⟩
  | negate n bp o _, [x] =>
      some ⟨{ w := n, arith := .signed, bp := bp },
        toBits n (fit o true n (requant .truncate (-x.val) x.ty.bp bp))⟩
  | addFull sub _, [x, y] => some (addFullEval sub x y)
  | addTree .., [x, y] => some (addFullEval false x y)
  | rom depth _ ty init .., [a] =>
      if a.ty.bp = 0 ∧ a.bits < depth then some ⟨ty, init.getD a.bits 0⟩ else none
  | assertTy ty, [x] => if x.ty = ty then some x else none
  | romLoop tbl ty _ _, [x] => some ⟨ty, tbl.getD (x.bits % tbl.length) 0⟩
  | _, _ => none

/-- Stateful primitives: the output in cycle `t` is the state, which the inputs then update. -/
def stateful : Prim → Bool
  | counter _ | regRE .. => true
  | _ => false

/-- The state at power-up, given the inputs in cycle 0 (a register takes its input's type). -/
def initState : Prim → List (Option TV) → Option TV
  | counter c, _ => some ⟨{ w := c.w }, c.start % 2 ^ c.w⟩
  | regRE _ _ i, d :: _ => d.map fun d => ⟨d.ty, toBits d.ty.w i⟩
  | _, _ => none

/-- How many leading inputs `initState` needs in cycle 0: none for a counter, the data input (for
its type) for a register. -/
def initNeeds : Prim → ℕ
  | regRE .. => 1
  | _ => 0

/-- The next state from the state and this cycle's inputs. -/
def stepState : Prim → Option TV → List (Option TV) → Option TV
  | counter c, s, ins => do
    let p ← s
    let xs ← ins.mapM id
    let bit (v : TV) : Bool := v.bits % 2 = 1
    let (ld, din, xs) := if c.load then (xs.head?.map bit |>.getD false, xs[1]?, xs.drop 2)
      else (false, none, xs)
    let (rst, xs) := if c.rst then (xs.head?.map bit |>.getD false, xs.drop 1) else (false, xs)
    let en := if c.en then xs.head?.map bit |>.getD false else true
    if rst then pure ⟨{ w := c.w }, c.start % 2 ^ c.w⟩
    else if !en then pure p
    else if ld then do
      let d ← din
      if d.ty.bp = 0 then pure ⟨{ w := c.w }, toBits c.w d.val⟩ else none
    else
      let m := 2 ^ c.w
      pure ⟨{ w := c.w }, if c.up then (p.bits + c.step) % m else (p.bits + m - c.step % m) % m⟩
  | regRE r e i, s, d :: xs => do
    let p ← s
    let dv ← d
    let ys ← xs.mapM id
    let bit (v : TV) : Bool := v.bits % 2 = 1
    let rst := r && (ys.head?.map bit |>.getD false)
    let en := !e || ((ys[if r then 1 else 0]?).map bit |>.getD false)
    if rst then pure ⟨dv.ty, toBits dv.ty.w i⟩ else if en then pure dv else pure p
  | _, _, _ => none

end Prim

/-! ### Pipelined primitives with an enable port

With "Provide enable port" on, a pipelined Xilinx primitive (`Mult`, `AddSub`, `Convert`, ...)
gets a trailing `en` input that is the clock enable of its `latency` pipeline registers: the
pipeline shifts (taking the function of this cycle's inputs) in a cycle with `en` high and holds in
a cycle with `en` low. The output is the last register (power-up 0). Validated against Simulink
for `Mult`, `AddSub` and `Convert` (`validation/tier2/sim_prim_en.json`). -/

/-- The enabled pipeline of `p` as a block meaning (`Prim.lib` semantics): inputs `0..arity-1` are
`p`'s, input `arity` is `en`. -/
def Prim.enSem (p : Prim) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) := Id.run do
  let k := p.arity
  let L := p.latency
  let at_ (t : ℕ) : Option (List TV) := (List.range k).mapM fun j => (ins[j]?.bind (·[t]?)).getD none
  let en (t : ℕ) : Option Bool := ((ins[k]?.bind (·[t]?)).getD none).map fun v => v.bits % 2 = 1
  let mut pipe : Array (Option TV) := #[]
  let mut o : Array (Option TV) := #[]
  for t in List.range (T + 1) do
    let now : Option TV := do p.evalComb (← at_ t)
    if L = 0 then
      o := o.push now
    else
      if t = 0 then pipe := Array.replicate L (now.map fun v => { v with bits := 0 })
      o := o.push (pipe[0]?.getD none)
      match en t with
      | some true => pipe := (pipe.extract 1 L).push now
      | some false => pure ()
      | none => pipe := Array.replicate L none
  return #[o]

/-- `p` drawn with `en = on`: same kind and parameters, one more input, enabled-pipeline meaning. -/
def Prim.enabled (p : Prim) : Prim :=
  .lib p.kind ((p.params.filter (·.1 ≠ "en")) ++ [("en", "on")]) (p.arity + 1) 1 p.enSem

/-! ### Dual Port RAM

`xbsIndex_r4/Dual Port RAM`, drawn as a `.lib` block with stream semantics: inputs `addra`,
`dina`, `wea`, `addrb` and, for Block RAM, `dinb`, `web`; outputs A and B. Each port reads the
word at its address (unsigned integer, below `depth`), registered `latency` times (power-up 0);
with `we` high it also writes its data there. Read-after-write (a port reading the address it
writes sees the new word) is assumed for the write path; `cosin` only reads (`we` constant 0),
which is what is validated. The word type is `ty` (the data ports' type; the initial contents
`init` are raw bits of that type). A Block RAM collision (one port writes the address the other
port uses in the same cycle) leaves the other port's read undefined (`none`): Simulink logs NaN
on exactly those cycles (`validation/tier4/sim_cosin.json`, `prim:dpram_write`/`prim:dpram_rw`). -/
def dpramSem (depth lat : ℕ) (ty : Ty) (init : Array ℕ) (bramPorts : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  let get (j t : ℕ) : Option TV := (ins.getD j #[]).getD t none
  let mem0 : Array ℕ := (Array.range depth).map fun i => init.getD i 0
  let step (st : Array ℕ × Array (Option TV) × Array (Option TV)) (t : ℕ) :=
    let (mem, ra, rb) := st
    let port (mem : Array ℕ) (ja jd jw : ℕ) (hasW : Bool) : Option (Array ℕ × TV) := do
      let a ← get ja t
      if a.ty.bp ≠ 0 ∨ a.bits ≥ depth then none
      let mem' ← if hasW then do
          let d ← get jd t
          let we ← get jw t
          pure (if we.bits % 2 = 1 then mem.set! a.bits (d.bits % 2 ^ ty.w) else mem)
        else pure mem
      pure (mem', ⟨ty, mem'.getD a.bits 0⟩)
    let wr (ja jw : ℕ) (hasW : Bool) : Option ℕ := do
      if ¬ hasW then none
      let we ← get jw t
      if we.bits % 2 = 1 then (get ja t).map (·.bits) else none
    let addr (ja : ℕ) : Option ℕ := (get ja t).map (·.bits)
    -- a write on one port to the address the other port uses: the other read is undefined
    let collB := bramPorts ∧ (wr 0 2 true).isSome ∧ wr 0 2 true = addr 3
    let collA := bramPorts ∧ (wr 3 5 bramPorts).isSome ∧ wr 3 5 bramPorts = addr 0
    match port mem 0 1 2 true with
    | none => (mem, ra.push none, rb.push none)
    | some (mem1, va) =>
      let va := if collA then none else some va
      match port mem1 3 4 5 bramPorts with
      | none => (mem1, ra.push va, rb.push none)
      | some (mem2, vb) => (mem2, ra.push va, rb.push (if collB then none else some vb))
  let (_, ra, rb) := (List.range (T + 1)).foldl step (mem0, #[], #[])
  let reg (r : Array (Option TV)) : Array (Option TV) := (Array.range (T + 1)).map fun t =>
    if t < lat then some ⟨ty, 0⟩ else r.getD (t - lat) none
  #[reg ra, reg rb]

/-- The `Dual Port RAM` block as drawn: `depthStr`/`initStr` are the `depth`/`initVector`
parameter strings, `dist` selects distributed memory (port B read-only: 4 inputs, else 6). -/
def Prim.dualPortRam (depth lat : ℕ) (ty : Ty) (init : Array ℕ) (depthStr initStr : String)
    (dist : Bool) : Prim :=
  .lib "xbsIndex_r4/Dual Port RAM" [("depth", depthStr), ("initVector", initStr),
    ("latency", toString lat), ("distributed_mem", if dist then "Distributed memory" else "Block RAM")]
    (if dist then 4 else 6) 2 (dpramSem depth lat ty init (!dist))

/-- A wire from output port `sp` of `src` to input port `dp` of `dst` (ports 1-based). -/
structure Wire (ι : Type) where
  src : ι
  sp : ℕ
  dst : ι
  dp : ℕ
  deriving Repr

/-- A drawn subsystem: blocks with their primitives, wires, and the names the script uses. -/
structure Netlist (ι : Type) where
  blocks : List (ι × Prim)
  wires : List (Wire ι)
  name : ι → String

namespace Netlist

variable {ι : Type} [DecidableEq ι]

def prim (nl : Netlist ι) (b : ι) : Option Prim := (nl.blocks.find? (·.1 = b)).map (·.2)

/-- What drives input port `j` of block `b`. -/
def driver (nl : Netlist ι) (b : ι) (j : ℕ) : Option (ι × ℕ) :=
  (nl.wires.find? fun w => w.dst = b ∧ w.dp = j).map fun w => (w.src, w.sp)

/-- Value on output port `sp` of block `b` in cycle `t`, given the subsystem's inputs
`inp port t`. `fuel` bounds the combinational depth; `none` means an error or not enough fuel. -/
def eval (nl : Netlist ι) (inp : ℕ → ℕ → Option TV) : ℕ → ℕ → ι → ℕ → Option TV
  | 0, _, _, _ => none
  | f + 1, t, b, sp =>
    match nl.prim b with
    | some (.inport n) => inp n t
    | some (.delay L _) => do
        let (s, q) ← nl.driver b 1
        let now ← nl.eval inp f t s q
        if L ≤ t then nl.eval inp f (t - L) s q else pure { now with bits := 0 }
    | some (.ext n ..) => inp n t
    | some (.romLoop tbl ty L _) =>
        if t < L then pure ⟨ty, 0⟩ else do
          let (s, q) ← nl.driver b 1
          let x ← nl.eval inp f (t - L) s q
          pure ⟨ty, tbl.getD (x.bits % tbl.length) 0⟩
    | some (.tap ..) | some (.sink ..) => none
    | some (.lib _ _ nin _ sem) =>
        let ins := (List.range nin).toArray.map fun j => (List.range (t + 1)).toArray.map fun t' =>
          do let (s, q) ← nl.driver b (j + 1); nl.eval inp f t' s q
        ((sem ins t)[sp - 1]?.bind (·[t]?)).getD none
    | some p =>
      if p.stateful then
        let ins (t' : ℕ) : List (Option TV) := (List.range p.arity).map fun j => do
          let (s, q) ← nl.driver b (j + 1)
          nl.eval inp f t' s q
        if t = 0 then p.initState (ins 0) else p.stepState (nl.eval inp f (t - 1) b 1) (ins (t - 1))
      else do
        -- inputs `latency` cycles ago; a registered output powers up as 0
        let at_ (t' : ℕ) := (List.range p.arity).mapM fun j => do
          let (s, q) ← nl.driver b (j + 1)
          nl.eval inp f t' s q
        let ins ← at_ t
        match p with
        | .outport _ => ins.head?
        | _ =>
          let now ← p.evalComb ins
          if p.latency = 0 then pure now
          else if p.latency ≤ t then p.evalComb (← at_ (t - p.latency))
          else pure { now with bits := 0 }
    | none => none

/-- Optimized block-stream execution. Each block's whole output stream
(cycles `0..T`) is computed once when its drivers are known; feedback residuals
are replayed cycle by cycle. This is a distinct evaluator, not an unconditional
replacement for `eval`. Correspondence requires a theorem for the circuit/domain:
see `RunCorrespondence.lean`, `delayCircuit_run_eq_eval` and `delayCircuit_out_eq_eval`.
`EvaluatorBoundary.lean` supplies `romLoop_startup_eval_ne_out` and
`romLoop_after_latency_eval_ne_out` exhibit failures of a universal equality.
A loop without a register gets no value. Input `ins[n-1]` supplies inport `n`
(or `ext n`); results are indexed by outport number, then tap number. -/
def run (nl : Netlist ι) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) := Id.run do
  let bs := nl.blocks.toArray
  let n := bs.size
  let prims := bs.map (·.2)
  let prim (i : ℕ) : Prim := prims[i]?.getD (.inport 0)
  let idx (b : ι) : Option ℕ := bs.findIdx? (·.1 = b)
  let drv : Array (Array (Option (ℕ × ℕ))) := bs.map fun (b, p) =>
    ((List.range p.arity).map fun j => do
      let (s, q) ← nl.driver b (j + 1)
      pure ((← idx s), q)).toArray
  let none' : Array (Option TV) := Array.replicate (T + 1) none
  let nPorts (p : Prim) : ℕ := max 1 p.outPorts
  let inStream (k : ℕ) (t : ℕ) : Option TV := (ins[k - 1]?.bind (·[t]?)).getD none
  -- `st[i]`: the output streams of block `i` (a tap also keeps its input streams after its outputs)
  let mut st : Array (Option (Array (Array (Option TV)))) := Array.replicate n none
  for _ in List.range (n + 2) do
    let mut changed := false
    for i in List.range n do
      if (st[i]!).isSome then continue
      let p := prim i
      let ds := drv[i]!
      -- the stream driving input `j` (0-based); `none` while its source is not computed yet
      let inS (j : ℕ) : Option (Array (Option TV)) :=
        match ds[j]?.getD none with
        | some (s, q) => (st[s]!).map fun o => o[q - 1]?.getD none'
        | none => some none'
      let some srcs := (List.range p.arity).mapM inS | continue
      let at_ (t : ℕ) : List (Option TV) := srcs.map fun x => x[t]?.getD none
      let outs : Array (Array (Option TV)) := match p with
        | .inport k | .ext k .. => #[(List.range (T + 1)).toArray.map (inStream k)]
        | .outport _ | .sink .. => #[srcs.headD none']
        | .tap _ _ _ _ nout => (List.replicate nout none').toArray ++ srcs.toArray
        | .delay L _ => #[(List.range (T + 1)).toArray.map fun t => do
            let now ← (srcs.headD none')[t]?.getD none
            if L ≤ t then (srcs.headD none')[t - L]?.getD none else pure { now with bits := 0 }]
        | .lib _ _ _ nout sem =>
            let r := sem srcs.toArray T
            (List.range nout).toArray.map fun k => r[k]?.getD none'
        | p =>
          if p.stateful then Id.run do
            let mut c : Option TV := p.initState (at_ 0)
            let mut o : Array (Option TV) := #[]
            for t in List.range (T + 1) do
              o := o.push c
              c := p.stepState c (at_ t)
            return #[o]
          else #[(List.range (T + 1)).toArray.map fun t => do
            let now ← p.evalComb (← (at_ t).mapM id)
            if p.latency = 0 then pure now
            else if p.latency ≤ t then p.evalComb (← (at_ (t - p.latency)).mapM id)
            else pure { now with bits := 0 }]
      st := st.set! i (some outs)
      changed := true
    if changed then continue
    -- Feedback loops: the blocks left that are driven only by computed blocks or each other,
    -- evaluated cycle by cycle.
    let mut R : Array Bool := (List.range n).toArray.map fun i => (st[i]!).isNone
    for _ in List.range (n + 1) do
      let mut ch := false
      for i in List.range n do
        if R[i]! then
          let ok := (drv[i]!).all fun d => match d with
            | some (s, _) => (st[s]!).isSome || R[s]!
            | none => true
          if !ok then
            R := R.set! i false
            ch := true
      if !ch then break
    if !(R.any id) then break
    -- `v[i][k][t]`: `none` while not computed, `some x` once computed (`x` may itself be `none`)
    let mut v : Array (Array (Array (Option (Option TV)))) := (List.range n).toArray.map fun i =>
      Array.replicate (nPorts (prim i)) (Array.replicate (T + 1) none)
    for t in List.range (T + 1) do
      for _ in List.range (n + 1) do
        let mut ch := false
        for i in List.range n do
          if !R[i]! || ((v[i]!)[0]!)[t]!.isSome then continue
          let vv := v
          let src (j t' : ℕ) : Option (Option TV) :=
            match (drv[i]!)[j]?.getD none with
            | none => some none
            | some (s, q) =>
              match st[s]! with
              | some o => some ((o[q - 1]?.getD none')[t']?.getD none)
              | none => ((vv[s]!)[q - 1]?.getD #[])[t']?.getD none
          let p := prim i
          let r : Option (Array (Option TV)) := match p with
            | .outport _ | .sink .. => (src 0 t).map (#[·])
            | .delay L _ =>
              if L ≤ t then (src 0 (t - L)).map (#[·])
              else (src 0 t).map fun x => #[x.map fun x => { x with bits := 0 }]
            | .lib _ _ nin nout sem => do
              -- all inputs known up to `t`: rerun on the prefix
              let streams ← (List.range nin).mapM fun j => (List.range (t + 1)).mapM (src j)
              let r := sem (streams.map (·.toArray)).toArray t
              pure ((List.range nout).toArray.map fun k => (r[k]?.bind (·[t]?)).getD none)
            | .tap .. => some #[none]
            | .romLoop tbl ty L _ =>
              if t < L then some #[some ⟨ty, 0⟩]
              else (src 0 (t - L)).map fun x => #[x.map fun x => ⟨ty, tbl.getD (x.bits % tbl.length) 0⟩]
            | p =>
              if p.stateful then
                if t = 0 then do
                  let xs ← (List.range p.initNeeds).mapM fun j => src j 0
                  pure #[p.initState xs]
                else do
                  let xs ← (List.range p.arity).mapM fun j => src j (t - 1)
                  let prev ← ((vv[i]!)[0]!)[t - 1]!
                  pure #[p.stepState prev xs]
              else if 0 < p.latency ∧ p.latency ≤ t then do
                let xs ← (List.range p.arity).mapM fun j => src j (t - p.latency)
                pure #[do p.evalComb (← xs.mapM id)]
              else do
                let xs ← (List.range p.arity).mapM fun j => src j t
                pure #[do
                  let now ← p.evalComb (← xs.mapM id)
                  if p.latency = 0 then pure now else pure { now with bits := 0 }]
          if let some r := r then
            let row := (List.range (nPorts p)).foldl (fun (a : Array (Array (Option (Option TV)))) k =>
              a.set! k ((a[k]!).set! t (some (r[k]?.getD none)))) (v[i]!)
            v := v.set! i row
            ch := true
        if !ch then break
    for i in List.range n do
      if R[i]! then
        let outs := (v[i]!).map fun s => s.map (·.getD none)
        -- a tap's inputs, for reporting
        let outs := match prim i with
          | .tap _ _ _ nin nout => (outs.extract 0 nout) ++ (List.range nin).toArray.map fun j =>
              (List.range (T + 1)).toArray.map fun t =>
                match (drv[i]!)[j]?.getD none with
                | some (s, q) => match st[s]! with
                  | some o => (o[q - 1]?.getD none')[t]?.getD none
                  | none => ((((v[s]!)[q - 1]?.getD #[])[t]?).getD none).getD none
                | none => none
          | _ => outs
        st := st.set! i (some outs)
  let outNum (p : Prim) : ℕ := match p with
    | .outport k => k
    | .tap b _ _ nin _ => b + nin - 1
    | _ => 0
  let nOut := (prims.toList.map outNum).foldl max 0
  return (List.range nOut).toArray.map fun k =>
    match prims.findIdx? (fun p => match p with | .outport m => m = k + 1 | _ => false) with
    | some i => ((st[i]!).bind (·[0]?)).getD none'
    | none =>
      match prims.findIdx? (fun p => match p with
          | .tap b _ _ nin _ => b ≤ k + 1 ∧ k + 1 < b + nin | _ => false) with
      | some i => match prim i with
        | .tap b _ _ _ nout => ((st[i]!).bind (·[nout + (k + 1 - b)]?)).getD none'
        | _ => none'
      | none => none'

/-- The subsystem's output on outport `n` in cycle `t` (via `run`; `fuel` is unused). -/
def out (nl : Netlist ι) (inp : ℕ → ℕ → Option TV) (_fuel n t : ℕ) : Option TV :=
  let nin := (nl.blocks.filterMap fun (_, p) => match p with | .inport m => some m | _ => none).foldl max 0
  let ins := (List.range nin).toArray.map fun k => (List.range (t + 1)).toArray.map fun t' => inp (k + 1) t'
  ((nl.run ins t)[n - 1]?.bind (·[t]?)).getD none

/-- A transcription as the meaning of a library block (`Prim.lib`); an init error means no output. -/
def sem {ι : Type} [DecidableEq ι] (_fuel : ℕ) :
    Except String (Netlist ι) → Array (Array (Option TV)) → ℕ → Array (Array (Option TV))
  | .ok nl, ins, T => nl.run ins T
  | .error _, _, _ => #[]

/-! ### `clean_blocks.m`

Every CASPER init script ends with `clean_blocks`: one pass over the blocks, deleting each block
that has an undriven input port, or that has ports but none of them connected. -/

def remove (nl : Netlist ι) (b : ι) : Netlist ι :=
  { nl with blocks := nl.blocks.filter (·.1 ≠ b), wires := nl.wires.filter fun w => w.src ≠ b ∧ w.dst ≠ b }

def clean (nl : Netlist ι) : Netlist ι :=
  nl.blocks.foldl (fun nl (b, p) =>
    let undriven := (List.range p.arity).any fun j => (nl.driver b (j + 1)).isNone
    let connected := nl.wires.any fun w => w.src = b ∨ w.dst = b
    if p.arity + p.outPorts = 0 then nl
    else if undriven ∨ ¬ connected then nl.remove b else nl) nl

/-! ### Export for comparison with MATLAB -/

open Lean in
def toJson (nl : Netlist ι) : Json :=
  Json.mkObj [
    ("blocks", Json.arr (nl.blocks.map fun (b, p) =>
      Json.mkObj [("name", Json.str (nl.name b)), ("kind", Json.str p.kind),
        ("params", Json.mkObj (p.params.map fun (k, v) => (k, Json.str v)))]).toArray),
    ("wires", Json.arr (nl.wires.map fun w =>
      Json.mkObj [("src", Json.str (nl.name w.src)), ("sp", Lean.toJson w.sp),
        ("dst", Json.str (nl.name w.dst)), ("dp", Lean.toJson w.dp)]).toArray)]

end Netlist

end Casper.HW
