/-
  `casper_library_ffts_internal/coeff_gen` (`coeff_gen_init.m`): the FFT twiddle coefficient
  generator. Three drawings:
  * one coefficient: two `Constant`s (`real`, `imaginary`) into `ri_to_c`, `rst` terminated;
  * a table: free-running `Counter` → `Slice` (→ `bit_reverse` when the indices are in order) →
    `cosin` (library block, drawn here as an opaque sub-block with the parameters the script
    derives: output functions, phase, fraction of a cycle, decimation `store`, `pack`, BRAM);
  * a feedback oscillator (`coeff_generation = on` with bit-reversed indices): not modelled.
-/
import CasperLean.Blocks.Bus
import CasperLean.Blocks.Cosin

namespace Casper.Blocks

open Casper.HW

structure CoeffGenP where
  FFTSize : ℕ := 6
  coeffs : List ℤ := [4]
  coeffBitWidth : ℕ := 18
  stepPeriod : ℕ := 0
  async : Bool := false
  misc : Bool := false
  bramLatency : ℕ := 2
  multLatency : ℕ := 2
  addLatency : ℕ := 1
  convLatency : ℕ := 2
  coeffsBitLimit : ℕ := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  coeffGeneration : Bool := true
  calBits : ℕ := 1
  deriving Repr

inductive CG | rst | en | misci | riToC | w | dvalid | misco | terminator | re | im
  | counter | slice | concat | bitReverse | cosin | slice1 | slice2
  deriving DecidableEq, Repr

/-- `bit_rev(k, n)`: the low `n` bits of `k` reversed. -/
def cgBitRev (n : ℕ) (k : ℤ) : ℤ :=
  ((List.range n).foldl (fun a i => a * 2 + k.toNat / 2 ^ i % 2) 0 : ℕ)

/-! ### `num2str` of a scalar double

`num2str(x)` prints an integer-valued double as `%d`, anything else as `%.5g` (for |x| < 10^5):
five significant digits, trailing zeros removed, exponent form below 10^-4. Rounding of the
decimal expansion is to nearest (ties are not expected for the dyadic values printed here). -/
def num2str (x : Float) : String :=
  if x == 0 then "0"
  else if x == x.round ∧ x.abs < 1e15 then
    let n := x.abs.toUInt64.toNat
    (if x < 0 then "-" else "") ++ toString n
  else
    let neg := x < 0
    let a := x.abs
    -- decimal exponent e with 10^e ≤ a < 10^(e+1)
    let e0 : ℤ := (Float.floor (Float.log10 a)).toInt64.toInt  -- log10 can misplace by one
    let fix (e : ℤ) : ℤ :=
      if a < Float.pow 10 (Float.ofInt e) then e - 1
      else if a ≥ Float.pow 10 (Float.ofInt (e + 1)) then e + 1 else e
    let e := fix e0
    let scaled := a / Float.pow 10 (Float.ofInt (e - 4))  -- 5 significant digits before the point
    let r0 := scaled.round.toUInt64.toNat
    let (r, e) := if r0 ≥ 100000 then (r0 / 10, e + 1) else (r0, e)
    -- digits d₀.d₁d₂d₃d₄ × 10^e
    let ds : List Char := (toString r).toList  -- exactly 5 characters
    let strip (l : List Char) : List Char :=
      let l := (l.reverse.dropWhile (· == '0')).reverse
      if l.getLast? == some '.' then l.dropLast else l
    let body : List Char :=
      if e ≥ 5 ∨ e < -5 then
        let m := strip (ds.take 1 ++ ['.'] ++ ds.drop 1)
        let ex := if e < 0 then s!"-{if e > -10 then "0" else ""}{-e}" else s!"+{if e < 10 then "0" else ""}{e}"
        m ++ ['e'] ++ ex.toList
      else if e ≥ 0 then
        let k := e.toNat + 1  -- digits before the point
        strip (ds.take k ++ ['.'] ++ ds.drop k)
      else
        strip (['0', '.'] ++ List.replicate (-e - 1).toNat '0' ++ ds)
    String.mk ((if neg then ['-'] else []) ++ body)

/-- Parse the printed decimal back to a double (for the Constant's stored value). -/
def strToFloat (s : String) : Float :=
  let l := s.toList
  let neg := l.head? == some '-'
  let l := if neg then l.drop 1 else l
  let (mant, ex) : List Char × ℤ := match l.splitOn 'e' with
    | [m, x] => (m, (String.mk x).toInt?.getD 0)
    | _ => (l, 0)
  let (ip, fp) : List Char × List Char := match mant.splitOn '.' with
    | [i, f] => (i, f)
    | _ => (mant, [])
  let digits : ℕ := (String.mk (ip ++ fp)).toNat?.getD 0
  let v := digits.toFloat * Float.pow 10 (Float.ofInt (ex - fp.length))
  if neg then -v else v

/-- The static coefficient for index `k`: `exp(-2πi·bit_rev(k, FFTSize-1)/2^FFTSize)`, each part
`round(x·2^(cbw-2))/2^(cbw-2)` and printed with `num2str`. Returns the printed strings and the
value the Xilinx `Constant` stores at binary point `cbw-1` (nearest, saturated; Simulink-checked). -/
def staticCoeffStr (FFTSize cbw : ℕ) (k : ℤ) : (String × ℤ) × (String × ℤ) :=
  let th := 2 * 3.141592653589793 * (Float.ofInt (cgBitRev (FFTSize - 1) k)) / (2 ^ FFTSize : ℕ).toFloat
  let q (x : Float) : String × ℤ :=
    let sc := (2 ^ (cbw - 2) : ℕ).toFloat
    let v := (x * sc).round / sc
    let s := num2str v
    let raw := strToFloat s * (2 ^ (cbw - 1) : ℕ).toFloat
    let r := raw.round
    let z : ℤ := if r < 0 then -(((-r).toUInt64.toNat : ℕ) : ℤ) else ((r.toUInt64.toNat : ℕ) : ℤ)
    -- the Xilinx Constant saturates: `Coeffs = 0` writes `1`, stored as `1 - 2^-(cbw-1)`
    -- (Simulink `coeff_gen:s6_0`, `s4_0_12` in `validation/tier4/sim_cosin2*.json`)
    let top : ℤ := 2 ^ (cbw - 1) - 1
    (s, if z > top then top else if z < -2 ^ (cbw - 1) then -2 ^ (cbw - 1) else z)
  (q th.cos, q (-th.sin))

/-- `log2` of a positive rational that is a power of two. -/
def log2Pow2 (q : ℚ) : Option ℤ :=
  if q ≤ 0 then none
  else if q.den = 1 then
    let n := q.num.toNat
    if n = 2 ^ Nat.log2 n then some (Nat.log2 n : ℕ) else none
  else if q.num = 1 then
    let d := q.den
    if d = 2 ^ Nat.log2 d then some (-(Nat.log2 d : ℤ)) else none
  else none

/-- `2^z` as a rational. -/
def pow2q (z : ℤ) : ℚ := if z ≥ 0 then (2 : ℚ) ^ z.toNat else 1 / (2 : ℚ) ^ (-z).toNat

/-- `cosinSem?` overrides the meaning of the `cosin` sub-block (default: its transcription,
`Blocks/Cosin.lean`, drawn from the parameters derived here). -/
def coeffGen (p : CoeffGenP) (cosinSem? : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    := none) : Except String (Netlist CG) := do
  let cbw := p.coeffBitWidth
  let name : CG → String
    | .rst => "rst" | .en => "en" | .misci => "misci" | .riToC => "ri_to_c" | .w => "w"
    | .dvalid => "dvalid" | .misco => "misco" | .terminator => "Terminator" | .re => "real"
    | .im => "imaginary" | .counter => "Counter" | .slice => "Slice" | .concat => "Concat"
    | .bitReverse => "bit_reverse" | .cosin => "cosin" | .slice1 => "Slice1" | .slice2 => "Slice2"
  if p.FFTSize = 0 then
    return (Netlist.mk [] [] name).clean
  let portOffset := if p.async then 2 else 1
  let mut blocks : List (CG × Prim) := [(.rst, .inport 1),
    (.riToC, .lib "casper_library_misc/ri_to_c" [] 2 1 (Netlist.sem 64 (pure riToC : Except String _))),
    (.w, .outport 1)] ++
    (if p.async then [(.en, .inport 2), (.dvalid, .outport 2)] else []) ++
    (if p.misc then [(.misci, .inport (portOffset + 1)), (.misco, .outport (portOffset + 1))] else [])
  let mut wires : List (Wire CG) := [⟨.riToC, 1, .w, 1⟩]
  match p.coeffs with
  | [] => throw "coeff_gen_init.m: empty Coeffs (not modelled)"
  | [k] =>
    let ((rs, rr), (is, ir)) := staticCoeffStr p.FFTSize cbw k
    let ty : Ty := { w := cbw, arith := .signed, bp := cbw - 1 }
    blocks := blocks ++ [(.terminator, .lib "Terminator" [] 1 0 fun _ _ => #[]),
      (.re, .constant ty rr rs (some "Signed (2's comp)")),
      (.im, .constant ty ir is (some "Signed (2's comp)"))]
    wires := wires ++ [⟨.rst, 1, .terminator, 1⟩, ⟨.re, 1, .riToC, 1⟩, ⟨.im, 1, .riToC, 2⟩] ++
      (if p.misc then [⟨.misci, 1, .misco, 1⟩] else []) ++
      (if p.async then [⟨.en, 1, .dvalid, 1⟩] else [])
    return (Netlist.mk blocks wires name).clean
  | cs =>
    let vlen := cs.length
    let brv := cgBitRev (p.FFTSize - 1)
    let diffsEqual (f : ℤ → ℤ) : Bool :=
      -- for i = 2:length-2: f(c(i+1)) - f(c(i)) == f(c(i)) - f(c(i-1))  (1-based)
      (List.range (vlen - 3)).all fun i0 =>
        let i := i0 + 1  -- 0-based index of Coeffs(i), i = 2..length-2 → 1..length-3
        f cs[i + 1]! - f cs[i]! == f cs[i]! - f cs[i - 1]!
    let inorder := diffsEqual id
    let bitReversed := if inorder then false else diffsEqual brv
    let (phaseOffset, phaseStep, top, bottom) :=
      if inorder then (cs[0]!, cs[1]! - cs[0]!, cs[vlen - 1]!, cs[0]!)
      else (brv cs[0]!, brv cs[1]! - brv cs[0]!, brv cs[vlen - 1]!, brv cs[0]!)
    let cyc : ℤ := 2 ^ (p.FFTSize - p.stepPeriod)
    let phaseOffsetFraction : ℚ := (phaseOffset : ℚ) / cyc
    let phaseMultiple : ℚ := (phaseOffset : ℚ) / vlen
    let denom := (top + phaseStep) - bottom
    if denom = 0 then throw "coeff_gen_init.m: division by zero in multiple (not modelled)"
    let multiple : ℚ := (cyc : ℚ) / denom
    let L := p.multLatency + p.addLatency + p.convLatency
    let some tableBits := log2Pow2 (vlen : ℚ) | throw "coeff_gen_init.m: non-power-of-two Coeffs length (not modelled)"
    let tableBits := tableBits.toNat
    -- small tables are looked up even when generation is requested
    let coeffGeneration := if p.coeffGeneration ∧ bitReversed ∧
        tableBits ≤ Nat.log2 (2 * (L + 1) - 1) + p.calBits then false else p.coeffGeneration
    if inorder ∧ phaseOffset ≠ 0 then throw "In order coefficients not starting at 0 not handled"
    if phaseMultiple.den ≠ 1 then throw "initial phase offset must be an exact multiple of the number of coefficients"
    let some multipleBits := log2Pow2 multiple | throw "The FFT size must be a power-of-two-multiple of the number of coefficients "
    if ¬inorder ∧ ¬bitReversed then throw "we don't know how to generate coefficients that are not in order nor bit reversed"
    if ¬(inorder ∨ ¬coeffGeneration) then throw "coeff_gen_init.m: feedback_osc generation not modelled"
    -- lookup path
    let outputRef := #["cos", "-sin", "-cos", "sin"]
    let idx := (4 * phaseOffsetFraction).floor
    let output0 := outputRef[idx.toNat % 4]!
    let output1 := outputRef[(idx.toNat + 1) % 4]!
    let phase : ℚ := phaseOffsetFraction - idx / 4
    let derivable := phase = 0 ∧ multipleBits ≤ 2
    let portWidth := 36
    let bramCapacity : ℚ := 2 ^ 9 * 36
    let canPack := cbw * 2 ≤ portWidth
    let mut coeffsVolume : ℚ := vlen * 2 * cbw
    let mut pack := true
    if derivable ∧ p.coeffSharing then
      pack := false
      coeffsVolume := coeffsVolume / 2
    let mut nBrams := coeffsVolume / bramCapacity
    let mut store : ℤ := multipleBits
    let decimationLimitBits := 6
    if derivable ∧ p.coeffDecimation ∧ tableBits > decimationLimitBits then
      store := 2
      coeffsVolume := coeffsVolume / pow2q (store - multipleBits)
      nBrams := coeffsVolume / bramCapacity
    let coeffsBram := coeffsVolume > (2 : ℚ) ^ p.coeffsBitLimit
    if coeffsBram ∧ derivable ∧ p.coeffDecimation ∧ nBrams < 1 then
      let newStore : ℤ := if nBrams ≤ 1 / 4 then multipleBits
        else if nBrams ≤ 1 / 2 then max 1 multipleBits else 2
      let f : ℚ := pow2q (store - newStore)
      coeffsVolume := coeffsVolume * f
      nBrams := nBrams * f
      store := newStore
    if ¬pack ∧ coeffsBram ∧ canPack ∧ nBrams ≤ 1 / 2 then
      pack := true
      coeffsVolume := coeffsVolume * 2
      nBrams := nBrams * 2
    let bram := if coeffsBram then "BRAM" else "distributed RAM"
    let cosinMisc := p.misc ∨ p.async
    let cw := tableBits + p.stepPeriod
    blocks := blocks ++ [(.counter, .counter { w := cw, rst := true, en := p.async }),
      (.slice, .sliceU tableBits 0 false)]
    wires := wires ++ [⟨.rst, 1, .counter, 1⟩, ⟨.counter, 1, .slice, 1⟩] ++
      (if p.async then [⟨.en, 1, .counter, 2⟩] else [])
    if inorder then
      blocks := blocks ++ [(.bitReverse, .lib "casper_library_misc/bit_reverse"
        [("n_bits", toString tableBits)] 1 1 (Netlist.sem 64 (bitReverse tableBits)))]
      wires := wires ++ [⟨.slice, 1, .bitReverse, 1⟩]
    let phaseF : Float := Float.ofInt phase.num / Float.ofNat phase.den
    let cosinParams : List (String × String) :=
      [("output0", output0), ("output1", output1), ("phase", num2str phaseF),
       ("fraction", toString multipleBits), ("table_bits", toString tableBits),
       ("n_bits", toString cbw), ("bin_pt", toString (cbw - 1)),
       ("bram_latency", toString p.bramLatency), ("add_latency", toString p.addLatency),
       ("mux_latency", "1"), ("neg_latency", "0"), ("conv_latency", toString p.convLatency),
       ("store", toString store), ("pack", Prim.onOff pack), ("bram", bram),
       ("misc", Prim.onOff cosinMisc)]
    let cosinSem := cosinSem?.getD (Netlist.sem 64 (do cosin (← cosinOfParams fun k => cosinParams.lookup k)))
    blocks := blocks ++ [(.cosin, .lib "casper_library_downconverter/cosin" cosinParams
      (if cosinMisc then 2 else 1) (if cosinMisc then 3 else 2) cosinSem)]
    wires := wires ++ [⟨(if inorder then .bitReverse else .slice), 1, .cosin, 1⟩,
      ⟨.cosin, 1, .riToC, 1⟩, ⟨.cosin, 2, .riToC, 2⟩]
    if p.async ∧ p.misc then
      -- `en` and `misci` travel through `cosin`'s misc path concatenated (`en` in the MSB) and
      -- are separated again: `Slice1` = the MSB → `dvalid`, `Slice2` = the rest → `misco`
      blocks := blocks ++ [(.concat, .concat 2), (.slice1, .sliceU 1 0 false), (.slice2, .sliceT (-1) 0)]
      wires := wires ++ [⟨.en, 1, .concat, 1⟩, ⟨.misci, 1, .concat, 2⟩, ⟨.concat, 1, .cosin, 2⟩,
        ⟨.cosin, 3, .slice1, 1⟩, ⟨.slice1, 1, .dvalid, 1⟩, ⟨.cosin, 3, .slice2, 1⟩, ⟨.slice2, 1, .misco, 1⟩]
    else if p.async then
      wires := wires ++ [⟨.en, 1, .cosin, 2⟩, ⟨.cosin, 3, .dvalid, 1⟩]
    else if p.misc then
      wires := wires ++ [⟨.misci, 1, .cosin, 2⟩, ⟨.cosin, 3, .misco, 1⟩]
    return (Netlist.mk blocks wires name).clean

end Casper.Blocks
