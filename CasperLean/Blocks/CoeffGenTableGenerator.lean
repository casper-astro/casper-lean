/- Factoring the exact lookup-table branch of the source initializer. -/
import CasperLean.Blocks.CoeffGenTableStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The initializer's lookup branch verbatim, preserving all guards and its actual cosin binding. -/
def coeffGenTableBody (p : CoeffGenP)
    (cosinSem? : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    Except String (Netlist CG) := do
  let cbw := p.coeffBitWidth
  let name : CG → String
    | .rst => "rst" | .en => "en" | .misci => "misci" | .riToC => "ri_to_c" | .w => "w"
    | .dvalid => "dvalid" | .misco => "misco" | .terminator => "Terminator" | .re => "real"
    | .im => "imaginary" | .counter => "Counter" | .slice => "Slice" | .concat => "Concat"
    | .bitReverse => "bit_reverse" | .cosin => "cosin" | .slice1 => "Slice1" | .slice2 => "Slice2"
  let portOffset := if p.async then 2 else 1
  let mut blocks : List (CG × Prim) := [(.rst, .inport 1),
    (.riToC, .lib "casper_library_misc/ri_to_c" [] 2 1 (Netlist.sem 64 (pure riToC : Except String _))),
    (.w, .outport 1)] ++
    (if p.async then [(.en, .inport 2), (.dvalid, .outport 2)] else []) ++
    (if p.misc then [(.misci, .inport (portOffset + 1)), (.misco, .outport (portOffset + 1))] else [])
  let mut wires : List (Wire CG) := [⟨.riToC, 1, .w, 1⟩]
  let cs := p.coeffs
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

set_option maxHeartbeats 800000 in
/-- The actual initializer takes this exact branch for any list of at least two coefficients. -/
theorem coeffGen_eq_tableBody (p : CoeffGenP) (a b : ℤ) (cs : List ℤ)
    (hfft : p.FFTSize ≠ 0) (hcs : p.coeffs = a::b::cs)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    coeffGen p override = coeffGenTableBody p override := by
  simp (config := {zeta := false}) only [coeffGen,coeffGenTableBody,hfft,hcs,↓reduceIte]
  rfl

end Casper.Blocks
