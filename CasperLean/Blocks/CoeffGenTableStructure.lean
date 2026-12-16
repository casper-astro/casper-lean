/- Exact lookup-table initializer plan and its source-ordered drawing. -/
import CasperLean.Blocks.CoeffGenStaticStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The source-calculated address width, traversal order and unchanged cosin mask. -/
structure CoeffGenTablePlan where
  inorder : Bool
  tableBits : ℕ
  cosinParams : List (String × String)

/-- Executes the lookup branch's own checks and machine-valued mask calculations. -/
def coeffGenTablePlan (p : CoeffGenP) : Except String CoeffGenTablePlan := do
  let cs := p.coeffs
  let cbw := p.coeffBitWidth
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
    let phaseF : Float := Float.ofInt phase.num / Float.ofNat phase.den
    let cosinParams : List (String × String) :=
      [("output0", output0), ("output1", output1), ("phase", num2str phaseF),
       ("fraction", toString multipleBits), ("table_bits", toString tableBits),
       ("n_bits", toString cbw), ("bin_pt", toString (cbw - 1)),
       ("bram_latency", toString p.bramLatency), ("add_latency", toString p.addLatency),
       ("mux_latency", "1"), ("neg_latency", "0"), ("conv_latency", toString p.convLatency),
       ("store", toString store), ("pack", Prim.onOff pack), ("bram", bram),
       ("misc", Prim.onOff cosinMisc)]
    return ⟨inorder,tableBits,cosinParams⟩

/-- The real default cosin child (or the source's explicit optional override). -/
def coeffGenTableCosin (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :=
  override.getD (Netlist.sem 64 (do cosin (← cosinOfParams fun k => plan.cosinParams.lookup k)))

def coeffGenTablePack : Prim := coeffGenStaticPack

def coeffGenTableReverse (plan : CoeffGenTablePlan) : Prim :=
  .lib "casper_library_misc/bit_reverse" [("n_bits", toString plan.tableBits)]
    1 1 (Netlist.sem 64 (bitReverse plan.tableBits))

def coeffGenTableLookup (p : CoeffGenP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) : Prim :=
  .lib "casper_library_downconverter/cosin" plan.cosinParams
    (if p.misc ∨ p.async then 2 else 1) (if p.misc ∨ p.async then 3 else 2)
    (coeffGenTableCosin plan override)

/-- Exact source graph before cleanup; the children retain their actual source semantics. -/
def coeffGenTableDrawing (p : CoeffGenP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) : Netlist CG where
  blocks := [(.rst,.inport 1),(.riToC,coeffGenTablePack),(.w,.outport 1)] ++
    (if p.async then [(.en,.inport 2),(.dvalid,.outport 2)] else []) ++
    (if p.misc then [(.misci,.inport (if p.async then 3 else 2)),
      (.misco,.outport (if p.async then 3 else 2))] else []) ++
    [(.counter,.counter {w := plan.tableBits + p.stepPeriod, rst := true, en := p.async}),
      (.slice,.sliceU plan.tableBits 0 false)] ++
    (if plan.inorder then [(.bitReverse,coeffGenTableReverse plan)] else []) ++
    [(.cosin,coeffGenTableLookup p plan override)] ++
    (if p.async ∧ p.misc then [(.concat,.concat 2),(.slice1,.sliceU 1 0 false),
      (.slice2,.sliceT (-1) 0)] else [])
  wires := [⟨.riToC,1,.w,1⟩,⟨.rst,1,.counter,1⟩,⟨.counter,1,.slice,1⟩] ++
    (if p.async then [⟨.en,1,.counter,2⟩] else []) ++
    (if plan.inorder then [⟨.slice,1,.bitReverse,1⟩] else []) ++
    [⟨(if plan.inorder then .bitReverse else .slice),1,.cosin,1⟩,
      ⟨.cosin,1,.riToC,1⟩,⟨.cosin,2,.riToC,2⟩] ++
    (if p.async ∧ p.misc then
      [⟨.en,1,.concat,1⟩,⟨.misci,1,.concat,2⟩,⟨.concat,1,.cosin,2⟩,
       ⟨.cosin,3,.slice1,1⟩,⟨.slice1,1,.dvalid,1⟩,
       ⟨.cosin,3,.slice2,1⟩,⟨.slice2,1,.misco,1⟩]
     else if p.async then [⟨.en,1,.cosin,2⟩,⟨.cosin,3,.dvalid,1⟩]
     else if p.misc then [⟨.misci,1,.cosin,2⟩,⟨.cosin,3,.misco,1⟩] else [])
  name := coeffGenStaticName

set_option maxHeartbeats 1200000 in
/-- All blocks and wires in every lookup layout survive source cleanup. -/
theorem coeffGenTableDrawing_clean (p : CoeffGenP) (plan : CoeffGenTablePlan)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    (coeffGenTableDrawing p plan override).clean = coeffGenTableDrawing p plan override := by
  apply Netlist.clean_eq_self
  · intro b prim hb j hj
    cases b <;> cases ha : p.async <;> cases hm : p.misc <;> cases ho : plan.inorder <;>
      simp [coeffGenTableDrawing,ha,hm,ho] at hb
    all_goals subst prim
    all_goals simp [coeffGenTablePack,coeffGenStaticPack,coeffGenTableReverse,
      coeffGenTableLookup,Prim.arity,ha,hm] at hj
    all_goals have hbnd : j < 2 := by omega
    all_goals interval_cases j <;> simp [coeffGenTableDrawing,ha,hm,ho,Netlist.driver] at *
  · intro b prim hb
    cases b <;> cases ha : p.async <;> cases hm : p.misc <;> cases ho : plan.inorder <;>
      simp [coeffGenTableDrawing,ha,hm,ho] at hb
    all_goals simp [coeffGenTableDrawing,ha,hm,ho]

end Casper.Blocks
