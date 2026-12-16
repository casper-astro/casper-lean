/-
  The static `convert` drawing, from its actual generator through its primitive
  gates and adder to the fixed-point rounding specification.
-/
import CasperLean.Blocks.Convert
import CasperLean.Core.EvalLemmas
import CasperLean.Core.FixedProofs

namespace Casper.Convert

open Casper.Fixed Casper.HW

/-- The init script forces truncation if no fractional bits are dropped. -/
def cvQuant (p : ConvertP) : Quant :=
  if p.binPtOut = p.binPtIn then .truncate else p.q

/-- Number of fractional input bits removed. -/
def cvChop (p : ConvertP) : ℕ := (p.binPtIn - p.binPtOut).toNat

def cvMsb : Quant → Bool
  | .roundInf | .roundZero => true
  | _ => false

def cvOffset (q : Quant) (chop : ℤ) : ℤ := if cvMsb q then 0 else chop

def cvFn : Quant → LogicFn
  | .truncate | .roundDown => .nor
  | .roundInf | .roundOdd => .xor
  | .roundEven | .roundZero => .and
  | .roundUp => .or

/-- The explicit drawing returned on the nonnegative-chop branch. -/
def convertDrawing (p : ConvertP) : Netlist CV :=
  let q := cvQuant p
  let chop := p.binPtIn - p.binPtOut
  let ah := almostHalf q (cvChop p)
  let bpi1 := p.binPtIn + 1
  let blocks : List (CV × Prim) := [(.inp, .inport 1), (.reint, .reinterpret .unsigned 0),
    (.concat, .concat 2), (.one, .constant { w := 1 } 1 "1"),
    (.adder, .addUser .signed p.nBitsOut p.binPtOut .truncate p.o p.latency),
    (.almostHalf, .constant { w := bpi1.toNat } ah (toString ah)),
    (.bit, .sliceL 1 (cvOffset q chop) false (cvMsb q)), (.force1, .reinterpret .signed bpi1),
    (.force2, .reinterpretBp bpi1), (.tweakOp, .logical (cvFn q) 2 0), (.out, .outport 1)]
  let wires : List (Wire CV) := [⟨.reint, 1, .concat, 1⟩, ⟨.tweakOp, 1, .concat, 2⟩,
    ⟨.inp, 1, .reint, 1⟩, ⟨.force1, 1, .adder, 1⟩, ⟨.force2, 1, .adder, 2⟩, ⟨.inp, 1, .bit, 1⟩,
    ⟨.concat, 1, .force1, 1⟩, ⟨.almostHalf, 1, .force2, 1⟩, ⟨.bit, 1, .tweakOp, 1⟩,
    ⟨.one, 1, .tweakOp, 2⟩, ⟨.adder, 1, .out, 1⟩]
  let name : CV → String
    | .inp => "in" | .reint => "Reinterpret" | .concat => "Concat" | .one => "Constant"
    | .adder => "adder" | .almostHalf => "almost_half" | .bit => "bit" | .force1 => "force1"
    | .force2 => "force2" | .tweakOp => "tweak_op" | .out => "out"
  ⟨blocks, wires, name⟩

theorem convert_eq (p : ConvertP) (h : p.binPtOut ≤ p.binPtIn) :
    convertNl p = .ok (convertDrawing p) := by
  unfold convertNl convertDrawing cvQuant
  have hn : ¬p.binPtIn - p.binPtOut < 0 := by omega
  simp only [hn, ↓reduceIte]
  split_ifs <;> cases p.q <;> simp [cvMsb, cvOffset, cvFn, almostHalf, cvChop] <;> rfl

private theorem cv_prim_in (p : ConvertP) :
    (convertDrawing p).prim .inp = some (.inport 1) := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_reint (p : ConvertP) :
    (convertDrawing p).prim .reint = some (.reinterpret .unsigned 0) := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_concat (p : ConvertP) :
    (convertDrawing p).prim .concat = some (.concat 2) := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_one (p : ConvertP) :
    (convertDrawing p).prim .one = some (.constant {w := 1} 1 "1") := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_adder (p : ConvertP) :
    (convertDrawing p).prim .adder = some
      (.addUser .signed p.nBitsOut p.binPtOut .truncate p.o p.latency) := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_ah (p : ConvertP) :
    (convertDrawing p).prim .almostHalf = some (.constant {w := (p.binPtIn+1).toNat}
      (almostHalf (cvQuant p) (cvChop p)) (toString (almostHalf (cvQuant p) (cvChop p)))) := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_bit (p : ConvertP) :
    (convertDrawing p).prim .bit = some
      (.sliceL 1 (cvOffset (cvQuant p) (p.binPtIn-p.binPtOut)) false (cvMsb (cvQuant p))) := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_force1 (p : ConvertP) :
    (convertDrawing p).prim .force1 = some (.reinterpret .signed (p.binPtIn+1)) := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_force2 (p : ConvertP) :
    (convertDrawing p).prim .force2 = some (.reinterpretBp (p.binPtIn+1)) := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_tweak (p : ConvertP) :
    (convertDrawing p).prim .tweakOp = some (.logical (cvFn (cvQuant p)) 2 0) := by
  simp [convertDrawing, Netlist.prim]
private theorem cv_prim_out (p : ConvertP) :
    (convertDrawing p).prim .out = some (.outport 1) := by
  simp [convertDrawing, Netlist.prim]

private theorem cv_driver_reint (p : ConvertP) :
    (convertDrawing p).driver .reint 1 = some (.inp,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_concat1 (p : ConvertP) :
    (convertDrawing p).driver .concat 1 = some (.reint,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_concat2 (p : ConvertP) :
    (convertDrawing p).driver .concat 2 = some (.tweakOp,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_adder1 (p : ConvertP) :
    (convertDrawing p).driver .adder 1 = some (.force1,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_adder2 (p : ConvertP) :
    (convertDrawing p).driver .adder 2 = some (.force2,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_bit (p : ConvertP) :
    (convertDrawing p).driver .bit 1 = some (.inp,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_force1 (p : ConvertP) :
    (convertDrawing p).driver .force1 1 = some (.concat,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_force2 (p : ConvertP) :
    (convertDrawing p).driver .force2 1 = some (.almostHalf,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_tweak1 (p : ConvertP) :
    (convertDrawing p).driver .tweakOp 1 = some (.bit,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_tweak2 (p : ConvertP) :
    (convertDrawing p).driver .tweakOp 2 = some (.one,1) := by simp [convertDrawing, Netlist.driver]
private theorem cv_driver_out (p : ConvertP) :
    (convertDrawing p).driver .out 1 = some (.adder,1) := by simp [convertDrawing, Netlist.driver]

/-- Input and output types used by the converter. -/
def cvInputTy (p : ConvertP) (w : ℕ) : Ty := {w := w, arith := .signed, bp := p.binPtIn}
def cvOutputTy (p : ConvertP) : Ty := {w := p.nBitsOut, arith := .signed, bp := p.binPtOut}

/-- The input bit selected by the drawing. -/
def cvSelected (q : Quant) (c w x : ℕ) : ℕ :=
  x / 2 ^ (if cvMsb q then w - 1 else c) % 2

/-- The truth table of the drawing's one-bit gate, whose other input is one. -/
def cvGate (q : Quant) (bit : ℕ) : ℕ :=
  match q with
  | .truncate | .roundDown => 0
  | .roundInf | .roundOdd => if bit = 1 then 0 else 1
  | .roundEven | .roundZero => if bit = 1 then 1 else 0
  | .roundUp => 1

private theorem cv_bit_comb (p : ConvertP) (w x : ℕ)
    (hw : 0 < w) (hch : 0 ≤ p.binPtIn - p.binPtOut) (hc : cvChop p < w) :
    (Prim.sliceL 1 (cvOffset (cvQuant p) (p.binPtIn-p.binPtOut)) false
      (cvMsb (cvQuant p))).evalComb [⟨cvInputTy p w, x⟩] =
      some ⟨{w := 1}, cvSelected (cvQuant p) (cvChop p) w x⟩ := by
  have hc' : p.binPtIn - p.binPtOut < (w : ℤ) := by
    have := Int.toNat_of_nonneg hch
    have := hc
    unfold cvChop at this
    omega
  have hto : ((w : ℤ)-1).toNat = w-1 := by omega
  cases cvQuant p <;>
    simp [cvMsb, cvOffset, cvSelected, cvInputTy, Prim.evalComb, Prim.sliceTy,
      hc', hto, cvChop] <;> try omega

private theorem cv_gate_comb (q : Quant) (b : ℕ) (hb : b < 2) :
    (Prim.logical (cvFn q) 2 0).evalComb [⟨{w := 1}, b⟩, ⟨{w := 1}, 1⟩] =
      some ⟨{w := 1}, cvGate q b⟩ := by
  interval_cases b <;> cases q <;>
    norm_num [Prim.evalComb, cvFn, cvGate, Bool.xor, List.range_succ]

/-- Bit pattern output by the saturated, unsigned `almost_half` constant. -/
def cvAHBits (p : ConvertP) : ℕ :=
  toBits (p.binPtIn + 1).toNat
    (fit .saturate false (p.binPtIn + 1).toNat (almostHalf (cvQuant p) (cvChop p)))

/-- The one-bit tweak gate output for an input word. -/
def cvTweakBit (p : ConvertP) (w x : ℕ) : ℕ :=
  cvGate (cvQuant p) (cvSelected (cvQuant p) (cvChop p) w x)

private theorem cv_selected_lt (q : Quant) (c w x : ℕ) : cvSelected q c w x < 2 := by
  exact Nat.mod_lt _ (by decide)

private theorem cv_gate_lt (q : Quant) (b : ℕ) : cvGate q b < 2 := by
  cases q <;> simp [cvGate] <;> split_ifs <;> decide

private theorem cv_bit_eval (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (hch : 0 ≤ p.binPtIn - p.binPtOut) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩) (g t : ℕ) :
    (convertDrawing p).eval inp (g+2) t .bit 1 =
      some ⟨{w := 1}, cvSelected (cvQuant p) (cvChop p) w (x t)⟩ := by
  rw [(convertDrawing p).eval_unary0 inp (cv_prim_bit p) (cv_driver_bit p) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [(convertDrawing p).eval_inport inp (cv_prim_in p), hx]
  simp only [Option.bind_some]
  exact cv_bit_comb p w (x t) hw hch hc

private theorem cv_tweak_eval (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (hch : 0 ≤ p.binPtIn - p.binPtOut) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩) (g t : ℕ) :
    (convertDrawing p).eval inp (g+3) t .tweakOp 1 =
      some ⟨{w := 1}, cvTweakBit p w (x t)⟩ := by
  rw [(convertDrawing p).eval_binary0 inp (cv_prim_tweak p) (cv_driver_tweak1 p)
    (cv_driver_tweak2 p) rfl rfl rfl rfl (by intro n h; cases h)]
  rw [cv_bit_eval p w hw hch hc inp x hx g t]
  rw [(convertDrawing p).eval_constant inp (cv_prim_one p)]
  norm_num [Fixed.toBits, Fixed.fit, Fixed.lo, Fixed.hi]
  exact cv_gate_comb (cvQuant p) _ (cv_selected_lt _ _ _ _)

private theorem cv_reint_eval (p : ConvertP) (w : ℕ)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩) (g t : ℕ) :
    (convertDrawing p).eval inp (g+2) t .reint 1 = some ⟨{w := w}, x t⟩ := by
  rw [(convertDrawing p).eval_unary0 inp (cv_prim_reint p) (cv_driver_reint p) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [(convertDrawing p).eval_inport inp (cv_prim_in p), hx]
  rfl

private theorem cv_concat_eval (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (hch : 0 ≤ p.binPtIn - p.binPtOut) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩) (g t : ℕ) :
    (convertDrawing p).eval inp (g+4) t .concat 1 =
      some ⟨{w := w+1}, (x t)*2 + cvTweakBit p w (x t)⟩ := by
  rw [(convertDrawing p).eval_binary0 inp (cv_prim_concat p) (cv_driver_concat1 p)
    (cv_driver_concat2 p) rfl rfl rfl rfl (by intro n h; cases h)]
  rw [cv_reint_eval p w inp x hx (g+1) t, cv_tweak_eval p w hw hch hc inp x hx g t]
  simp [Prim.evalComb, Prim.concatOk]

private theorem cv_force1_eval (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (hch : 0 ≤ p.binPtIn - p.binPtOut) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩) (g t : ℕ) :
    (convertDrawing p).eval inp (g+5) t .force1 1 =
      some ⟨{w := w+1, arith := .signed, bp := p.binPtIn+1},
        (x t)*2 + cvTweakBit p w (x t)⟩ := by
  rw [(convertDrawing p).eval_unary0 inp (cv_prim_force1 p) (cv_driver_force1 p) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [cv_concat_eval p w hw hch hc inp x hx g t]
  rfl

private theorem cv_force2_eval (p : ConvertP)
    (inp : ℕ → ℕ → Option TV) (g t : ℕ) :
    (convertDrawing p).eval inp (g+2) t .force2 1 =
      some ⟨{w := (p.binPtIn+1).toNat, bp := p.binPtIn+1}, cvAHBits p⟩ := by
  rw [(convertDrawing p).eval_unary0 inp (cv_prim_force2 p) (cv_driver_force2 p) rfl rfl rfl rfl
    (by intro n h; cases h)]
  rw [(convertDrawing p).eval_constant inp (cv_prim_ah p)]
  rfl

/-- The two adder input values, after the two reinterprets. -/
def cvRawSum (p : ConvertP) (w x : ℕ) : ℤ :=
  ofBits true (w+1) (x*2 + cvTweakBit p w x) + (cvAHBits p : ℤ)

/-- Exact output of the adder's `evalComb`, including overflow handling. -/
def cvRawWord (p : ConvertP) (w x : ℕ) : ℕ :=
  toBits p.nBitsOut (fit p.o true p.nBitsOut
    (requant .truncate (cvRawSum p w x) (p.binPtIn+1) p.binPtOut))

private theorem cv_adder_inputs (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (hch : 0 ≤ p.binPtIn - p.binPtOut) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩) (g t : ℕ) :
    (convertDrawing p).inputsAll inp (g+5) .adder 2 t =
      some [⟨{w := w+1, arith := .signed, bp := p.binPtIn+1},
                (x t)*2 + cvTweakBit p w (x t)⟩,
            ⟨{w := (p.binPtIn+1).toNat, bp := p.binPtIn+1}, cvAHBits p⟩] := by
  simp [Netlist.inputsAll, cv_driver_adder1, cv_driver_adder2, List.range_succ,
    cv_force1_eval p w hw hch hc inp x hx g t,
    cv_force2_eval p inp (g+3) t]

private theorem cv_adder_comb (p : ConvertP) (w x : ℕ) :
    (Prim.addUser .signed p.nBitsOut p.binPtOut .truncate p.o p.latency).evalComb
      [⟨{w := w+1, arith := .signed, bp := p.binPtIn+1}, x*2 + cvTweakBit p w x⟩,
       ⟨{w := (p.binPtIn+1).toNat, bp := p.binPtIn+1}, cvAHBits p⟩] =
      some ⟨cvOutputTy p, cvRawWord p w x⟩ := by
  simp [Prim.evalComb, cvOutputTy, cvRawWord, cvRawSum, TV.val, Fixed.ofBits]

private theorem cv_out_raw (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (hch : 0 ≤ p.binPtIn - p.binPtOut) (hc : cvChop p < w)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩) (g t : ℕ) :
    (convertDrawing p).eval inp (g+7) t .out 1 =
      some ⟨cvOutputTy p, delayed p.latency 0 (fun t => cvRawWord p w (x t)) t⟩ := by
  rw [(convertDrawing p).eval_outport inp (cv_prim_out p) (cv_driver_out p)]
  rw [(convertDrawing p).eval_comb inp (cv_prim_adder p) rfl rfl (by intro n h; cases h)]
  simp only [Prim.arity, Prim.latency,
    cv_adder_inputs p w hw hch hc inp x hx g, Option.bind_some, cv_adder_comb]
  by_cases hL : p.latency = 0
  · simp [delayed, hL]
  · by_cases ht : p.latency ≤ t
    · simp [delayed, hL, ht]
    · simp [delayed, hL, ht]

private theorem cv_almost_half_bounds (q : Quant) (c n : ℕ) (hcn : c ≤ n) :
    0 ≤ almostHalf q c ∧ almostHalf q c < (2 : ℤ)^n := by
  have hp : (0 : ℤ) < 2^c := by positivity
  have hn : (0 : ℤ) < 2^n := by positivity
  have hpw : (2 : ℤ)^c ≤ 2^n := pow_le_pow_right₀ (by norm_num) hcn
  cases q <;> simp [almostHalf] <;> omega

private theorem cv_ah_cast (p : ConvertP) (ho : 0 ≤ p.binPtOut)
    (_hch : 0 ≤ p.binPtIn - p.binPtOut) :
    (cvAHBits p : ℤ) = almostHalf (cvQuant p) (cvChop p) := by
  have hc : cvChop p ≤ (p.binPtIn+1).toNat := by
    unfold cvChop
    apply Int.toNat_le_toNat
    omega
  obtain ⟨ha, hb⟩ := cv_almost_half_bounds (cvQuant p) (cvChop p) (p.binPtIn+1).toNat hc
  have hs : fit .saturate false (p.binPtIn+1).toNat (almostHalf (cvQuant p) (cvChop p)) =
      almostHalf (cvQuant p) (cvChop p) := by
    simp [fit, lo, hi, max_eq_right ha, min_eq_right (by omega :
      almostHalf (cvQuant p) (cvChop p) ≤ 2^(p.binPtIn+1).toNat - 1)]
  unfold cvAHBits toBits
  rw [hs, Int.emod_eq_of_lt ha hb, Int.toNat_of_nonneg ha]

private theorem cv_requant (p : ConvertP) (Y : ℤ) (hch : 0 ≤ p.binPtIn-p.binPtOut) :
    requant .truncate Y (p.binPtIn+1) p.binPtOut = Y / 2^(cvChop p+1) := by
  have hp : ¬p.binPtOut ≥ p.binPtIn+1 := by omega
  have he : (p.binPtIn+1-p.binPtOut).toNat = cvChop p+1 := by
    unfold cvChop
    have h := Int.toNat_of_nonneg hch
    omega
  simp [requant, hp, Fixed.round, he]

private theorem cv_round_zero (q : Quant) (X : ℤ) : Fixed.round q X 0 = X := by
  cases q <;> simp [Fixed.round]

private theorem cv_round_effective (p : ConvertP) (X : ℤ) :
    Fixed.round (cvQuant p) X (cvChop p) = Fixed.round p.q X (cvChop p) := by
  by_cases heq : p.binPtOut = p.binPtIn
  · have hc : cvChop p = 0 := by simp [cvChop, heq]
    simp [hc, cv_round_zero]
  · simp [cvQuant, heq]

/-- Output word specified by fixed-point rounding followed by overflow fitting and encoding. -/
def cvWord (p : ConvertP) (w x : ℕ) : ℕ :=
  toBits p.nBitsOut (fit p.o true p.nBitsOut
    (Fixed.round p.q (ofBits true w x) (cvChop p)))

private theorem cv_tweak_model (q : Quant) (c w x : ℕ) (X : ℤ)
    (hs : (x / 2^(w-1) % 2 = 1) ↔ X < 0)
    (hk : ((x / 2^c % 2 : ℕ) : ℤ) = X / 2^c % 2) :
    (cvGate q (cvSelected q c w x) : ℤ) = tweak q X c := by
  have hks : x / 2^c % 2 = 0 ∨ x / 2^c % 2 = 1 := by
    have h := Nat.mod_lt (x / 2^c) (by decide : 0 < 2)
    omega
  have hss : x / 2^(w-1) % 2 = 0 ∨ x / 2^(w-1) % 2 = 1 := by
    have h := Nat.mod_lt (x / 2^(w-1)) (by decide : 0 < 2)
    omega
  rcases hks with hk0 | hk1 <;> rcases hss with hs0 | hs1 <;>
    cases q <;> simp_all [cvGate, cvSelected, cvMsb, tweak] <;> omega

private theorem cv_word_of_sum (p : ConvertP) (w x : ℕ)
    (hch : 0 ≤ p.binPtIn-p.binPtOut)
    (hsum : cvRawSum p w x = 2 * ofBits true w x + almostHalf (cvQuant p) (cvChop p) +
      tweak (cvQuant p) (ofBits true w x) (cvChop p)) :
    cvRawWord p w x = cvWord p w x := by
  unfold cvRawWord cvWord
  rw [cv_requant p _ hch, hsum]
  change toBits p.nBitsOut (fit p.o true p.nBitsOut
    (circuit (cvQuant p) (ofBits true w x) (cvChop p))) = _
  rw [convert_round, cv_round_effective]

/-- A generated slice can be outside the input even though the generator succeeds:
this is why the input-width condition is part of the correctness domain. -/
def cvInvalidSliceWitness : ConvertP := ⟨2, 2, 0, .truncate, .wrap, 0⟩

def cvInvalidSliceInput : ℕ → ℕ → Option TV :=
  fun _ _ => some ⟨cvInputTy cvInvalidSliceWitness 2, 0⟩

theorem convert_invalid_slice_example :
    ∃ nl, convertNl cvInvalidSliceWitness = .ok nl ∧
      nl.eval cvInvalidSliceInput 7 0 .out 1 = none := by
  refine ⟨convertDrawing cvInvalidSliceWitness,
    convert_eq cvInvalidSliceWitness (by decide), ?_⟩
  decide

private theorem cv_sum_of_bitfacts (p : ConvertP) (w x : ℕ)
    (ho : 0 ≤ p.binPtOut) (hch : 0 ≤ p.binPtIn-p.binPtOut)
    (happend : ofBits true (w+1) (x*2 + cvTweakBit p w x) =
      2 * ofBits true w x + (cvTweakBit p w x : ℤ))
    (hs : (x / 2^(w-1) % 2 = 1) ↔ ofBits true w x < 0)
    (hk : ((x / 2^(cvChop p) % 2 : ℕ) : ℤ) = ofBits true w x / 2^(cvChop p) % 2) :
    cvRawSum p w x = 2 * ofBits true w x + almostHalf (cvQuant p) (cvChop p) +
      tweak (cvQuant p) (ofBits true w x) (cvChop p) := by
  have ht := cv_tweak_model (cvQuant p) (cvChop p) w x (ofBits true w x) hs hk
  change (cvTweakBit p w x : ℤ) = _ at ht
  rw [cvRawSum, happend, cv_ah_cast p ho hch, ht]
  ring

/-- A negative output binary point can make the `almost_half` constant too narrow.
Here the valid slice reads bit 2 of a four-bit input, but the one-bit constant
saturates 3 to 1 and causes the drawn result to disagree with rounding. -/
def cvConstantClippingWitness : ConvertP := ⟨0, 4, -2, .roundDown, .wrap, 0⟩

def cvConstantClippingInput : ℕ → ℕ → Option TV :=
  fun _ _ => some ⟨cvInputTy cvConstantClippingWitness 4, 3⟩

theorem convert_constant_clipping_example :
    ∃ nl, convertNl cvConstantClippingWitness = .ok nl ∧
      nl.eval cvConstantClippingInput 7 0 .out 1 =
        some ⟨{w := 4, arith := .signed, bp := -2}, 0⟩ ∧
      Fixed.round .roundDown (ofBits true 4 3) 2 = 1 := by
  refine ⟨convertDrawing cvConstantClippingWitness,
    convert_eq cvConstantClippingWitness (by decide), ?_, ?_⟩ <;> decide

/-- The adder word equals the fixed-point specification for every fitted input. -/
theorem cvRawWord_correct (p : ConvertP) (w x : ℕ)
    (hw : 0 < w) (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn)
    (hc : cvChop p < w) (hx : x < 2^w) :
    cvRawWord p w x = cvWord p w x := by
  have hch : 0 ≤ p.binPtIn-p.binPtOut := by omega
  have happend := ofBits_append_bit w x (cvTweakBit p w x) hw hx
    (cv_gate_lt _ _)
  have hs := ofBits_sign_bit w x hw hx
  have hk := ofBits_kept_bit w x (cvChop p) hw hx hc
  exact cv_word_of_sum p w x hch (cv_sum_of_bitfacts p w x ho hch happend hs hk)

/-- Every valid input stream is converted by the actual eleven-block generated
netlist. The selected slice must lie in the input word, and nonnegative output
binary point ensures that the generated constant does not saturate. Both
output overflow modes and all seven quantizers are covered, with arbitrary
output width and latency. Power-up output bits are zero. -/
theorem convert_correct (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn)
    (hc : cvChop p < w) (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩)
    (hfit : ∀ t, x t < 2^w) (f : ℕ) (hf : 7 ≤ f) :
    ∃ nl, convertNl p = .ok nl ∧ ∀ t,
      nl.eval inp f t .out 1 =
        some ⟨cvOutputTy p, delayed p.latency 0 (fun t => cvWord p w (x t)) t⟩ := by
  refine ⟨convertDrawing p, convert_eq p hio, ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g+7 := ⟨f-7, by omega⟩
  have hch : 0 ≤ p.binPtIn-p.binPtOut := by omega
  have heq : (fun t => cvRawWord p w (x t)) = (fun t => cvWord p w (x t)) := by
    funext t
    exact cvRawWord_correct p w (x t) hw ho hio hc (hfit t)
  intro t
  rw [← heq]
  exact cv_out_raw p w hw hch hc inp x hx g t

/-- The data-output contract for any netlist returned by the actual generator. -/
theorem convert_eval (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn)
    (hc : cvChop p < w) (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩)
    (hfit : ∀ t, x t < 2^w) (f : ℕ) (hf : 7 ≤ f)
    (nl : Netlist CV) (hg : convertNl p = .ok nl) : ∀ t,
      nl.eval inp f t .out 1 =
        some ⟨cvOutputTy p, delayed p.latency 0 (fun t => cvWord p w (x t)) t⟩ := by
  obtain ⟨nl', hg', he⟩ := convert_correct p w hw ho hio hc inp x hx hfit f hf
  have h : nl' = nl := Except.ok.inj (hg'.symm.trans hg)
  simpa [h] using he

/-- Before the configured latency, the output has its declared type and zero bits. -/
theorem convert_eval_startup (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn)
    (hc : cvChop p < w) (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩)
    (hfit : ∀ t, x t < 2^w) (f : ℕ) (hf : 7 ≤ f)
    (nl : Netlist CV) (hg : convertNl p = .ok nl) (t : ℕ) (ht : t < p.latency) :
    nl.eval inp f t .out 1 = some ⟨cvOutputTy p, 0⟩ := by
  rw [convert_eval p w hw ho hio hc inp x hx hfit f hf nl hg t, delayed_of_lt 0 _ ht]

/-- After the configured latency, the output is the rounded, fitted and encoded
input from that many cycles earlier. -/
theorem convert_eval_after (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn)
    (hc : cvChop p < w) (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩)
    (hfit : ∀ t, x t < 2^w) (f : ℕ) (hf : 7 ≤ f)
    (nl : Netlist CV) (hg : convertNl p = .ok nl) (t : ℕ) (ht : p.latency ≤ t) :
    nl.eval inp f t .out 1 = some ⟨cvOutputTy p, cvWord p w (x (t - p.latency))⟩ := by
  rw [convert_eval p w hw ho hio hc inp x hx hfit f hf nl hg t, delayed_of_le 0 _ ht]

/-- For positive output width, decoding the actual output recovers the overflow-fitted
rounded integer, including zero during pipeline startup. -/
theorem convert_eval_value (p : ConvertP) (w : ℕ)
    (hw : 0 < w) (hout : 0 < p.nBitsOut)
    (ho : 0 ≤ p.binPtOut) (hio : p.binPtOut ≤ p.binPtIn)
    (hc : cvChop p < w) (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨cvInputTy p w, x t⟩)
    (hfit : ∀ t, x t < 2^w) (f : ℕ) (hf : 7 ≤ f)
    (nl : Netlist CV) (hg : convertNl p = .ok nl) (t : ℕ) :
    (nl.eval inp f t .out 1).map TV.val = some
      (delayed p.latency 0 (fun s => fit p.o true p.nBitsOut
        (Fixed.round p.q (ofBits true w (x s)) (cvChop p))) t) := by
  rw [convert_eval p w hw ho hio hc inp x hx hfit f hf nl hg t]
  simp only [Option.map_some, delayed]
  split_ifs
  · simp [TV.val, cvOutputTy, cvWord, ofBits_toBits_fit_signed _ _ _ hout]
  · simp [TV.val, cvOutputTy, ofBits]

end Casper.Convert
