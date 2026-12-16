import CasperLean.Blocks.BusRunProofs
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks
open Casper.HW

/-- Admissible finite-width model words. Metadata is unrestricted: this is raw-bit
packing, not fixed-point addition. Boolean-tagged words are included as well.
Actual vendor type acceptance is a separate source-to-model boundary. -/
def RiToCInput (v : TV) : Prop := 0 < v.ty.w ∧ v.bits < 2^v.ty.w

/-- Independent interface contract: the low field is imaginary, high field real,
and no bits outside the two fields or noncanonical output metadata are allowed. -/
def RiToCWord (re im output : TV) : Prop :=
  output.ty = {w := re.ty.w + im.ty.w} ∧
  output.bits < 2^(re.ty.w + im.ty.w) ∧
  output.bits % 2^im.ty.w = im.bits ∧
  output.bits / 2^im.ty.w = re.bits ∧
  output.val = (output.bits : ℤ)

/-- Exhaustive optional-value extension, including missing/short histories.
It imposes no output premise and does not interpret absence as a physical bit. -/
def RiToCSample (re im output : Option TV) : Prop :=
  output = (do
    let r ← re
    let i ← im
    pure ⟨{w := r.ty.w + i.ty.w}, r.bits * 2^i.ty.w + i.bits⟩)

private def rcPrefix (T : ℕ) (f : ℕ → Option TV) : Array (Option TV) :=
  (List.range (T+1)).toArray.map f

private def unaryPrefix (T : ℕ) (p : Prim) (xs : Array (Option TV)) : Array (Option TV) :=
  rcPrefix T fun t => do p.evalComb (← [xs[t]?.getD none].mapM id)

private def binaryPrefix (T : ℕ) (p : Prim) (xs ys : Array (Option TV)) : Array (Option TV) :=
  rcPrefix T fun t => do p.evalComb (← [xs[t]?.getD none, ys[t]?.getD none].mapM id)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem rcRawShape (T : ℕ) (ins : Array (Array (Option TV))) :
    riToC.run ins T =
      #[binaryPrefix T (.concat 2)
        (unaryPrefix T (.reinterpret .unsigned 0) (rcPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none))
        (unaryPrefix T (.reinterpret .unsigned 0) (rcPrefix T fun t => (ins[1]?.bind (·[t]?)).getD none))] := by
  have hf : ∀ (i : ℕ) (h : i < 6), [false, false, false, false, false, false][i] = false := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp [hf, Netlist.run, riToC, Netlist.driver, Prim.arity, Prim.outPorts,
    Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, rcPrefix, unaryPrefix, binaryPrefix]

/-- Exact optimized runner shape on the six actual nodes and five wires. -/
theorem riToC_complete_shape (T : ℕ) (ins : Array (Array (Option TV))) :
    riToC.run ins T = #[rcPrefix T fun t => do
      let r ← (ins[0]?.bind (·[t]?)).getD none
      let i ← (ins[1]?.bind (·[t]?)).getD none
      pure ⟨{w := r.ty.w + i.ty.w}, r.bits * 2^i.ty.w + i.bits⟩] := by
  rw [rcRawShape]
  congr 2
  apply Array.ext_getElem?
  intro t
  by_cases ht : t < T+1
  · simp only [binaryPrefix, unaryPrefix, rcPrefix, Array.getElem?_map,
      List.getElem?_toArray, List.getElem?_range ht, Option.map_some]
    simp only [Option.getD_some]
    cases (ins[0]?.bind (·[t]?)).getD none <;>
      cases (ins[1]?.bind (·[t]?)).getD none <;> simp [Prim.evalComb, Prim.concatOk]
  · simp [binaryPrefix, rcPrefix, ht]

/-- All cycles, horizons, widths, metadata, and optional histories. -/
theorem riToC_complete_sample (T t : ℕ) (ins : Array (Array (Option TV)))
    (ht : t ≤ T) :
    RiToCSample ((ins[0]?.bind (·[t]?)).getD none)
      ((ins[1]?.bind (·[t]?)).getD none)
      (((riToC.run ins T)[0]?.bind (·[t]?)).getD none) := by
  rw [riToC_complete_shape]
  simp [RiToCSample, rcPrefix, show t < T+1 by omega]

/-- Arithmetic realization of the independent quotient/remainder field spec. -/
theorem riToC_word_pack (re im : TV) (hr : RiToCInput re) (hi : RiToCInput im) :
    RiToCWord re im ⟨{w := re.ty.w + im.ty.w}, re.bits * 2^im.ty.w + im.bits⟩ := by
  have hp : 0 < 2^im.ty.w := Nat.pow_pos (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right hr.2 hp
  have hbound : re.bits * 2^im.ty.w + im.bits < 2^(re.ty.w + im.ty.w) := by
    rw [Nat.pow_add]
    have hsucc : re.bits + 1 ≤ 2^re.ty.w := hr.2
    have hmul2 := Nat.mul_le_mul_right (2^im.ty.w) hsucc
    nlinarith [hi.2]
  refine ⟨rfl, hbound, ?_, ?_, ?_⟩
  · simpa [Nat.mul_comm] using (Nat.mul_add_mod (2^im.ty.w) re.bits im.bits).trans
      (Nat.mod_eq_of_lt hi.2)
  · rw [Nat.mul_comm re.bits, Nat.mul_add_div hp, Nat.div_eq_of_lt hi.2, Nat.add_zero]
  · simp [TV.val, Casper.Fixed.ofBits]

/-- Field specification determines a unique output, including all metadata. -/
theorem riToC_word_unique (re im x y : TV) (hx : RiToCWord re im x)
    (hy : RiToCWord re im y) : x = y := by
  have hxb := Nat.mod_add_div x.bits (2^im.ty.w)
  have hyb := Nat.mod_add_div y.bits (2^im.ty.w)
  rw [hx.2.2.1, hx.2.2.2.1] at hxb
  rw [hy.2.2.1, hy.2.2.2.1] at hyb
  have hbits : x.bits = y.bits := hxb.symm.trans hyb
  have hty : x.ty = y.ty := hx.1.trans hy.1.symm
  cases x
  cases y
  simp_all

/-- Public complete theorem: legal data alone gives a present output and the
independent full word contract, with no schedule/output/step assumption. -/
theorem riToC_public_value (T t : ℕ) (ins : Array (Array (Option TV)))
    (re im : TV) (ht : t ≤ T) (hr : RiToCInput re) (hi : RiToCInput im)
    (hre : (ins[0]?.bind (·[t]?)).getD none = some re)
    (him : (ins[1]?.bind (·[t]?)).getD none = some im) :
    ∃ y, (((riToC.run ins T)[0]?.bind (·[t]?)).getD none) = some y ∧
      RiToCWord re im y :=
  ⟨_, riToC_run_value T t ins re im ht hre him, riToC_word_pack re im hr hi⟩

/-- Exactly one public stream of horizon+1 slots, independent of input presence. -/
theorem riToC_output_shape (T : ℕ) (ins : Array (Array (Option TV))) :
    ∃ stream, riToC.run ins T = #[stream] ∧ stream.size = T+1 := by
  rw [riToC_complete_shape]
  exact ⟨_,rfl,by simp [rcPrefix]⟩

/-- The complete primitive whitelist rules out state, delays, hidden library
semantics, extra output/control/ready/valid/reset/enable ports. -/
def RiToCPrimitive : Prim → Prop
  | .inport k => k = 1 ∨ k = 2
  | .outport k => k = 1
  | .reinterpret .unsigned 0 | .concat 2 => True
  | _ => False

theorem riToC_interface :
    (∀ b p, (b,p) ∈ riToC.blocks → RiToCPrimitive p ∧
      p.stateful = false ∧ p.latency = 0) ∧
    riToC.blocks.length = 6 ∧ riToC.wires.length = 5 := by
  constructor
  · intro b p h
    simp only [riToC, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp [RiToCPrimitive, Prim.stateful, Prim.latency]
  · exact ⟨rfl,rfl⟩

/-- History/initialization/control independence: identical current data gives
identical current output, regardless of the rest of either history or horizon. -/
theorem riToC_same_cycle (T T' t t' : ℕ) (ins ins' : Array (Array (Option TV)))
    (ht : t ≤ T) (ht' : t' ≤ T')
    (hr : (ins[0]?.bind (·[t]?)).getD none = (ins'[0]?.bind (·[t']?)).getD none)
    (hi : (ins[1]?.bind (·[t]?)).getD none = (ins'[1]?.bind (·[t']?)).getD none) :
    (((riToC.run ins T)[0]?.bind (·[t]?)).getD none) =
    (((riToC.run ins' T')[0]?.bind (·[t']?)).getD none) := by
  have h := riToC_complete_sample T t ins ht
  have h' := riToC_complete_sample T' t' ins' ht'
  simp only [RiToCSample] at h h'
  rw [h,h',hr,hi]

/-- Pointwise bit ordering, including unequal widths. The imaginary field occupies
indices below its width; real bit j occupies index imaginary-width+j. -/
theorem riToC_word_bits (re im output : TV) (h : RiToCWord re im output) :
    (∀ j < im.ty.w, output.bits.testBit j = im.bits.testBit j) ∧
    (∀ j < re.ty.w, output.bits.testBit (im.ty.w+j) = re.bits.testBit j) := by
  constructor
  · intro j hj
    have hb := congrArg (fun n : ℕ => n.testBit j) h.2.2.1
    simpa [Nat.testBit_mod_two_pow, hj] using hb
  · intro j hj
    have hb := congrArg (fun n : ℕ => n.testBit j) h.2.2.2.1
    simpa [Nat.testBit_div_two_pow, Nat.add_comm] using hb

/-- Every positive width and every metadata choice has an admissible zero word. -/
theorem riToC_admissible (ty : Ty) (hw : 0 < ty.w) :
    RiToCInput ⟨ty,0⟩ := ⟨hw,Nat.pow_pos (by omega)⟩

/-- Zero, one, and the maximum-width word are all legal for every positive width,
with arbitrary signed/unsigned, binary point, and Boolean metadata. -/
theorem riToC_boundary_inputs (ty : Ty) (hw : 0 < ty.w) :
    RiToCInput ⟨ty,0⟩ ∧ RiToCInput ⟨ty,1⟩ ∧ RiToCInput ⟨ty,2^ty.w-1⟩ := by
  have hp : 1 < 2^ty.w := Nat.one_lt_two_pow (by omega)
  exact ⟨riToC_admissible ty hw, ⟨hw,hp⟩, ⟨hw,by dsimp; omega⟩⟩

/-- Productive legal traces exist for every pair of positive widths and all type
metadata, at every arbitrary cycle; in particular no initialization cycle is lost. -/
theorem riToC_productive (rty ity : Ty) (hr : 0 < rty.w) (hi : 0 < ity.w)
    (T t : ℕ) (ht : t ≤ T) :
    ∃ y, (((riToC.run
      #[(List.range (T+1)).toArray.map (fun _ => some (⟨rty,0⟩ : TV)),
        (List.range (T+1)).toArray.map (fun _ => some (⟨ity,0⟩ : TV))]
      T)[0]?.bind (·[t]?)).getD none) = some y ∧
      RiToCInput ⟨rty,0⟩ ∧ RiToCInput ⟨ity,0⟩ ∧ RiToCWord ⟨rty,0⟩ ⟨ity,0⟩ y := by
  refine ⟨_, riToC_run_value T t _ ⟨rty,0⟩ ⟨ity,0⟩ ht ?_ ?_,
    riToC_admissible rty hr,riToC_admissible ity hi,
    riToC_word_pack _ _ (riToC_admissible rty hr) (riToC_admissible ity hi)⟩ <;>
    simp [show t < T+1 by omega]

/-- Arbitrary infinite histories are interpreted by any sufficiently long finite
prefix. Every natural clock is quantified, not a fixed simulation bound. -/
theorem riToC_history (re im : ℕ → Option TV) (T t : ℕ) (ht : t ≤ T) :
    RiToCSample (re t) (im t)
      (((riToC.run #[(List.range (T+1)).toArray.map re,
        (List.range (T+1)).toArray.map im] T)[0]?.bind (·[t]?)).getD none) := by
  have h := riToC_complete_sample T t
    #[(List.range (T+1)).toArray.map re,(List.range (T+1)).toArray.map im] ht
  simpa [show t < T+1 by omega] using h

/-- Public hierarchy semantics has the same complete optional contract for all
fuel values: fuel is not hardware latency or a correctness precondition. -/
theorem riToC_complete_sem (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (ht : t ≤ T) :
    RiToCSample ((ins[0]?.bind (·[t]?)).getD none)
      ((ins[1]?.bind (·[t]?)).getD none)
      (((Netlist.sem fuel (.ok riToC) ins T)[0]?.bind (·[t]?)).getD none) :=
  riToC_complete_sample T t ins ht

/-- Concrete legal unequal-width nonidentity/order witness: real 1 at width2,
imaginary 0 at width1 packs to 2 at width3. Swapping their roles yields 1. -/
theorem riToC_nonidentity :
    RiToCInput (⟨{w:=2},1⟩ : TV) ∧ RiToCInput (⟨{w:=1},0⟩ : TV) ∧
    riToC.out (fun k _ => if k = 1 then some ⟨{w:=2},1⟩ else some ⟨{w:=1},0⟩) 0 1 0 =
      some ⟨{w:=3},2⟩ ∧
    riToC.out (fun k _ => if k = 1 then some ⟨{w:=1},0⟩ else some ⟨{w:=2},1⟩) 0 1 0 =
      some ⟨{w:=3},1⟩ ∧ (2:ℕ) ≠ 1 := by
  refine ⟨by simp [RiToCInput],by simp [RiToCInput],?_,?_,by decide⟩
  · exact riToC_out_value _ ⟨{w:=2},1⟩ ⟨{w:=1},0⟩ 0 0 rfl rfl
  · exact riToC_out_value _ ⟨{w:=1},0⟩ ⟨{w:=2},1⟩ 0 0 rfl rfl

/-- Missingness is exact: both same-cycle inputs are necessary and sufficient for
a present output. There is no hidden valid flag, fairness, warmup or history gate. -/
theorem riToC_presence (T t : ℕ) (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    (((riToC.run ins T)[0]?.bind (·[t]?)).getD none).isSome =
      (((ins[0]?.bind (·[t]?)).getD none).isSome &&
       ((ins[1]?.bind (·[t]?)).getD none).isSome) := by
  have h := riToC_complete_sample T t ins ht
  simp only [RiToCSample] at h
  rw [h]
  cases (ins[0]?.bind (·[t]?)).getD none <;>
    cases (ins[1]?.bind (·[t]?)).getD none <;> rfl

/-- Combined independent complete contract for the actual optimized run. Every
pair of positive finite widths, every metadata choice, every time and history is
quantified. A source block with no mask parameters has a single static drawing. -/
theorem riToC_complete (T t : ℕ) (ins : Array (Array (Option TV)))
    (re im : TV) (ht : t ≤ T) (hr : RiToCInput re) (hi : RiToCInput im)
    (hre : (ins[0]?.bind (·[t]?)).getD none = some re)
    (him : (ins[1]?.bind (·[t]?)).getD none = some im) :
    ∃ y, (((riToC.run ins T)[0]?.bind (·[t]?)).getD none) = some y ∧
      RiToCWord re im y ∧
      (∀ j < im.ty.w, y.bits.testBit j = im.bits.testBit j) ∧
      (∀ j < re.ty.w, y.bits.testBit (im.ty.w+j) = re.bits.testBit j) := by
  obtain ⟨y,hy,hw⟩ := riToC_public_value T t ins re im ht hr hi hre him
  exact ⟨y,hy,hw,riToC_word_bits re im y hw⟩

end Casper.Blocks

namespace Casper.Blocks.RiToC.Simulink
open Casper.Simulink Casper.HW

def inputs (re im : Ty) : Ports := join (single re) (single im)
def outputs (re im : Ty) : Ports := single (packed (re.w + im.w))

def block (re im : Ty) : SimulinkBlock (inputs re im) (outputs re im) :=
  Bridge.dataBlock (.ok riToC) Bridge.binary (fun _ => 0) 0

/-- The high and low fields survive packing into a single fitted port word. -/
theorem spec (re im : Ty) (hr : 0 < re.w) (hi : 0 < im.w)
    (x : Stream (inputs re im)) (t : Nat) :
    RiToCWord ((x t).tv (.inl ())) ((x t).tv (.inr ()))
      (((block re im).run x t).tv ()) := by
  obtain ⟨y, hy, hw, _⟩ := riToC_complete t t (Bridge.binary x t)
    ((x t).tv (.inl ())) ((x t).tv (.inr ())) le_rfl
    ⟨hr, ((x t).data (.inl ())).isLt⟩ ⟨hi, ((x t).data (.inr ())).isLt⟩
    (Bridge.binary_read0 x t t le_rfl) (Bridge.binary_read1 x t t le_rfl)
  have hb : y.bits < 2 ^ y.ty.w := by rw [hw.1]; exact hw.2.1
  have he : ((block re im).run x t).tv () = y :=
    Bridge.data_exact (q := outputs re im) (.ok riToC) Bridge.binary (fun _ => 0) 0 x t () y hy hw.1 hb
  rw [he]
  exact hw

theorem sync (re im : Ty) : SyncContract (block re im) 0 :=
  Bridge.data_sync _ _ _ _ rfl rfl

end Casper.Blocks.RiToC.Simulink
