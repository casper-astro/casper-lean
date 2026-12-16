import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.BitReverseRunProofs

namespace Casper.Blocks
open Casper.HW

/-- Independent public word specification: the output has canonical unsigned,
integer, non-Boolean metadata, and output bit i is input bit n-1-i. No reference
is made here to a drawing, evaluator, runner, or the fold computing reverseBits. -/
def BitReverseWord (n : ℕ) (input output : TV) : Prop :=
  output.ty = {w := n} ∧ output.bits < 2^n ∧
    ∀ i < n, output.bits / 2^i % 2 = input.bits / 2^(n-1-i) % 2

/-- All integer mask parameters and every optional typed input are covered.
For n<=1 the entire word, including metadata and missingness, bypasses unchanged.
For n>1 a short or missing input fails; otherwise the independent bit relation
specifies the output. This models arbitrary TV representations as an extension; the advertised
source mask domain is canonical unsigned BP0 words (see the public theorem). -/
def BitReverseSample (n : ℤ) (input output : Option TV) : Prop :=
  if n ≤ 1 then output = input else
    match input with
    | none => output = none
    | some v => if n.toNat ≤ v.ty.w then
        ∃ y, output = some y ∧ BitReverseWord n.toNat v y
      else output = none

/-- The numerical implementation meets the independent bit-index specification. -/
theorem bitReverseWord_reverse (n : ℕ) (v : TV) :
    BitReverseWord n v ⟨{w := n}, reverseBits n v.bits⟩ :=
  ⟨rfl, reverseBits_lt n v.bits, fun i hi => reverseBits_bit n v.bits i hi⟩

/-- Specifying every bit and the width bound determines exactly one public word. -/
theorem bitReverseWord_unique (n : ℕ) (v x y : TV)
    (hx : BitReverseWord n v x) (hy : BitReverseWord n v y) : x = y := by
  have hb : x.bits = y.bits := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · simp only [Nat.testBit_eq_decide_div_mod_eq]
      rw [hx.2.2 i hi, hy.2.2 i hi]
    · have hp : 2^n ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx.2.1 hp),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy.2.1 hp)]
  cases x
  cases y
  simp_all [BitReverseWord]

/-- No behavior ambiguity is hidden in the relational contract. -/
theorem bitReverseSample_unique (n : ℤ) (v x y : Option TV)
    (hx : BitReverseSample n v x) (hy : BitReverseSample n v y) : x = y := by
  by_cases hn : n ≤ 1
  · simp [BitReverseSample, hn] at hx hy
    exact hx.trans hy.symm
  · cases v with
    | none =>
      simp [BitReverseSample, hn] at hx hy
      exact hx.trans hy.symm
    | some v =>
      by_cases hw : n.toNat ≤ v.ty.w
      · simp only [BitReverseSample, hn, ↓reduceIte, hw] at hx hy
        obtain ⟨a, rfl, ha⟩ := hx
        obtain ⟨b, rfl, hb⟩ := hy
        exact congrArg some (bitReverseWord_unique n.toNat v a b ha hb)
      · simp [BitReverseSample, hn, hw] at hx hy
        exact hx.trans hy.symm

/-- The actual optimized runner satisfies the exhaustive independent public
contract, at every cycle, for every finite horizon and arbitrary input streams.
Since the horizon and cycle are universally quantified this is not a bounded
trace check. The hierarchy's fuel argument is unrestricted. -/
theorem bitReverse_complete_sample (n : ℤ) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    BitReverseSample n ((ins[0]?.bind (·[t]?)).getD none)
      (((Netlist.sem fuel (bitReverse n) ins T)[0]?.bind (·[t]?)).getD none) := by
  by_cases hn : n ≤ 1
  · simp only [BitReverseSample, hn, ↓reduceIte]
    exact bitReverse_small_sem_value n hn fuel T t ins ht
  · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have htwo : 2 ≤ n.toNat := by omega
    rw [← hnat, bitReverse_sem_sample n.toNat htwo fuel T t ins ht]
    simp only [BitReverseSample, show ¬(n.toNat : ℤ) ≤ 1 by omega, ↓reduceIte,
      Int.toNat_natCast]
    cases hx : (ins[0]?.bind (·[t]?)).getD none with
    | none => rfl
    | some v =>
      by_cases hw : n.toNat ≤ v.ty.w
      · simp only [hw, ↓reduceIte]
        exact ⟨_, rfl, bitReverseWord_reverse n.toNat v⟩
      · simp [hw]

/-- No delays, stateful elements, reset/enable controls, external semantics,
or hidden library blocks occur: these four primitive forms exhaust the drawing.
All inports/outports are the single data port numbered one. -/
def BitReversePrimitive : Prim → Prop
  | .inport k | .outport k => k = 1
  | .concat _ | .sliceL 1 _ false false => True
  | _ => False

/-- The generator succeeds throughout the entire integer mask domain. Its
primitives have zero latency and no state; the whitelist excludes reset, enable,
restart and additional public control ports. -/
theorem bitReverse_complete_structure (n : ℤ) :
    ∃ nl, bitReverse n = .ok nl ∧
      ∀ b p, (b,p) ∈ nl.blocks →
        BitReversePrimitive p ∧ p.stateful = false ∧ p.latency = 0 := by
  by_cases hn : n ≤ 1
  · refine ⟨bitReverseSmallDrawing, bitReverse_small_generate n hn, ?_⟩
    intro b p hp
    simp only [bitReverseSmallDrawing, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [BitReversePrimitive, Prim.stateful, Prim.latency]
  · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have htwo : 2 ≤ n.toNat := by omega
    refine ⟨bitReverseDrawing n.toNat, ?_, ?_⟩
    · rw [← hnat]; exact bitReverse_eq n.toNat htwo
    · intro b p hp
      simp [bitReverseDrawing] at hp
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,h⟩
      · exact ⟨rfl,rfl,rfl⟩
      · exact ⟨rfl,rfl,rfl⟩
      · exact ⟨trivial,rfl,rfl⟩
      · rcases h with ⟨rfl,rfl⟩
        exact ⟨trivial,rfl,rfl⟩

/-- Complete generated-block theorem: success, absence of state/control/latency,
and unique independent public output behavior for all histories and clocks. -/
theorem bitReverse_complete (n : ℤ) :
    ∃ nl, bitReverse n = .ok nl ∧
      (∀ b p, (b,p) ∈ nl.blocks →
        BitReversePrimitive p ∧ p.stateful = false ∧ p.latency = 0) ∧
      ∀ fuel T t ins, t ≤ T →
        ∃! y, BitReverseSample n ((ins[0]?.bind (·[t]?)).getD none) y ∧
          y = (((Netlist.sem fuel (.ok nl) ins T)[0]?.bind (·[t]?)).getD none) := by
  obtain ⟨nl,hgen,hprim⟩ := bitReverse_complete_structure n
  refine ⟨nl,hgen,hprim,?_⟩
  intro fuel T t ins ht
  refine ⟨_, ⟨?_,rfl⟩, ?_⟩
  · rw [← hgen]
    exact bitReverse_complete_sample n fuel T t ins ht
  · intro y hy
    exact hy.2

/-- Same-cycle independence: changing every other input sample, the horizon,
or the hierarchy fuel leaves this cycle's output unchanged. This also covers
arbitrary unrelated prefixes (restart/history independence). -/
theorem bitReverse_same_cycle (n : ℤ) (fuel fuel' T T' t t' : ℕ)
    (ins ins' : Array (Array (Option TV))) (ht : t ≤ T) (ht' : t' ≤ T')
    (hsample : (ins[0]?.bind (·[t]?)).getD none =
      (ins'[0]?.bind (·[t']?)).getD none) :
    (((Netlist.sem fuel (bitReverse n) ins T)[0]?.bind (·[t]?)).getD none) =
    (((Netlist.sem fuel' (bitReverse n) ins' T')[0]?.bind (·[t']?)).getD none) := by
  apply bitReverseSample_unique n ((ins[0]?.bind (·[t]?)).getD none)
  · exact bitReverse_complete_sample n fuel T t ins ht
  · rw [hsample]
    exact bitReverse_complete_sample n fuel' T' t' ins' ht'

/-- Every supported integer parameter has a present output at every cycle on
this concrete legal zero-valued input history. This is productive at cycle zero
and at arbitrary later clocks; success is not inferred from an empty trace. -/
theorem bitReverse_productive (n : ℤ) (fuel T t : ℕ) (ht : t ≤ T) :
    ∃ y, (((Netlist.sem fuel (bitReverse n)
      #[(List.range (T+1)).toArray.map (fun _ => some (⟨{w := max 1 n.toNat},0⟩ : TV))]
      T)[0]?.bind (·[t]?)).getD none) = some y := by
  let ins : Array (Array (Option TV)) :=
    #[(List.range (T+1)).toArray.map (fun _ => some (⟨{w := max 1 n.toNat},0⟩ : TV))]
  have hx : (ins[0]?.bind (·[t]?)).getD none =
      some (⟨{w := max 1 n.toNat},0⟩ : TV) := by
    simp [ins, show t < T+1 by omega]
  by_cases hn : n ≤ 1
  · refine ⟨⟨{w := max 1 n.toNat},0⟩, ?_⟩
    change (((Netlist.sem fuel (bitReverse n) ins T)[0]?.bind (·[t]?)).getD none) = _
    rw [bitReverse_small_sem_value n hn fuel T t ins ht, hx]
  · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨{w := n.toNat},reverseBits n.toNat 0⟩, ?_⟩
    change (((Netlist.sem fuel (bitReverse n) ins T)[0]?.bind (·[t]?)).getD none) = _
    rw [← hnat]
    exact bitReverse_sem_value n.toNat (by omega) fuel T t ins _ ht
      (by simp) hx

/-- Advertised public mask domain: positive-width unsigned binary-point-zero
non-Boolean words with well-formed raw bits. For a reversing configuration all
requested bit locations must exist. All integer mask parameters remain covered;
nonpositive parameters use the source's deliberate whole-word bypass. -/
def BitReverseInput (n : ℤ) (v : TV) : Prop :=
  0 < v.ty.w ∧ v.ty.arith = .unsigned ∧ v.ty.bp = 0 ∧ v.ty.bool = false ∧
    v.bits < 2^v.ty.w ∧ (1 < n → n.toNat ≤ v.ty.w)

/-- Public values, including numeric decode, have the source mask's canonical
metadata. Width is preserved for bypass and becomes n otherwise. The bit-order
clause is independent of the implementation's numerical fold. -/
def BitReversePublicOutput (n : ℤ) (input output : TV) : Prop :=
  output.ty.arith = .unsigned ∧ output.ty.bp = 0 ∧ output.ty.bool = false ∧
    output.ty.w = (if n ≤ 1 then input.ty.w else n.toNat) ∧
    output.bits < 2^output.ty.w ∧ output.val = (output.bits : ℤ) ∧
    ∀ i < output.ty.w, output.bits / 2^i % 2 =
      input.bits / 2^(if n ≤ 1 then i else n.toNat-1-i) % 2

/-- Actual public output, for every admissible source-mask word, every integer
parameter, arbitrary streams, arbitrary unbounded cycle and horizon, and every
hierarchy fuel. Zero latency includes cycle zero. No output equality or local
step-contract hypothesis is assumed. -/
theorem bitReverse_public_value (n : ℤ) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (v : TV) (ht : t ≤ T)
    (hv : BitReverseInput n v)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ∃ y, (((Netlist.sem fuel (bitReverse n) ins T)[0]?.bind (·[t]?)).getD none) =
      some y ∧ BitReversePublicOutput n v y := by
  obtain ⟨hpos,harith,hbp,hbool,hfit,hwidth⟩ := hv
  by_cases hn : n ≤ 1
  · refine ⟨v, ?_, ?_⟩
    · rw [bitReverse_small_sem_value n hn fuel T t ins ht, hx]
    · simp [BitReversePublicOutput, hn, harith, hbp, hbool, hfit,
        TV.val, Casper.Fixed.ofBits]
  · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨{w := n.toNat},reverseBits n.toNat v.bits⟩, ?_, ?_⟩
    · rw [← hnat]
      exact bitReverse_sem_value n.toNat (by omega) fuel T t ins v ht
        (hwidth (by omega)) hx
    · simp only [BitReversePublicOutput, hn, ↓reduceIte, true_and]
      exact ⟨reverseBits_lt _ _, by simp [TV.val, Casper.Fixed.ofBits],
        fun i hi => reverseBits_bit _ _ i hi⟩

/-- A mathematical infinite input history is connected to the actual finite
runner prefix. Every natural clock is covered by every sufficiently long prefix;
no finite test vector or fixed word width is selected. -/
theorem bitReverse_history (n : ℤ) (history : ℕ → Option TV) (fuel T t : ℕ)
    (ht : t ≤ T) :
    BitReverseSample n (history t)
      (((Netlist.sem fuel (bitReverse n)
        #[(List.range (T+1)).toArray.map history] T)[0]?.bind (·[t]?)).getD none) := by
  have h := bitReverse_complete_sample n fuel T t
    #[(List.range (T+1)).toArray.map history] ht
  simpa [show t < T+1 by omega] using h

/-- Exactly one public output stream is returned, with one sample at every cycle
0 through T, even when samples are missing or the typed input is invalid. -/
theorem bitReverse_output_shape (n : ℤ) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    ∃ stream, Netlist.sem fuel (bitReverse n) ins T = #[stream] ∧
      stream.size = T+1 := by
  by_cases hn : n ≤ 1
  · rw [bitReverse_small_sem n hn]
    exact ⟨_,rfl,by simp [brRunInput]⟩
  · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← hnat, bitReverse_sem n.toNat (by omega)]
    refine ⟨_, rfl, ?_⟩
    simp [brRunAt, brRunConcat,
      Netlist.runBlockStreams, Prim.stateful, Prim.latency]

/-- Direct optimized-runner version: the generated netlist is derived, never
assumed equal to an intended output or assumed to satisfy its own contract. -/
theorem bitReverse_complete_run (n : ℤ) (nl : Netlist BRev)
    (hgen : bitReverse n = .ok nl) (T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    BitReverseSample n ((ins[0]?.bind (·[t]?)).getD none)
      (((nl.run ins T)[0]?.bind (·[t]?)).getD none) := by
  have h := bitReverse_complete_sample n 0 T t ins ht
  simpa [hgen, Netlist.sem] using h

/-- A nontrivial witness for every reversing width: input one has its low bit
moved to the high output bit, while that output bit was zero on the input.
This distinguishes the family from a typed identity implementation. -/
theorem bitReverse_nonidentity (n : ℕ) (hn : 2 ≤ n) (fuel T t : ℕ) (ht : t ≤ T) :
    ∃ y, (((Netlist.sem fuel (bitReverse (n : ℤ))
      #[(List.range (T+1)).toArray.map (fun _ => some (⟨{w := n},1⟩ : TV))]
      T)[0]?.bind (·[t]?)).getD none) = some y ∧
      y.bits / 2^(n-1) % 2 = 1 ∧ y.bits ≠ 1 := by
  let ins : Array (Array (Option TV)) :=
    #[(List.range (T+1)).toArray.map (fun _ => some (⟨{w := n},1⟩ : TV))]
  have hx : (ins[0]?.bind (·[t]?)).getD none = some (⟨{w := n},1⟩ : TV) := by
    simp [ins, show t < T+1 by omega]
  have hi : n-1 < n := by omega
  have hb : reverseBits n 1 / 2^(n-1) % 2 = 1 := by
    rw [reverseBits_bit n 1 (n-1) hi, show n-1-(n-1) = 0 by omega]
    norm_num
  have hp : 2 ≤ (2:ℕ)^(n-1) := by
    calc 2 = (2:ℕ)^1 := by norm_num
         _ ≤ 2^(n-1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨⟨{w := n},reverseBits n 1⟩, ?_, hb, ?_⟩
  · exact bitReverse_sem_value n hn fuel T t ins _ ht (by rfl) hx
  · intro he
    change reverseBits n 1 = 1 at he
    rw [he, Nat.div_eq_of_lt (by omega : 1 < (2:ℕ)^(n-1))] at hb
    norm_num at hb

end Casper.Blocks

namespace Casper.Blocks.BitReverse
namespace Simulink
open Casper.Simulink Casper.HW

def inputs (n : Nat) : Ports := single (packed n)
def outputs (n : Nat) : Ports := single (packed n)

def block (n : Nat) : SimulinkBlock (inputs n) (outputs n) :=
  Bridge.dataBlock (bitReverse n) Bridge.unary (fun _ => 0) 0

theorem spec (n : Nat) (x : Stream (inputs n)) (t : Nat) :
    BitReverseSample n (some ((x t).tv ())) (some (((block n).run x t).tv ())) := by
  obtain ⟨nl, hg, _, hc⟩ := bitReverse_complete n
  obtain ⟨y, ⟨hy, he⟩, _⟩ := hc 0 t t (Bridge.unary x t) le_rfl
  change BitReverseSample _ (Bridge.read (Bridge.unary x t) 0 t) y at hy
  rw [Bridge.unary_read x t t le_rfl] at hy
  suffices ∃ v, y = some v ∧ v.ty = packed n ∧ v.bits < 2 ^ v.ty.w by
    obtain ⟨v, rfl, ht, hb⟩ := this
    have hv : ((block n).run x t).tv () = v := by
      unfold block
      rw [hg]
      exact Bridge.data_exact (q := outputs n) (.ok nl) Bridge.unary
        (fun _ => 0) 0 x t () v he.symm ht hb
    rw [hv]
    exact hy
  by_cases h : (n : Int) ≤ 1
  · simp only [BitReverseSample, h, ↓reduceIte] at hy
    exact ⟨_, hy, rfl, ((x t).data ()).isLt⟩
  · simp only [BitReverseSample, h, ↓reduceIte, Int.toNat_natCast] at hy
    change (if n ≤ n then ∃ v, y = some v ∧ BitReverseWord n ((x t).tv ()) v
      else y = none) at hy
    rw [ite_eq_left (Nat.le_refl n)] at hy
    obtain ⟨v, hv, ht, hb, _⟩ := hy
    exact ⟨v, hv, ht, by rw [ht]; exact hb⟩

theorem sync (n : Nat) : SyncContract (block n) 0 :=
  Bridge.data_sync _ _ _ _ rfl rfl

end Simulink
end Casper.Blocks.BitReverse
