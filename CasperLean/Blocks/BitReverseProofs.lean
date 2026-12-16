/- Universal correctness of the generated bit-reversal drawing under `Netlist.eval`.
   The relation to the optimized `Netlist.run` remains unproved. -/
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Blocks.Bus

namespace Casper.Blocks
open Casper.HW

private def bitReverseName : BRev → String
  | .inp => "in" | .out => "out" | .concat => "concat" | .bit i => s!"bit{i}"

/-- The uncleaned drawing for widths at least two. -/
def bitReverseDrawing (n : ℕ) : Netlist BRev where
  blocks := [(.inp, .inport 1), (.out, .outport 1), (.concat, .concat n)] ++
    (List.range n).map (fun i => (.bit i, .sliceL 1 i false))
  wires := (List.range n).flatMap (fun i => [⟨.inp, 1, .bit i, 1⟩, ⟨.bit i, 1, .concat, i+1⟩]) ++
    [⟨.concat, 1, .out, 1⟩]
  name := bitReverseName

private theorem bitReverse_loop (is : List ℕ) (bs : List (BRev × Prim)) (ws : List (Wire BRev)) :
    is.foldl (fun (s : List (BRev × Prim) × List (Wire BRev)) i =>
      (s.1 ++ [(.bit i, .sliceL 1 i false)],
       s.2 ++ [⟨.inp, 1, .bit i, 1⟩, ⟨.bit i, 1, .concat, i+1⟩])) (bs, ws) =
    (bs ++ is.map (fun i => (.bit i, .sliceL 1 i false)),
     ws ++ is.flatMap (fun i => [⟨.inp, 1, .bit i, 1⟩, ⟨.bit i, 1, .concat, i+1⟩])) := by
  induction is generalizing bs ws with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.flatMap_cons,
      List.append_assoc, List.cons_append, List.nil_append]

theorem bitReverse_eq_clean (n : ℕ) (hn : 2 ≤ n) :
    bitReverse (n : ℤ) = .ok (bitReverseDrawing n).clean := by
  have h : ¬ (n : ℤ) ≤ 1 := by omega
  simp [bitReverse, h, bitReverse_loop, bitReverseDrawing]
  rfl

private theorem bitReverse_prim_inp (n : ℕ) :
    (bitReverseDrawing n).prim .inp = some (.inport 1) := by
  apply Netlist.prim_of_unique
  · simp [bitReverseDrawing]
  · intro v hv he
    simp [bitReverseDrawing] at hv
    rcases hv with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> simp_all

private theorem bitReverse_prim_out (n : ℕ) :
    (bitReverseDrawing n).prim .out = some (.outport 1) := by
  apply Netlist.prim_of_unique
  · simp [bitReverseDrawing]
  · intro v hv he
    simp [bitReverseDrawing] at hv
    rcases hv with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> simp_all

private theorem bitReverse_prim_concat (n : ℕ) :
    (bitReverseDrawing n).prim .concat = some (.concat n) := by
  apply Netlist.prim_of_unique
  · simp [bitReverseDrawing]
  · intro v hv he
    simp [bitReverseDrawing] at hv
    rcases hv with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> simp_all

private theorem bitReverse_prim_bit (n i : ℕ) (hi : i < n) :
    (bitReverseDrawing n).prim (.bit i) = some (.sliceL 1 i false) := by
  apply Netlist.prim_of_unique
  · simp [bitReverseDrawing, hi]
  · intro v hv he
    simp [bitReverseDrawing] at hv
    rcases hv with rfl | rfl | rfl | ⟨j, hj, rfl⟩ <;> simp_all

private theorem bitReverse_driver_out (n : ℕ) :
    (bitReverseDrawing n).driver .out 1 = some (.concat, 1) := by
  apply Netlist.driver_of_unique
  · simp [bitReverseDrawing]
  · intro w hw hd hp
    simp [bitReverseDrawing] at hw
    rcases hw with ⟨i, hi, rfl | rfl⟩ | rfl <;> simp_all

private theorem bitReverse_driver_concat (n i : ℕ) (hi : i < n) :
    (bitReverseDrawing n).driver .concat (i+1) = some (.bit i, 1) := by
  apply Netlist.driver_of_unique
  · simp [bitReverseDrawing, hi]
  · intro w hw hd hp
    simp [bitReverseDrawing] at hw
    rcases hw with ⟨j, hj, rfl | rfl⟩ | rfl <;> simp_all

private theorem bitReverse_driver_bit (n i : ℕ) (hi : i < n) :
    (bitReverseDrawing n).driver (.bit i) 1 = some (.inp, 1) := by
  apply Netlist.driver_of_unique
  · simp [bitReverseDrawing, hi]
  · intro w hw hd hp
    simp [bitReverseDrawing] at hw
    rcases hw with ⟨j, hj, rfl | rfl⟩ | rfl <;> simp_all

/-- Cleaning deletes no block: every generated input port is driven and every block connected. -/
theorem bitReverseDrawing_clean (n : ℕ) (hn : 2 ≤ n) :
    (bitReverseDrawing n).clean = bitReverseDrawing n := by
  apply Netlist.clean_eq_self
  · intro b p hp j hj
    simp [bitReverseDrawing] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, he⟩
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      rw [bitReverse_driver_out]; rfl
    · exact by rw [bitReverse_driver_concat n j hj]; rfl
    · rcases he with ⟨rfl, rfl⟩
      have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      rw [bitReverse_driver_bit n i hi]; rfl
  · intro b p hp
    simp [bitReverseDrawing] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, he⟩
    · refine ⟨⟨.inp, 1, .bit 0, 1⟩, ?_, Or.inl rfl⟩
      simp [bitReverseDrawing]; omega
    · exact ⟨⟨.concat, 1, .out, 1⟩, by simp [bitReverseDrawing], Or.inr rfl⟩
    · exact ⟨⟨.concat, 1, .out, 1⟩, by simp [bitReverseDrawing], Or.inl rfl⟩
    · rcases he with ⟨rfl, rfl⟩
      refine ⟨⟨.inp, 1, .bit i, 1⟩, ?_, Or.inr rfl⟩
      simp [bitReverseDrawing, hi]

/-- The actual generator succeeds at every width at least two and has this exact drawing. -/
theorem bitReverse_eq (n : ℕ) (hn : 2 ≤ n) :
    bitReverse (n : ℤ) = .ok (bitReverseDrawing n) := by
  rw [bitReverse_eq_clean n hn, bitReverseDrawing_clean n hn]

/-- Numeric specification: read input bits from least to most significant and append
    them at the right of the accumulating output word. -/
def reverseBits (n x : ℕ) : ℕ :=
  (List.range n).foldl (fun acc i => 2 * acc + x / 2^i % 2) 0

private theorem bitReverse_eval_bit (n i : ℕ) (hi : i < n)
    (inp : ℕ → ℕ → Option TV) (v : TV) (hv : n ≤ v.ty.w)
    (g t : ℕ) (hx : inp 1 t = some v) :
    (bitReverseDrawing n).eval inp (g+2) t (.bit i) 1 =
      some ⟨{ w := 1 }, v.bits / 2^i % 2⟩ := by
  rw [Netlist.eval_unary0 _ inp (bitReverse_prim_bit n i hi)
    (bitReverse_driver_bit n i hi) rfl rfl rfl rfl (by intro k; simp)]
  rw [Netlist.eval_inport _ inp (bitReverse_prim_inp n), hx]
  have hw : (i : ℤ) + 1 ≤ v.ty.w := by omega
  simp [Prim.evalComb, Prim.sliceTy, show i < v.ty.w by omega]

private theorem option_mapM_eq_some {α β : Type} (l : List α) (f : α → Option β)
    (g : α → β) (h : ∀ i ∈ l, f i = some (g i)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, List.map_cons, h a (by simp)]
    rw [ih (fun i hi => h i (by simp [hi]))]
    rfl

/-- All widths at least two reverse their low `n` input bits, at every cycle and
    with any fuel at least four. Input signedness and binary point do not matter. -/
theorem bitReverseDrawing_eval (n : ℕ) (hn : 2 ≤ n)
    (inp : ℕ → ℕ → Option TV) (v : TV) (hv : n ≤ v.ty.w)
    (t f : ℕ) (hx : inp 1 t = some v) (hf : 4 ≤ f) :
    (bitReverseDrawing n).eval inp f t .out 1 =
      some ⟨{ w := n }, reverseBits n v.bits⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g+4 := ⟨f-4, by omega⟩
  rw [Netlist.eval_outport _ inp (bitReverse_prim_out n) (bitReverse_driver_out n)]
  rw [Netlist.eval_comb0 _ inp (bitReverse_prim_concat n) rfl rfl rfl (by intro k; simp)]
  have ha : (bitReverseDrawing n).inputsAll inp (g+2) .concat n t =
      some ((List.range n).map (fun i => (⟨{ w := 1 }, v.bits / 2^i % 2⟩ : TV))) := by
    unfold Netlist.inputsAll
    have he : ∀ i ∈ List.range n,
        (do let (s,q) ← (bitReverseDrawing n).driver .concat (i+1)
            (bitReverseDrawing n).eval inp (g+2) t s q) =
          some (⟨{w := 1}, v.bits / 2^i % 2⟩ : TV) := by
      intro i hi
      rw [bitReverse_driver_concat n i (List.mem_range.mp hi)]
      exact bitReverse_eval_bit n i (List.mem_range.mp hi) inp v hv g t hx
    exact option_mapM_eq_some _ _ _ he
  change ((bitReverseDrawing n).inputsAll inp (g+2) .concat n t).bind _ = _
  rw [ha]
  simp [Prim.evalComb, Prim.concatOk, hn, List.map_map, reverseBits, List.foldl_map,
    Nat.mul_comm, Function.comp_def]

/-- Correctness of the actual generator, including success and evaluation; no
    hypothesis about its generated structure or behavior is assumed. -/
theorem bitReverse_correct (n : ℕ) (hn : 2 ≤ n)
    (inp : ℕ → ℕ → Option TV) (v : TV) (hv : n ≤ v.ty.w)
    (t f : ℕ) (hx : inp 1 t = some v) (hf : 4 ≤ f) :
    ∃ nl, bitReverse (n : ℤ) = .ok nl ∧
      nl.eval inp f t .out 1 = some ⟨{ w := n }, reverseBits n v.bits⟩ :=
  ⟨bitReverseDrawing n, bitReverse_eq n hn,
    bitReverseDrawing_eval n hn inp v hv t f hx hf⟩

/-- The source generator deliberately passes through the entire typed input when
    `n ≤ 1`, including zero and negative integer parameters. -/
theorem bitReverse_passthrough (n : ℤ) (hn : n ≤ 1)
    (inp : ℕ → ℕ → Option TV) (t f : ℕ) (hf : 2 ≤ f) :
    ∃ nl, bitReverse n = .ok nl ∧ nl.eval inp f t .out 1 = inp 1 t := by
  let nl : Netlist BRev := ⟨[(.inp, .inport 1), (.out, .outport 1)],
    [⟨.inp, 1, .out, 1⟩], bitReverseName⟩
  have hc : nl.clean = nl := by
    apply Netlist.clean_eq_self
    · intro b p hp j hj
      simp [nl] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Prim.arity] at hj
      · have : j = 0 := by simpa [Prim.arity] using hj
        subst j; simp [nl, Netlist.driver]
    · intro b p hp
      simp [nl] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [nl]
  refine ⟨nl, ?_, ?_⟩
  · have he : bitReverse n = .ok nl.clean := by simp [bitReverse, hn, nl]; rfl
    rw [he, hc]
  · obtain ⟨g, rfl⟩ : ∃ g, f = g+2 := ⟨f-2, by omega⟩
    rw [Netlist.eval_outport _ inp (s := .inp) (n := 1) (q := 1) (by simp [nl, Netlist.prim])
      (by simp [nl, Netlist.driver])]
    exact Netlist.eval_inport nl inp (b := BRev.inp) (n := 1) (by simp [nl, Netlist.prim]) g t 1

private theorem reverseBits_succ (n x : ℕ) :
    reverseBits (n+1) x = 2 * reverseBits n x + x / 2^n % 2 := by
  simp [reverseBits, List.range_succ, List.foldl_append]

/-- The reversal always fits its declared output width. -/
theorem reverseBits_lt (n x : ℕ) : reverseBits n x < 2^n := by
  induction n with
  | zero => simp [reverseBits]
  | succ n ih =>
    rw [reverseBits_succ, pow_succ]
    have := Nat.mod_lt (x / 2^n) (by omega : 0 < 2)
    omega

/-- Output bit `i` is input bit `n - 1 - i`, for every bit in the word. -/
theorem reverseBits_bit (n x i : ℕ) (hi : i < n) :
    reverseBits n x / 2^i % 2 = x / 2^(n-1-i) % 2 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [reverseBits_succ]
    cases i with
    | zero => simp [Nat.add_mod]
    | succ i =>
      have he : n + 1 - 1 - (i+1) = n-1-i := by omega
      rw [he, pow_succ', ← Nat.div_div_eq_div_mul]
      have hd : (2 * reverseBits n x + x / 2^n % 2) / 2 = reverseBits n x := by
        omega
      rw [hd]
      exact ih i (by omega)

/-- Reversing twice recovers the word when the input fits the requested width. -/
theorem reverseBits_involutive (n x : ℕ) (hx : x < 2^n) :
    reverseBits n (reverseBits n x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · simp only [Nat.testBit_eq_decide_div_mod_eq]
    rw [reverseBits_bit n (reverseBits n x) i hi,
      reverseBits_bit n x (n-1-i) (by omega)]
    rw [show n-1-(n-1-i) = i by omega]
  · have hp : 2^n ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (reverseBits_lt n _) hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hp)]

/-- Two generated reversals recover a canonical unsigned `n`-bit input, under
    the explicit input-fit condition. The second drawing receives the first
    drawing's output at the same cycle; both use the recursive evaluator. -/
theorem bitReverse_roundtrip (n : ℕ) (hn : 2 ≤ n)
    (inp : ℕ → ℕ → Option TV) (x : ℕ) (hfit : x < 2^n)
    (t f : ℕ) (hx : inp 1 t = some ⟨{ w := n }, x⟩) (hf : 4 ≤ f) :
    ∃ nl, bitReverse (n : ℤ) = .ok nl ∧
      nl.eval (fun _ τ => nl.eval inp f τ .out 1) f t .out 1 =
        some ⟨{ w := n }, x⟩ := by
  refine ⟨bitReverseDrawing n, bitReverse_eq n hn, ?_⟩
  have hfirst := bitReverseDrawing_eval n hn inp ⟨{ w := n }, x⟩
    (by rfl) t f hx hf
  have hsecond := bitReverseDrawing_eval n hn
    (fun _ τ => (bitReverseDrawing n).eval inp f τ .out 1)
    ⟨{ w := n }, reverseBits n x⟩ (by rfl) t f hfirst hf
  simpa only [reverseBits_involutive n x hfit] using hsecond

end Casper.Blocks
