/- Correctness of equal-width bus_expand drawings under Netlist.eval. -/
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Blocks.Bus

namespace Casper.Blocks
open Casper.HW

private def beName (N : ℕ) : BE → String
  | .busIn => "bus_in"
  | .slice k => s!"slice{k}"
  | .reint k => s!"reinterpret{k}"
  | .out k =>
    let s := s!"out{k}"
    let s := if k = 1 then "lsb_" ++ s else s
    if k = N then "msb_" ++ s else s

/-- The equal-width drawing before `clean_blocks`. Output position `q` is port `q+1`
and is named `.out (N-q)`. -/
def busExpandEqualDrawing (N w : ℕ) (bp tyCode : ℤ) : Netlist BE where
  blocks := [(.busIn, .inport 1)] ++ (List.range N).flatMap (fun q =>
    [(.slice (N-q), .sliceU w (-(q*w : ℤ)) (tyCode = 2)),
     (.reint (N-q), .reinterpret (if tyCode = 1 then .signed else .unsigned) bp),
     (.out (N-q), .outport (q+1))])
  wires := (List.range N).flatMap (fun q =>
    [⟨.busIn, 1, .slice (N-q), 1⟩,
     ⟨.slice (N-q), 1, .reint (N-q), 1⟩,
     ⟨.reint (N-q), 1, .out (N-q), 1⟩])
  name := beName N

private def beB (N w : ℕ) (bp tyCode : ℤ) (q : ℕ) : List (BE × Prim) :=
  [(.slice (N-q), .sliceU w (-(q*w : ℤ)) false),
   (.reint (N-q), .reinterpret (if tyCode = 1 then .signed else .unsigned) bp),
   (.out (N-q), .outport (q+1))]

private def beW (N : ℕ) (q : ℕ) : List (Wire BE) :=
  [⟨.busIn, 1, .slice (N-q), 1⟩,
   ⟨.slice (N-q), 1, .reint (N-q), 1⟩,
   ⟨.reint (N-q), 1, .out (N-q), 1⟩]

private def beStep (N w : ℕ) (bp tyCode : ℤ)
    (s : List (BE × Prim) × List (Wire BE) × ℤ × ℕ) (q : ℕ) :=
  (s.1 ++ [(.slice (N-q), .sliceU w (-s.2.2.1) false),
             (.reint (N-q), .reinterpret (if tyCode = 1 then .signed else .unsigned) bp),
             (.out (N-q), .outport s.2.2.2)],
   s.2.1 ++ beW N q, s.2.2.1 + w, s.2.2.2 + 1)

private def beFoldDrawing (N w : ℕ) (bp tyCode : ℤ) : Netlist BE where
  blocks := ((List.range N).foldl (beStep N w bp tyCode)
    ([(.busIn, .inport 1)], [], 0, 1)).1
  wires := ((List.range N).foldl (beStep N w bp tyCode)
    ([(.busIn, .inport 1)], [], 0, 1)).2.1
  name := beName N

private theorem beFold (N w : ℕ) (bp tyCode : ℤ) (a n : ℕ)
    (bs : List (BE × Prim)) (ws : List (Wire BE)) :
    (List.range' a n).foldl (beStep N w bp tyCode) (bs, ws, (a*w : ℤ), a+1) =
      (bs ++ (List.range' a n).flatMap (beB N w bp tyCode),
       ws ++ (List.range' a n).flatMap (beW N),
       ((a+n)*w : ℤ), a+n+1) := by
  induction n generalizing a bs ws with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_succ, List.foldl_cons]
    have hs : beStep N w bp tyCode (bs, ws, (a*w : ℤ), a+1) a =
        (bs ++ beB N w bp tyCode a, ws ++ beW N a,
         ((a+1)*w : ℤ), (a+1)+1) := by
      simp [beStep, beB, beW]
      ring
    rw [hs]
    have hi := ih (a+1) (bs ++ beB N w bp tyCode a) (ws ++ beW N a)
    simp only [Nat.cast_add, Nat.cast_one] at hi
    rw [hi]
    simp only [List.flatMap_cons, List.append_assoc]
    simp [Nat.cast_add, add_comm, add_left_comm]

private theorem busExpandEqual_eq_clean (N w : ℕ) (bp tyCode : ℤ)
    (hN : 1 ≤ N) (hw : 0 < w) (hbp : bp ≤ w) (hty : tyCode = 0 ∨ tyCode = 1) :
    busExpand ⟨true, N, [w], [bp], [tyCode]⟩ =
      .ok (busExpandEqualDrawing N w bp tyCode).clean := by
  have hbpn : ¬ bp > w := by omega
  have hN0 : N ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  have hfold (code : ℤ) :
      (List.range N).foldl (beStep N w bp code) ([(.busIn, .inport 1)], [], 0, 1) =
        ([(.busIn, .inport 1)] ++ (List.range N).flatMap (beB N w bp code),
         [] ++ (List.range N).flatMap (beW N), (N*w : ℤ), N+1) := by
    simpa only [List.range_eq_range', zero_add, zero_mul, Nat.cast_zero] using
      beFold N w bp code 0 N [(.busIn, .inport 1)] []
  rcases hty with rfl | rfl
  · simp [busExpand, hbpn, hN0, hw0]
    change Except.ok (beFoldDrawing N w bp 0).clean = Except.ok (busExpandEqualDrawing N w bp 0).clean
    have he : beFoldDrawing N w bp 0 = busExpandEqualDrawing N w bp 0 := by
      simp [beFoldDrawing, hfold, busExpandEqualDrawing]
      constructor <;> rfl
    rw [he]
  · simp [busExpand, hbpn, hN0, hw0]
    change Except.ok (beFoldDrawing N w bp 1).clean = Except.ok (busExpandEqualDrawing N w bp 1).clean
    have he : beFoldDrawing N w bp 1 = busExpandEqualDrawing N w bp 1 := by
      simp [beFoldDrawing, hfold, busExpandEqualDrawing]
      constructor <;> rfl
    rw [he]

private theorem be_mem_blocks (N w : ℕ) (bp code : ℤ) (v : BE × Prim) :
    v ∈ (busExpandEqualDrawing N w bp code).blocks ↔
      v = (.busIn, .inport 1) ∨
      ∃ q < N, v = (.slice (N-q), .sliceU w (-(q*w : ℤ)) (code = 2)) ∨
        v = (.reint (N-q), .reinterpret (if code = 1 then .signed else .unsigned) bp) ∨
        v = (.out (N-q), .outport (q+1)) := by
  simp [busExpandEqualDrawing, List.mem_flatMap, List.mem_range]

private theorem be_mem_wires (N w : ℕ) (bp code : ℤ) (v : Wire BE) :
    v ∈ (busExpandEqualDrawing N w bp code).wires ↔
      ∃ q < N, v = ⟨.busIn, 1, .slice (N-q), 1⟩ ∨
        v = ⟨.slice (N-q), 1, .reint (N-q), 1⟩ ∨
        v = ⟨.reint (N-q), 1, .out (N-q), 1⟩ := by
  simp [busExpandEqualDrawing, List.mem_flatMap, List.mem_range]

private theorem be_prim_in (N w : ℕ) (bp code : ℤ) :
    (busExpandEqualDrawing N w bp code).prim .busIn = some (.inport 1) := by
  apply Netlist.prim_of_unique
  · exact (be_mem_blocks N w bp code _).mpr (Or.inl rfl)
  · intro v hv he
    rcases (be_mem_blocks N w bp code v).mp hv with h | ⟨q, hq, h | h | h⟩
    · cases h; rfl
    all_goals cases h; cases he

private theorem be_prim_slice (N w : ℕ) (bp code : ℤ) (q : ℕ) (hq : q < N) :
    (busExpandEqualDrawing N w bp code).prim (.slice (N-q)) =
      some (.sliceU w (-(q*w : ℤ)) (code = 2)) := by
  apply Netlist.prim_of_unique
  · exact (be_mem_blocks N w bp code _).mpr (Or.inr ⟨q, hq, Or.inl rfl⟩)
  · intro v hv he
    rcases (be_mem_blocks N w bp code v).mp hv with h | ⟨i, hi, h | h | h⟩
    · cases h; cases he
    · cases h
      simp at he
      have : i = q := by omega
      subst i
      rfl
    all_goals cases h; cases he

private theorem be_prim_reint (N w : ℕ) (bp code : ℤ) (q : ℕ) (hq : q < N) :
    (busExpandEqualDrawing N w bp code).prim (.reint (N-q)) =
      some (.reinterpret (if code = 1 then .signed else .unsigned) bp) := by
  apply Netlist.prim_of_unique
  · exact (be_mem_blocks N w bp code _).mpr (Or.inr ⟨q, hq, Or.inr (Or.inl rfl)⟩)
  · intro v hv he
    rcases (be_mem_blocks N w bp code v).mp hv with h | ⟨i, hi, h | h | h⟩
    · cases h; cases he
    · cases h; cases he
    · cases h; rfl
    · cases h; cases he

private theorem be_prim_out (N w : ℕ) (bp code : ℤ) (q : ℕ) (hq : q < N) :
    (busExpandEqualDrawing N w bp code).prim (.out (N-q)) = some (.outport (q+1)) := by
  apply Netlist.prim_of_unique
  · exact (be_mem_blocks N w bp code _).mpr (Or.inr ⟨q, hq, Or.inr (Or.inr rfl)⟩)
  · intro v hv he
    rcases (be_mem_blocks N w bp code v).mp hv with h | ⟨i, hi, h | h | h⟩
    · cases h; cases he
    · cases h; cases he
    · cases h; cases he
    · cases h
      simp at he
      have : i = q := by omega
      subst i
      rfl

private theorem be_driver_slice (N w : ℕ) (bp code : ℤ) (q : ℕ) (hq : q < N) :
    (busExpandEqualDrawing N w bp code).driver (.slice (N-q)) 1 = some (.busIn, 1) := by
  apply Netlist.driver_of_unique
  · exact (be_mem_wires N w bp code _).mpr ⟨q, hq, Or.inl rfl⟩
  · intro v hv hd hp
    rcases (be_mem_wires N w bp code v).mp hv with ⟨i, hi, h | h | h⟩
    · cases h; rfl
    all_goals cases h; cases hd

private theorem be_driver_reint (N w : ℕ) (bp code : ℤ) (q : ℕ) (hq : q < N) :
    (busExpandEqualDrawing N w bp code).driver (.reint (N-q)) 1 =
      some (.slice (N-q), 1) := by
  apply Netlist.driver_of_unique
  · exact (be_mem_wires N w bp code _).mpr ⟨q, hq, Or.inr (Or.inl rfl)⟩
  · intro v hv hd hp
    rcases (be_mem_wires N w bp code v).mp hv with ⟨i, hi, h | h | h⟩
    · cases h; cases hd
    · cases h
      simp at hd
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases hd

private theorem be_driver_out (N w : ℕ) (bp code : ℤ) (q : ℕ) (hq : q < N) :
    (busExpandEqualDrawing N w bp code).driver (.out (N-q)) 1 =
      some (.reint (N-q), 1) := by
  apply Netlist.driver_of_unique
  · exact (be_mem_wires N w bp code _).mpr ⟨q, hq, Or.inr (Or.inr rfl)⟩
  · intro v hv hd hp
    rcases (be_mem_wires N w bp code v).mp hv with ⟨i, hi, h | h | h⟩
    · cases h; cases hd
    · cases h; cases hd
    · cases h
      simp at hd
      have : i = q := by omega
      subst i
      rfl

/-- Cleanup preserves the equal-width typed drawing. -/
theorem busExpandEqualDrawing_clean (N w : ℕ) (bp code : ℤ) (hN : 1 ≤ N) :
    (busExpandEqualDrawing N w bp code).clean = busExpandEqualDrawing N w bp code := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    rcases (be_mem_blocks N w bp code (b,p)).mp hb with h | ⟨q, hq, h | h | h⟩
    · cases h
      simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [be_driver_slice N w bp code q hq]
    · cases h
      have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [be_driver_reint N w bp code q hq]
    · cases h
      have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [be_driver_out N w bp code q hq]
  · intro b p hb
    rcases (be_mem_blocks N w bp code (b,p)).mp hb with h | ⟨q, hq, h | h | h⟩
    · cases h
      refine ⟨⟨.busIn, 1, .slice N, 1⟩, ?_, Or.inl rfl⟩
      exact (be_mem_wires N w bp code _).mpr ⟨0, by omega, Or.inl (by simp)⟩
    · cases h
      refine ⟨⟨.busIn, 1, .slice (N-q), 1⟩, ?_, Or.inr rfl⟩
      exact (be_mem_wires N w bp code _).mpr ⟨q, hq, Or.inl rfl⟩
    · cases h
      refine ⟨⟨.slice (N-q), 1, .reint (N-q), 1⟩, ?_, Or.inr rfl⟩
      exact (be_mem_wires N w bp code _).mpr ⟨q, hq, Or.inr (Or.inl rfl)⟩
    · cases h
      refine ⟨⟨.reint (N-q), 1, .out (N-q), 1⟩, ?_, Or.inr rfl⟩
      exact (be_mem_wires N w bp code _).mpr ⟨q, hq, Or.inr (Or.inr rfl)⟩

/-- The generator succeeds, and cleanup leaves the normalized typed drawing intact. -/
theorem busExpandEqual_eq (N w : ℕ) (bp code : ℤ)
    (hN : 1 ≤ N) (hw : 0 < w) (hbp : bp ≤ w) (hty : code = 0 ∨ code = 1) :
    busExpand ⟨true, N, [w], [bp], [code]⟩ =
      .ok (busExpandEqualDrawing N w bp code) := by
  rw [busExpandEqual_eq_clean N w bp code hN hw hbp hty,
    busExpandEqualDrawing_clean N w bp code hN]

private theorem be_eval_slice (N w : ℕ) (bp code : ℤ) (q : ℕ) (hq : q < N)
    (hty : code = 0 ∨ code = 1) (inp : ℕ → ℕ → Option TV) (v : TV)
    (hv : v.ty.w = N*w) (t g : ℕ) (hx : inp 1 t = some v) :
    (busExpandEqualDrawing N w bp code).eval inp (g+2) t (.slice (N-q)) 1 =
      some ⟨{ w := w }, v.bits / 2^((N-1-q)*w) % 2^w⟩ := by
  have hbo : (code = 2) = false := by rcases hty with rfl | rfl <;> decide
  have hNq : N = (N-1-q)+q+1 := by omega
  have hmul : N*w = (N-1-q)*w + q*w + w := by
    calc
      N*w = ((N-1-q)+q+1)*w := congrArg (fun n : ℕ => n*w) hNq
      _ = (N-1-q)*w + q*w + w := by ring
  have hlo : ((v.ty.w : ℤ) + -(q*w : ℤ) - w) = (((N-1-q)*w : ℕ) : ℤ) := by
    have hh : ((N*w : ℕ) : ℤ) = (((N-1-q)*w : ℕ) : ℤ) + ((q*w : ℕ) : ℤ) + w := by
      exact_mod_cast hmul
    rw [hv]
    omega
  rw [(busExpandEqualDrawing N w bp code).eval_unary0 inp
    (be_prim_slice N w bp code q hq) (be_driver_slice N w bp code q hq)
    rfl rfl rfl rfl (by intro n h; cases h)]
  rw [(busExpandEqualDrawing N w bp code).eval_inport inp (be_prim_in N w bp code), hx]
  simp [Prim.evalComb, Prim.sliceTy, hbo]
  constructor
  · constructor <;> omega
  · have hnat : ((v.ty.w : ℤ) + -(q*w : ℤ)).toNat - w = (N-1-q)*w := by omega
    rw [hnat]

private theorem be_eval_reint (N w : ℕ) (bp code : ℤ) (q : ℕ) (hq : q < N)
    (hty : code = 0 ∨ code = 1) (inp : ℕ → ℕ → Option TV) (v : TV)
    (hv : v.ty.w = N*w) (t g : ℕ) (hx : inp 1 t = some v) :
    (busExpandEqualDrawing N w bp code).eval inp (g+3) t (.reint (N-q)) 1 =
      some ⟨{ w := w, arith := if code = 1 then .signed else .unsigned, bp := bp },
        v.bits / 2^((N-1-q)*w) % 2^w⟩ := by
  rw [(busExpandEqualDrawing N w bp code).eval_unary0 inp
    (be_prim_reint N w bp code q hq) (be_driver_reint N w bp code q hq)
    rfl rfl rfl rfl (by intro n h; cases h)]
  rw [be_eval_slice N w bp code q hq hty inp v hv t g hx]
  rfl

/-- Every equal-width output port selects its field from the current input word. -/
theorem busExpandEqualDrawing_eval (N w : ℕ) (bp code : ℤ) (q : ℕ)
    (hq : q < N) (hty : code = 0 ∨ code = 1)
    (inp : ℕ → ℕ → Option TV) (v : TV) (hv : v.ty.w = N*w)
    (t f : ℕ) (hx : inp 1 t = some v) (hf : 4 ≤ f) :
    (busExpandEqualDrawing N w bp code).eval inp f t (.out (N-q)) 1 =
      some ⟨{ w := w, arith := if code = 1 then .signed else .unsigned, bp := bp },
        v.bits / 2^((N-1-q)*w) % 2^w⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g+4 := ⟨f-4, by omega⟩
  rw [(busExpandEqualDrawing N w bp code).eval_outport inp
    (be_prim_out N w bp code q hq) (be_driver_out N w bp code q hq)]
  exact be_eval_reint N w bp code q hq hty inp v hv t g hx

/-- Correctness of the actual equal-width generator for signed and unsigned outputs. -/
theorem busExpandEqual_correct (N w : ℕ) (bp code : ℤ)
    (hN : 1 ≤ N) (hw : 0 < w) (hbp : bp ≤ w) (hty : code = 0 ∨ code = 1)
    (q : ℕ) (hq : q < N) (inp : ℕ → ℕ → Option TV) (v : TV)
    (hv : v.ty.w = N*w) (t f : ℕ) (hx : inp 1 t = some v) (hf : 4 ≤ f) :
    ∃ nl, busExpand ⟨true, N, [w], [bp], [code]⟩ = .ok nl ∧
      nl.eval inp f t (.out (N-q)) 1 =
        some ⟨{ w := w, arith := if code = 1 then .signed else .unsigned, bp := bp },
          v.bits / 2^((N-1-q)*w) % 2^w⟩ := by
  exact ⟨busExpandEqualDrawing N w bp code,
    busExpandEqual_eq N w bp code hN hw hbp hty,
    busExpandEqualDrawing_eval N w bp code q hq hty inp v hv t f hx hf⟩

/-! ### Boolean equal-width expansion -/

/-- Boolean output mode has a direct Slice-to-Outport wire and no Reinterpret. -/
def busExpandEqualBoolDrawing (N : ℕ) : Netlist BE where
  blocks := [(.busIn, .inport 1)] ++ (List.range N).flatMap (fun q =>
    [(.slice (N-q), .sliceU 1 (-(q:ℤ)) true), (.out (N-q), .outport (q+1))])
  wires := (List.range N).flatMap (fun q =>
    [⟨.busIn, 1, .slice (N-q), 1⟩, ⟨.slice (N-q), 1, .out (N-q), 1⟩])
  name := beName N

private def boolB (N q : ℕ) : List (BE × Prim) :=
  [(.slice (N-q), .sliceU 1 (-(q:ℤ)) true), (.out (N-q), .outport (q+1))]

private def boolW (N q : ℕ) : List (Wire BE) :=
  [⟨.busIn, 1, .slice (N-q), 1⟩, ⟨.slice (N-q), 1, .out (N-q), 1⟩]

private def boolStep (N : ℕ)
    (s : List (BE × Prim) × List (Wire BE) × ℤ × ℕ) (q : ℕ) :=
  (s.1 ++ [(.slice (N-q), .sliceU 1 (-s.2.2.1) true),
            (.out (N-q), .outport s.2.2.2)],
   s.2.1 ++ boolW N q, s.2.2.1 + 1, s.2.2.2 + 1)

private def boolFoldDrawing (N : ℕ) : Netlist BE where
  blocks := ((List.range N).foldl (boolStep N) ([(.busIn, .inport 1)], [], 0, 1)).1
  wires := ((List.range N).foldl (boolStep N) ([(.busIn, .inport 1)], [], 0, 1)).2.1
  name := beName N

private theorem boolFold (N a n : ℕ) (bs : List (BE × Prim)) (ws : List (Wire BE)) :
    (List.range' a n).foldl (boolStep N) (bs, ws, (a:ℤ), a+1) =
      (bs ++ (List.range' a n).flatMap (boolB N),
       ws ++ (List.range' a n).flatMap (boolW N), ((a+n:ℕ):ℤ), a+n+1) := by
  induction n generalizing a bs ws with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_succ, List.foldl_cons]
    have hs : boolStep N (bs, ws, (a:ℤ), a+1) a =
        (bs ++ boolB N a, ws ++ boolW N a, ((a+1:ℕ):ℤ), (a+1)+1) := by
      simp [boolStep, boolB, boolW]
    rw [hs]
    have hi := ih (a+1) (bs ++ boolB N a) (ws ++ boolW N a)
    rw [hi]
    simp [List.flatMap_cons, List.append_assoc, add_comm]
    constructor <;> omega

private theorem busExpandEqualBool_eq_clean (N : ℕ) (hN : 1 ≤ N) :
    busExpand ⟨true, N, [1], [0], [2]⟩ =
      .ok (busExpandEqualBoolDrawing N).clean := by
  have hN0 : N ≠ 0 := by omega
  have hfold : (List.range N).foldl (boolStep N) ([(.busIn, .inport 1)], [], 0, 1) =
      ([(.busIn, .inport 1)] ++ (List.range N).flatMap (boolB N),
       [] ++ (List.range N).flatMap (boolW N), (N:ℤ), N+1) := by
    simpa only [List.range_eq_range', zero_add, Nat.cast_zero] using
      boolFold N 0 N [(.busIn, .inport 1)] []
  simp [busExpand, hN0]
  change Except.ok (boolFoldDrawing N).clean = Except.ok (busExpandEqualBoolDrawing N).clean
  have he : boolFoldDrawing N = busExpandEqualBoolDrawing N := by
    simp [boolFoldDrawing, hfold, busExpandEqualBoolDrawing]
    constructor <;> rfl
  rw [he]

private theorem bool_mem_blocks (N : ℕ) (v : BE × Prim) :
    v ∈ (busExpandEqualBoolDrawing N).blocks ↔
      v = (.busIn, .inport 1) ∨
      ∃ q < N, v = (.slice (N-q), .sliceU 1 (-(q:ℤ)) true) ∨
        v = (.out (N-q), .outport (q+1)) := by
  simp [busExpandEqualBoolDrawing, List.mem_flatMap, List.mem_range]

private theorem bool_mem_wires (N : ℕ) (v : Wire BE) :
    v ∈ (busExpandEqualBoolDrawing N).wires ↔
      ∃ q < N, v = ⟨.busIn, 1, .slice (N-q), 1⟩ ∨
        v = ⟨.slice (N-q), 1, .out (N-q), 1⟩ := by
  simp [busExpandEqualBoolDrawing, List.mem_flatMap, List.mem_range]

private theorem bool_prim_in (N : ℕ) :
    (busExpandEqualBoolDrawing N).prim .busIn = some (.inport 1) := by
  apply Netlist.prim_of_unique
  · exact (bool_mem_blocks N _).mpr (Or.inl rfl)
  · intro v hv he
    rcases (bool_mem_blocks N v).mp hv with h | ⟨q, hq, h | h⟩
    · cases h; rfl
    all_goals cases h; cases he

private theorem bool_prim_slice (N q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).prim (.slice (N-q)) = some (.sliceU 1 (-(q:ℤ)) true) := by
  apply Netlist.prim_of_unique
  · exact (bool_mem_blocks N _).mpr (Or.inr ⟨q, hq, Or.inl rfl⟩)
  · intro v hv he
    rcases (bool_mem_blocks N v).mp hv with h | ⟨i, hi, h | h⟩
    · cases h; cases he
    · cases h
      simp at he
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases he

private theorem bool_prim_out (N q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).prim (.out (N-q)) = some (.outport (q+1)) := by
  apply Netlist.prim_of_unique
  · exact (bool_mem_blocks N _).mpr (Or.inr ⟨q, hq, Or.inr rfl⟩)
  · intro v hv he
    rcases (bool_mem_blocks N v).mp hv with h | ⟨i, hi, h | h⟩
    · cases h; cases he
    · cases h; cases he
    · cases h
      simp at he
      have : i = q := by omega
      subst i
      rfl

private theorem bool_driver_slice (N q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).driver (.slice (N-q)) 1 = some (.busIn, 1) := by
  apply Netlist.driver_of_unique
  · exact (bool_mem_wires N _).mpr ⟨q, hq, Or.inl rfl⟩
  · intro v hv hd hp
    rcases (bool_mem_wires N v).mp hv with ⟨i, hi, h | h⟩
    · cases h; rfl
    · cases h; cases hd

private theorem bool_driver_out (N q : ℕ) (hq : q < N) :
    (busExpandEqualBoolDrawing N).driver (.out (N-q)) 1 = some (.slice (N-q), 1) := by
  apply Netlist.driver_of_unique
  · exact (bool_mem_wires N _).mpr ⟨q, hq, Or.inr rfl⟩
  · intro v hv hd hp
    rcases (bool_mem_wires N v).mp hv with ⟨i, hi, h | h⟩
    · cases h; cases hd
    · cases h
      simp at hd
      have : i = q := by omega
      subst i
      rfl

theorem busExpandEqualBoolDrawing_clean (N : ℕ) (hN : 1 ≤ N) :
    (busExpandEqualBoolDrawing N).clean = busExpandEqualBoolDrawing N := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    rcases (bool_mem_blocks N (b,p)).mp hb with h | ⟨q, hq, h | h⟩
    · cases h; simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [bool_driver_slice N q hq]
    · cases h
      have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [bool_driver_out N q hq]
  · intro b p hb
    rcases (bool_mem_blocks N (b,p)).mp hb with h | ⟨q, hq, h | h⟩
    · cases h
      refine ⟨⟨.busIn, 1, .slice N, 1⟩, ?_, Or.inl rfl⟩
      exact (bool_mem_wires N _).mpr ⟨0, by omega, Or.inl (by simp)⟩
    · cases h
      refine ⟨⟨.busIn, 1, .slice (N-q), 1⟩, ?_, Or.inr rfl⟩
      exact (bool_mem_wires N _).mpr ⟨q, hq, Or.inl rfl⟩
    · cases h
      refine ⟨⟨.slice (N-q), 1, .out (N-q), 1⟩, ?_, Or.inr rfl⟩
      exact (bool_mem_wires N _).mpr ⟨q, hq, Or.inr rfl⟩

/-- Boolean generator success and exact normalized drawing. -/
theorem busExpandEqualBool_eq (N : ℕ) (hN : 1 ≤ N) :
    busExpand ⟨true, N, [1], [0], [2]⟩ = .ok (busExpandEqualBoolDrawing N) := by
  rw [busExpandEqualBool_eq_clean N hN, busExpandEqualBoolDrawing_clean N hN]

private theorem bool_eval_slice (N q : ℕ) (hq : q < N)
    (inp : ℕ → ℕ → Option TV) (v : TV) (hv : v.ty.w = N)
    (t g : ℕ) (hx : inp 1 t = some v) :
    (busExpandEqualBoolDrawing N).eval inp (g+2) t (.slice (N-q)) 1 =
      some ⟨{ w := 1, bool := true }, v.bits / 2^(N-1-q) % 2⟩ := by
  have hlo : ((v.ty.w : ℤ) + -(q:ℤ) - 1) = ((N-1-q:ℕ):ℤ) := by
    rw [hv]
    omega
  rw [(busExpandEqualBoolDrawing N).eval_unary0 inp
    (bool_prim_slice N q hq) (bool_driver_slice N q hq)
    rfl rfl rfl rfl (by intro n h; cases h)]
  rw [(busExpandEqualBoolDrawing N).eval_inport inp (bool_prim_in N), hx]
  simp [Prim.evalComb, Prim.sliceTy]
  constructor
  · omega
  · have hnat : ((v.ty.w : ℤ) + -(q:ℤ)).toNat - 1 = N-1-q := by omega
    rw [hnat]

/-- Boolean equal-width output at port `q+1` in the same cycle. -/
theorem busExpandEqualBoolDrawing_eval (N q : ℕ) (hq : q < N)
    (inp : ℕ → ℕ → Option TV) (v : TV) (hv : v.ty.w = N)
    (t f : ℕ) (hx : inp 1 t = some v) (hf : 3 ≤ f) :
    (busExpandEqualBoolDrawing N).eval inp f t (.out (N-q)) 1 =
      some ⟨{ w := 1, bool := true }, v.bits / 2^(N-1-q) % 2⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g+3 := ⟨f-3, by omega⟩
  rw [(busExpandEqualBoolDrawing N).eval_outport inp
    (bool_prim_out N q hq) (bool_driver_out N q hq)]
  exact bool_eval_slice N q hq inp v hv t g hx

/-- Correctness of the actual Boolean equal-width generator. -/
theorem busExpandEqualBool_correct (N : ℕ) (hN : 1 ≤ N) (q : ℕ) (hq : q < N)
    (inp : ℕ → ℕ → Option TV) (v : TV) (hv : v.ty.w = N)
    (t f : ℕ) (hx : inp 1 t = some v) (hf : 3 ≤ f) :
    ∃ nl, busExpand ⟨true, N, [1], [0], [2]⟩ = .ok nl ∧
      nl.eval inp f t (.out (N-q)) 1 =
        some ⟨{ w := 1, bool := true }, v.bits / 2^(N-1-q) % 2⟩ := by
  exact ⟨busExpandEqualBoolDrawing N, busExpandEqualBool_eq N hN,
    busExpandEqualBoolDrawing_eval N q hq inp v hv t f hx hf⟩
end Casper.Blocks
