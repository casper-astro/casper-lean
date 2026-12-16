/-
  Reference-evaluator correctness of the actual convert_of generator's data output.
  No claim is made here about the numerical correctness of its overflow flag.
-/
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Blocks.Convert

namespace Casper.Convert
open Casper.HW Casper.Fixed

/-- Number of lost whole bits used by the generator's overflow circuit. -/
def convertOfLost (p : ConvertOfP) : ℤ :=
  max ((p.bitWidthI - p.binaryPointI) - (p.bitWidthO - p.binaryPointO)) 0

def convertOfAndLatency (p : ConvertOfP) : ℕ := if p.latency > 1 then 1 else 0

def convertOfCount (p : ConvertOfP) : ℕ := (convertOfLost p).toNat + 1

private def coName : CO → String
  | .din => "din" | .dout => "dout" | .of => "of" | .convert => "convert" | .never => "never"
  | .all0 => "all_0s" | .all1 => "all_1s" | .slice i => s!"slice{i}" | .invert i => s!"invert{i}"
  | .and => "and"

private def coSliceBlocks (j : ℕ) : List (CO × Prim) :=
  [(.slice (j+1), .sliceU 1 (-(j : ℤ)) true), (.invert (j+1), .inverter 0)]
private def coSliceWires (j : ℕ) : List (Wire CO) :=
  [⟨.din, 1, .slice (j+1), 1⟩, ⟨.slice (j+1), 1, .all1, j+1⟩,
   ⟨.slice (j+1), 1, .invert (j+1), 1⟩, ⟨.invert (j+1), 1, .all0, j+1⟩]

/-- The complete generator drawing before cleanup, including overflow circuitry. -/
def convertOfDrawing (p : ConvertOfP) : Netlist CO where
  blocks := [(.din, .inport 1), (.dout, .outport 1), (.of, .outport 2),
    (.convert, .xconvert .signed p.bitWidthO.toNat p.binaryPointO p.q p.o p.latency)] ++
    if convertOfLost p = 0 then [(.never, .constant { w := 1, bool := true } 0 "0")]
    else [(.all0, .logical .nand (convertOfCount p) (p.latency - convertOfAndLatency p)),
      (.all1, .logical .nand (convertOfCount p) (p.latency - convertOfAndLatency p))] ++
      (List.range (convertOfCount p)).flatMap coSliceBlocks ++
      [(.and, .logical .and 2 (convertOfAndLatency p))]
  wires := [⟨.din, 1, .convert, 1⟩, ⟨.convert, 1, .dout, 1⟩] ++
    if convertOfLost p = 0 then [⟨.never, 1, .of, 1⟩]
    else (List.range (convertOfCount p)).flatMap coSliceWires ++
      [⟨.all0, 1, .and, 1⟩, ⟨.all1, 1, .and, 2⟩, ⟨.and, 1, .of, 1⟩]
  name := coName

private theorem co_fold {α β γ : Type} (l : List α) (a : List β) (b : List γ)
    (f : α → List β) (g : α → List γ) :
    l.foldl (fun s x => (s.1 ++ f x, s.2 ++ g x)) (a,b) =
      (a ++ l.flatMap f, b ++ l.flatMap g) := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

/-- The transcription yields the displayed drawing followed by cleanup, in both branches. -/
theorem convertOf_eq_clean (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0) :
    convertOfNl p = .ok (convertOfDrawing p).clean := by
  by_cases h : convertOfLost p = 0
  · simp only [convertOfLost] at h
    simp only [convertOfNl, hi, ho, false_or, ↓reduceIte, h, convertOfDrawing,
      convertOfLost]
    rfl
  · simp only [convertOfLost] at h
    simp only [convertOfNl, hi, ho, false_or, ↓reduceIte, h, convertOfDrawing,
      convertOfLost, convertOfAndLatency, convertOfCount, List.forIn_pure_yield_eq_foldl,
      co_fold]
    rfl

private theorem co_mem_blocks (p : ConvertOfP) (v : CO × Prim) :
    v ∈ (convertOfDrawing p).blocks ↔
      v = (.din, .inport 1) ∨ v = (.dout, .outport 1) ∨ v = (.of, .outport 2) ∨
      v = (.convert, .xconvert .signed p.bitWidthO.toNat p.binaryPointO p.q p.o p.latency) ∨
      (convertOfLost p = 0 ∧ v = (.never, .constant {w := 1, bool := true} 0 "0")) ∨
      (convertOfLost p ≠ 0 ∧
        (v = (.all0, .logical .nand (convertOfCount p) (p.latency - convertOfAndLatency p)) ∨
         v = (.all1, .logical .nand (convertOfCount p) (p.latency - convertOfAndLatency p)) ∨
         (∃ j < convertOfCount p,
          v = (.slice (j+1), .sliceU 1 (-(j : ℤ)) true) ∨
          v = (.invert (j+1), .inverter 0)) ∨
         v = (.and, .logical .and 2 (convertOfAndLatency p)))) := by
  by_cases h : convertOfLost p = 0 <;>
    simp [convertOfDrawing, h, coSliceBlocks, List.mem_flatMap, List.mem_range]

private theorem co_mem_wires (p : ConvertOfP) (w : Wire CO) :
    w ∈ (convertOfDrawing p).wires ↔
      w = ⟨.din,1,.convert,1⟩ ∨ w = ⟨.convert,1,.dout,1⟩ ∨
      (convertOfLost p = 0 ∧ w = ⟨.never,1,.of,1⟩) ∨
      (convertOfLost p ≠ 0 ∧
        ((∃ j < convertOfCount p,
          w = ⟨.din,1,.slice (j+1),1⟩ ∨ w = ⟨.slice (j+1),1,.all1,j+1⟩ ∨
          w = ⟨.slice (j+1),1,.invert (j+1),1⟩ ∨ w = ⟨.invert (j+1),1,.all0,j+1⟩) ∨
         w = ⟨.all0,1,.and,1⟩ ∨ w = ⟨.all1,1,.and,2⟩ ∨ w = ⟨.and,1,.of,1⟩)) := by
  by_cases h : convertOfLost p = 0 <;>
    simp [convertOfDrawing, h, coSliceWires, List.mem_flatMap, List.mem_range]

private theorem driver_some_of_mem {ι : Type} [DecidableEq ι] (nl : Netlist ι) (w : Wire ι)
    (hw : w ∈ nl.wires) : (nl.driver w.dst w.dp).isSome = true := by
  simp only [Netlist.driver, Option.isSome_map, List.find?_isSome]
  exact ⟨w, hw, by simp⟩

private theorem connected_of_driver {ι : Type} [DecidableEq ι] (nl : Netlist ι) (b : ι) (j : ℕ)
    (h : (nl.driver b j).isSome = true) : ∃ w ∈ nl.wires, w.src = b ∨ w.dst = b := by
  have he : (nl.wires.find? fun w => w.dst = b ∧ w.dp = j).isSome = true := by
    simpa [Netlist.driver] using h
  obtain ⟨w, hw, hp⟩ := List.find?_isSome.mp he
  exact ⟨w, hw, Or.inr (of_decide_eq_true hp).1⟩

private theorem co_driven (p : ConvertOfP) (b : CO) (prim : Prim)
    (hb : (b, prim) ∈ (convertOfDrawing p).blocks) (j : ℕ) (hj : j < prim.arity) :
    ((convertOfDrawing p).driver b (j+1)).isSome = true := by
  rcases (co_mem_blocks p (b,prim)).mp hb with hd | hd | hof | hcv | ⟨hz,hn⟩ |
    ⟨hz,h0 | h1 | ⟨q,hq,hs|hv⟩ | ha⟩
  · cases hd; simp [Prim.arity] at hj
  · cases hd
    have : j = 0 := by simp [Prim.arity] at hj; omega
    subst j
    apply driver_some_of_mem (convertOfDrawing p) ⟨.convert,1,.dout,1⟩
    exact (co_mem_wires p _).mpr (Or.inr (Or.inl rfl))
  · cases hof
    have : j = 0 := by simp [Prim.arity] at hj; omega
    subst j
    by_cases hz : convertOfLost p = 0
    · apply driver_some_of_mem (convertOfDrawing p) ⟨.never,1,.of,1⟩
      exact (co_mem_wires p _).mpr (Or.inr (Or.inr (Or.inl ⟨hz,rfl⟩)))
    · apply driver_some_of_mem (convertOfDrawing p) ⟨.and,1,.of,1⟩
      exact (co_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr ⟨hz,Or.inr (Or.inr (Or.inr rfl))⟩)))
  · cases hcv
    have : j = 0 := by simp [Prim.arity] at hj; omega
    subst j
    apply driver_some_of_mem (convertOfDrawing p) ⟨.din,1,.convert,1⟩
    exact (co_mem_wires p _).mpr (Or.inl rfl)
  · cases hn; simp [Prim.arity] at hj
  · cases h0
    have hj' : j < convertOfCount p := by simpa [Prim.arity] using hj
    apply driver_some_of_mem (convertOfDrawing p) ⟨.invert (j+1),1,.all0,j+1⟩
    exact (co_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr
      ⟨hz, Or.inl ⟨j,hj',Or.inr (Or.inr (Or.inr rfl))⟩⟩)))
  · cases h1
    have hj' : j < convertOfCount p := by simpa [Prim.arity] using hj
    apply driver_some_of_mem (convertOfDrawing p) ⟨.slice (j+1),1,.all1,j+1⟩
    exact (co_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr
      ⟨hz, Or.inl ⟨j,hj',Or.inr (Or.inl rfl)⟩⟩)))
  · cases hs
    have : j = 0 := by simp [Prim.arity] at hj; omega
    subst j
    apply driver_some_of_mem (convertOfDrawing p) ⟨.din,1,.slice (q+1),1⟩
    exact (co_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr
      ⟨hz, Or.inl ⟨q,hq,Or.inl rfl⟩⟩)))
  · cases hv
    have : j = 0 := by simp [Prim.arity] at hj; omega
    subst j
    apply driver_some_of_mem (convertOfDrawing p) ⟨.slice (q+1),1,.invert (q+1),1⟩
    exact (co_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr
      ⟨hz, Or.inl ⟨q,hq,Or.inr (Or.inr (Or.inl rfl))⟩⟩)))
  · cases ha
    have hj' : j < 2 := by simpa [Prim.arity] using hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · apply driver_some_of_mem (convertOfDrawing p) ⟨.all0,1,.and,1⟩
      exact (co_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr ⟨hz,Or.inr (Or.inl rfl)⟩)))
    · apply driver_some_of_mem (convertOfDrawing p) ⟨.all1,1,.and,2⟩
      exact (co_mem_wires p _).mpr (Or.inr (Or.inr (Or.inr ⟨hz,Or.inr (Or.inr (Or.inl rfl))⟩)))

/-- Cleanup preserves the entire drawing, in both overflow-circuit branches. -/
theorem convertOfDrawing_clean (p : ConvertOfP) :
    (convertOfDrawing p).clean = convertOfDrawing p := by
  apply Netlist.clean_eq_self
  · exact co_driven p
  · intro b prim hb
    by_cases hp : 0 < prim.arity
    · exact connected_of_driver _ _ 1 (co_driven p b prim hb 0 hp)
    · have hzero : prim.arity = 0 := by omega
      rcases (co_mem_blocks p (b,prim)).mp hb with hd | hd | hof | hcv | ⟨hz,hn⟩ |
        ⟨hz,h0 | h1 | ⟨q,hq,hs|hv⟩ | ha⟩
      · cases hd
        refine ⟨⟨.din,1,.convert,1⟩, ?_, Or.inl rfl⟩
        exact (co_mem_wires p _).mpr (Or.inl rfl)
      · cases hd; simp [Prim.arity] at hzero
      · cases hof; simp [Prim.arity] at hzero
      · cases hcv; simp [Prim.arity] at hzero
      · cases hn
        refine ⟨⟨.never,1,.of,1⟩, ?_, Or.inl rfl⟩
        exact (co_mem_wires p _).mpr (Or.inr (Or.inr (Or.inl ⟨hz,rfl⟩)))
      · cases h0; simp [Prim.arity, convertOfCount] at hzero
      · cases h1; simp [Prim.arity, convertOfCount] at hzero
      · cases hs; simp [Prim.arity] at hzero
      · cases hv; simp [Prim.arity] at hzero
      · cases ha; simp [Prim.arity] at hzero

/-- Both nonzero-width generator branches succeed and preserve the displayed drawing. -/
theorem convertOf_eq (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0) :
    convertOfNl p = .ok (convertOfDrawing p) := by
  rw [convertOf_eq_clean p hi ho, convertOfDrawing_clean]

private theorem co_prim_din (p : ConvertOfP) :
    (convertOfDrawing p).prim .din = some (.inport 1) := by
  simp [convertOfDrawing, Netlist.prim]

private theorem co_prim_dout (p : ConvertOfP) :
    (convertOfDrawing p).prim .dout = some (.outport 1) := by
  simp [convertOfDrawing, Netlist.prim]

private theorem co_prim_convert (p : ConvertOfP) :
    (convertOfDrawing p).prim .convert = some
      (.xconvert .signed p.bitWidthO.toNat p.binaryPointO p.q p.o p.latency) := by
  simp [convertOfDrawing, Netlist.prim]

private theorem co_driver_convert (p : ConvertOfP) :
    (convertOfDrawing p).driver .convert 1 = some (.din,1) := by
  simp [convertOfDrawing, Netlist.driver]

private theorem co_driver_dout (p : ConvertOfP) :
    (convertOfDrawing p).driver .dout 1 = some (.convert,1) := by
  simp [convertOfDrawing, Netlist.driver]

/-- Declared signed fixed-point type of the data input. -/
def convertOfInputTy (p : ConvertOfP) : Ty :=
  { w := p.bitWidthI.toNat, arith := .signed, bp := p.binaryPointI }

/-- Declared signed fixed-point type of the data output. -/
def convertOfOutputTy (p : ConvertOfP) : Ty :=
  { w := p.bitWidthO.toNat, arith := .signed, bp := p.binaryPointO }

/-- Fixed-point conversion of one input word: interpret, requantize, fit, encode. -/
def convertOfWord (p : ConvertOfP) (x : ℕ) : ℕ :=
  toBits p.bitWidthO.toNat
    (fit p.o true p.bitWidthO.toNat
      (requant p.q (ofBits true p.bitWidthI.toNat x) p.binaryPointI p.binaryPointO))

private theorem co_inputs (p : ConvertOfP) (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨convertOfInputTy p, x t⟩) (g t : ℕ) :
    (convertOfDrawing p).inputsAll inp (g+1) .convert 1 t =
      some [⟨convertOfInputTy p, x t⟩] := by
  simp [Netlist.inputsAll, co_driver_convert, (convertOfDrawing p).eval_inport inp
    (co_prim_din p), hx]

private theorem co_data (p : ConvertOfP) (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨convertOfInputTy p, x t⟩) (g t : ℕ) :
    (convertOfDrawing p).eval inp (g+3) t .dout 1 =
      some ⟨convertOfOutputTy p, delayed p.latency 0 (fun t => convertOfWord p (x t)) t⟩ := by
  rw [(convertOfDrawing p).eval_outport inp (co_prim_dout p) (co_driver_dout p)]
  rw [(convertOfDrawing p).eval_comb inp (co_prim_convert p) rfl rfl (by intro n h; cases h)]
  simp only [Prim.arity, Prim.latency, co_inputs p inp x hx, Option.bind_some]
  by_cases hL : p.latency = 0
  · simp [Prim.evalComb, TV.val, convertOfInputTy, convertOfOutputTy, convertOfWord,
      delayed, hL]
  · by_cases ht : p.latency ≤ t
    · simp [Prim.evalComb, TV.val, convertOfInputTy, convertOfOutputTy, convertOfWord,
        delayed, hL, ht]
    · simp [Prim.evalComb, TV.val, convertOfInputTy, convertOfOutputTy,
        delayed, hL, ht]

/-- For every positive input and output width, the actual generator produces one
netlist whose data output has the declared signed type and whose bits are the
fixed-point conversion delayed by the configured latency (zero during startup).
The arithmetic statement holds for every quantization and overflow mode. -/
theorem convertOf_correct (p : ConvertOfP) (hi : 0 < p.bitWidthI) (ho : 0 < p.bitWidthO)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨convertOfInputTy p, x t⟩) (f : ℕ) (hf : 3 ≤ f) :
    ∃ nl, convertOfNl p = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 =
        some ⟨convertOfOutputTy p, delayed p.latency 0 (fun t => convertOfWord p (x t)) t⟩ := by
  refine ⟨convertOfDrawing p, convertOf_eq p (by omega) (by omega), ?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3, by omega⟩
  intro t
  exact co_data p inp x hx g t

/-- The data-output contract for any netlist returned by the actual generator. -/
theorem convertOf_eval (p : ConvertOfP) (hi : 0 < p.bitWidthI) (ho : 0 < p.bitWidthO)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨convertOfInputTy p, x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist CO) (hg : convertOfNl p = .ok nl) : ∀ t,
      nl.eval inp f t .dout 1 =
        some ⟨convertOfOutputTy p, delayed p.latency 0 (fun t => convertOfWord p (x t)) t⟩ := by
  obtain ⟨nl', hg', he⟩ := convertOf_correct p hi ho inp x hx f hf
  have h : nl' = nl := Except.ok.inj (hg'.symm.trans hg)
  simpa [h] using he

/-- Before the configured latency elapses, the data output has the declared type and zero bits. -/
theorem convertOf_eval_startup (p : ConvertOfP) (hi : 0 < p.bitWidthI) (ho : 0 < p.bitWidthO)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨convertOfInputTy p, x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist CO) (hg : convertOfNl p = .ok nl) (t : ℕ) (ht : t < p.latency) :
    nl.eval inp f t .dout 1 = some ⟨convertOfOutputTy p, 0⟩ := by
  rw [convertOf_eval p hi ho inp x hx f hf nl hg t, delayed_of_lt 0 _ ht]

/-- At and after the configured latency, the data output is the conversion of the
input from that many cycles earlier. -/
theorem convertOf_eval_after (p : ConvertOfP) (hi : 0 < p.bitWidthI) (ho : 0 < p.bitWidthO)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨convertOfInputTy p, x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist CO) (hg : convertOfNl p = .ok nl) (t : ℕ) (ht : p.latency ≤ t) :
    nl.eval inp f t .dout 1 = some ⟨convertOfOutputTy p, convertOfWord p (x (t - p.latency))⟩ := by
  rw [convertOf_eval p hi ho inp x hx f hf nl hg t, delayed_of_le 0 _ ht]

private theorem co_prim_of (p : ConvertOfP) :
    (convertOfDrawing p).prim .of = some (.outport 2) := by
  simp [convertOfDrawing, Netlist.prim]

private theorem co_prim_never (p : ConvertOfP) (hz : convertOfLost p = 0) :
    (convertOfDrawing p).prim .never = some (.constant {w := 1, bool := true} 0 "0") := by
  simp [convertOfDrawing, Netlist.prim, hz]

private theorem co_driver_of_zero (p : ConvertOfP) (hz : convertOfLost p = 0) :
    (convertOfDrawing p).driver .of 1 = some (.never,1) := by
  simp [convertOfDrawing, Netlist.driver, hz]

/-- In the zero-lost-bit branch the generated overflow flag is the constant false,
regardless of the input or quantization mode. -/
theorem convertOf_zeroLost_flag (p : ConvertOfP) (hi : p.bitWidthI ≠ 0) (ho : p.bitWidthO ≠ 0)
    (hz : convertOfLost p = 0) (inp : ℕ → ℕ → Option TV) (f t : ℕ) (hf : 2 ≤ f)
    (nl : Netlist CO) (hg : convertOfNl p = .ok nl) :
    nl.eval inp f t .of 1 = some ⟨{w := 1, bool := true}, 0⟩ := by
  have hn : nl = convertOfDrawing p := Except.ok.inj (hg.symm.trans (convertOf_eq p hi ho))
  subst nl
  obtain ⟨g,rfl⟩ : ∃ g, f = g+2 := ⟨f-2, by omega⟩
  rw [(convertOfDrawing p).eval_outport inp (co_prim_of p) (co_driver_of_zero p hz)]
  rw [(convertOfDrawing p).eval_constant inp (co_prim_never p hz)]
  norm_num [Fixed.toBits, Fixed.fit, Fixed.lo, Fixed.hi]

/-- A rounding overflow that the zero-lost-bit branch cannot signal. -/
def convertOfRoundingWitness : ConvertOfP :=
  ⟨4, 3, 3, 2, .roundInf, .wrap, 0⟩

/-- Constant input stream for the rounding-overflow example. -/
def convertOfRoundingInput : ℕ → ℕ → Option TV :=
  fun _ _ => some ⟨convertOfInputTy convertOfRoundingWitness, 7⟩

/-- The 4-bit signed input `0111` rounds to integer 4 at binary point 2,
which exceeds the 3-bit signed maximum 3. The generated drawing wraps to
`100` and simultaneously returns a false overflow flag. -/
theorem convertOf_rounding_overflow_example :
    ∃ nl, convertOfNl convertOfRoundingWitness = .ok nl ∧
      nl.eval convertOfRoundingInput 3 0 .dout 1 =
        some ⟨{w := 3, arith := .signed, bp := 2}, 4⟩ ∧
      nl.eval convertOfRoundingInput 3 0 .of 1 = some ⟨{w := 1, bool := true}, 0⟩ ∧
      requant .roundInf (ofBits true 4 7) 3 2 = 4 ∧ Fixed.hi true 3 = 3 := by
  have hi : convertOfRoundingWitness.bitWidthI ≠ 0 := by decide
  have ho : convertOfRoundingWitness.bitWidthO ≠ 0 := by decide
  have hz : convertOfLost convertOfRoundingWitness = 0 := by decide
  have hg := convertOf_eq convertOfRoundingWitness hi ho
  refine ⟨convertOfDrawing convertOfRoundingWitness, hg, ?_, ?_, ?_, ?_⟩
  · have h := co_data convertOfRoundingWitness convertOfRoundingInput (fun _ => 7)
      (by intro t; rfl) 0 0
    have hword : convertOfWord convertOfRoundingWitness 7 = 4 := by decide
    simp only [delayed, hword] at h
    simpa [convertOfRoundingWitness, convertOfOutputTy] using h
  · exact convertOf_zeroLost_flag convertOfRoundingWitness hi ho hz convertOfRoundingInput 3 0
      (by decide) (convertOfDrawing convertOfRoundingWitness) hg
  · decide
  · decide

end Casper.Convert
