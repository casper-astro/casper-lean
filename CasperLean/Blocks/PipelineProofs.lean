/-
  Universal correctness of the drawn `pipeline` block under `Netlist.eval`.
  This concerns the recursive reference evaluator, not the separately implemented `run`.
-/
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Blocks.Timing

namespace Casper.Blocks
open Casper.HW

/-- The drawing before `clean_blocks`. -/
def pipelineDrawing (L : ℕ) : Netlist PipeV where
  blocks := [(.d, .inport 1), (.q, .outport 1)] ++
    (List.range L).map fun z => (.reg z, .register)
  wires := if L = 0 then [⟨.d, 1, .q, 1⟩]
    else (List.range (L - 1)).map (fun z => ⟨.reg z, 1, .reg (z + 1), 1⟩) ++
      [⟨.d, 1, .reg 0, 1⟩, ⟨.reg (L - 1), 1, .q, 1⟩]
  name := fun | .d => "d" | .q => "q" | .reg z => s!"Register{z}"

private theorem drawing_prim_d (L : ℕ) : (pipelineDrawing L).prim .d = some (.inport 1) := by
  simp [pipelineDrawing, Netlist.prim]

private theorem drawing_prim_q (L : ℕ) : (pipelineDrawing L).prim .q = some (.outport 1) := by
  simp [pipelineDrawing, Netlist.prim]

private theorem drawing_prim_reg (L i : ℕ) (hi : i < L) :
    (pipelineDrawing L).prim (.reg i) = some .register := by
  apply (pipelineDrawing L).prim_of_unique (.reg i) .register
  · simp [pipelineDrawing, hi]
  · rintro ⟨b, p⟩ hb he
    simp only [pipelineDrawing, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hb
    rcases hb with (h | h) | ⟨z, hz, h⟩
    · cases h; cases he
    · cases h; cases he
    · cases h; rfl

private theorem drawing_driver_reg_zero (L : ℕ) (hL : 0 < L) :
    (pipelineDrawing L).driver (.reg 0) 1 = some (.d, 1) := by
  apply (pipelineDrawing L).driver_of_unique (.reg 0) 1 .d 1
  · simp [pipelineDrawing, show L ≠ 0 by omega]
  · intro w hw hd hp
    simp only [pipelineDrawing, show L ≠ 0 by omega, ↓reduceIte, List.mem_append,
      List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨z, hz, rfl⟩ | (rfl | rfl)
    · simp at hd
    · rfl
    · cases hd

private theorem drawing_driver_reg_succ (L i : ℕ) (hi : i + 1 < L) :
    (pipelineDrawing L).driver (.reg (i + 1)) 1 = some (.reg i, 1) := by
  apply (pipelineDrawing L).driver_of_unique (.reg (i + 1)) 1 (.reg i) 1
  · simp [pipelineDrawing, show L ≠ 0 by omega, show i < L - 1 by omega]
  · intro w hw hd hp
    simp only [pipelineDrawing, show L ≠ 0 by omega, ↓reduceIte, List.mem_append,
      List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨z, hz, rfl⟩ | (rfl | rfl)
    · simp at hd
      subst z
      rfl
    · simp at hd
    · cases hd

private theorem drawing_driver_q_zero :
    (pipelineDrawing 0).driver .q 1 = some (.d, 1) := by
  simp [pipelineDrawing, Netlist.driver]

private theorem drawing_driver_q_pos (L : ℕ) (hL : 0 < L) :
    (pipelineDrawing L).driver .q 1 = some (.reg (L - 1), 1) := by
  apply (pipelineDrawing L).driver_of_unique .q 1 (.reg (L - 1)) 1
  · simp [pipelineDrawing, show L ≠ 0 by omega]
  · intro w hw hd hp
    simp only [pipelineDrawing, show L ≠ 0 by omega, ↓reduceIte, List.mem_append,
      List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨z, hz, rfl⟩ | (rfl | rfl)
    · cases hd
    · cases hd
    · rfl

private theorem drawing_driver_q_some (L : ℕ) :
    ((pipelineDrawing L).driver .q 1).isSome = true := by
  by_cases h : L = 0
  · subst L; simp [drawing_driver_q_zero]
  · simp [drawing_driver_q_pos L (by omega)]

private theorem drawing_driver_reg_some (L i : ℕ) (hi : i < L) :
    ((pipelineDrawing L).driver (.reg i) 1).isSome = true := by
  cases i with
  | zero => simp [drawing_driver_reg_zero L hi]
  | succ i => simp [drawing_driver_reg_succ L i hi]

private theorem connected_of_driver {ι : Type} [DecidableEq ι] (nl : Netlist ι) (b : ι) (j : ℕ)
    (h : (nl.driver b j).isSome = true) : ∃ w ∈ nl.wires, w.src = b ∨ w.dst = b := by
  have he : (nl.wires.find? fun w => w.dst = b ∧ w.dp = j).isSome = true := by
    simpa [Netlist.driver] using h
  obtain ⟨w, hw, hp⟩ := List.find?_isSome.mp he
  exact ⟨w, hw, Or.inr (of_decide_eq_true hp).1⟩

private theorem drawing_connected_d (L : ℕ) :
    ∃ w ∈ (pipelineDrawing L).wires, w.src = .d ∨ w.dst = .d := by
  by_cases h : L = 0
  · subst L
    exact ⟨⟨.d, 1, .q, 1⟩, by simp [pipelineDrawing], Or.inl rfl⟩
  · exact ⟨⟨.d, 1, .reg 0, 1⟩, by simp [pipelineDrawing, h], Or.inl rfl⟩

/-- `clean_blocks` preserves the generated drawing for every latency. -/
theorem pipelineDrawing_clean (L : ℕ) : (pipelineDrawing L).clean = pipelineDrawing L := by
  apply (pipelineDrawing L).clean_eq_self
  · intro b p hb j hj
    simp only [pipelineDrawing, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hb
    rcases hb with (h | h) | ⟨i, hi, h⟩
    · cases h; simp [Prim.arity] at hj
    · cases h
      have : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      exact drawing_driver_q_some L
    · cases h
      have : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      exact drawing_driver_reg_some L i hi
  · intro b p hb
    simp only [pipelineDrawing, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hb
    rcases hb with (h | h) | ⟨i, hi, h⟩
    · cases h; exact drawing_connected_d L
    · cases h; exact connected_of_driver _ _ _ (drawing_driver_q_some L)
    · cases h; exact connected_of_driver _ _ _ (drawing_driver_reg_some L i hi)

/-- The actual generator succeeds and returns this drawing at every natural latency. -/
theorem pipeline_nat (L : ℕ) : pipeline (L : ℤ) = .ok (pipelineDrawing L) := by
  have h : ¬ (L : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg L)
  simp only [pipeline, h, ↓reduceIte, Int.toNat_natCast]
  change Except.ok ((pipelineDrawing L).clean) = _
  rw [pipelineDrawing_clean]

private theorem drawing_eval_reg (L : ℕ) (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty, x t⟩) :
    ∀ i, i < L → ∀ f, i + 2 ≤ f → ∀ t sp,
      (pipelineDrawing L).eval inp f t (.reg i) sp = some ⟨ty, delayed (i + 1) 0 x t⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi f hf t sp
    obtain ⟨g, rfl⟩ : ∃ g, f = (g + 1) + 1 := ⟨f - 2, by omega⟩
    have hin : ∀ t, (pipelineDrawing L).eval inp (g + 1) t .d 1 = some ⟨ty, x t⟩ := by
      intro t
      rw [(pipelineDrawing L).eval_inport inp (drawing_prim_d L)]
      exact hx t
    exact (pipelineDrawing L).eval_register_delayed inp (drawing_prim_reg L 0 hi)
      (drawing_driver_reg_zero L hi) (g + 1) hin t sp
  | succ i ih =>
    intro hi f hf t sp
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hprev : ∀ t, (pipelineDrawing L).eval inp g t (.reg i) 1 =
        some ⟨ty, delayed (i + 1) 0 x t⟩ := by
      intro t
      exact ih (by omega) g (by omega) t 1
    rw [(pipelineDrawing L).eval_register_delayed inp (drawing_prim_reg L (i + 1) hi)
      (drawing_driver_reg_succ L i hi) g hprev, delayed_delayed]
    simp only [show 1 + (i + 1) = i + 1 + 1 by omega]

/-- The uncleaned drawing has precisely the desired behavior, with sufficient fuel. -/
private theorem drawing_eval (L : ℕ) (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty, x t⟩) (f : ℕ) (hf : L + 2 ≤ f) (t : ℕ) :
    (pipelineDrawing L).eval inp f t .q 1 = some ⟨ty, delayed L 0 x t⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  by_cases hL : L = 0
  · subst L
    rw [(pipelineDrawing 0).eval_outport inp (drawing_prim_q 0) drawing_driver_q_zero]
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [(pipelineDrawing 0).eval_inport inp (drawing_prim_d 0), hx, delayed_zero]
  · have hpos : 0 < L := by omega
    rw [(pipelineDrawing L).eval_outport inp (drawing_prim_q L) (drawing_driver_q_pos L hpos)]
    have hr := drawing_eval_reg L inp ty x hx (L - 1) (by omega) g (by omega) t 1
    have hsub : L - 1 + 1 = L := by omega
    simpa only [hsub] using hr

/-- For every natural latency, the netlist returned by `pipeline` delays the input
bits by that latency, with zero bits at power-up and the same input type. Fuel is
bounded only by the depth of the generated chain, independently of the cycle. -/
theorem pipeline_eval (L : ℕ) (nl : Netlist PipeV)
    (hpipe : pipeline (L : ℤ) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty, x t⟩) (f : ℕ) (hf : L + 2 ≤ f) (t : ℕ) :
    nl.eval inp f t .q 1 = some ⟨ty, delayed L 0 x t⟩ := by
  rw [pipeline_nat] at hpipe
  have : pipelineDrawing L = nl := Except.ok.inj hpipe
  subst nl
  exact drawing_eval L inp ty x hx f hf t

/-- Before the chain is filled, its output has zero bits in the input's type. -/
theorem pipeline_eval_startup (L : ℕ) (nl : Netlist PipeV)
    (hpipe : pipeline (L : ℤ) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty, x t⟩) (f : ℕ) (hf : L + 2 ≤ f)
    (t : ℕ) (ht : t < L) : nl.eval inp f t .q 1 = some ⟨ty, 0⟩ := by
  rw [pipeline_eval L nl hpipe inp ty x hx f hf t, delayed_of_lt 0 x ht]

/-- Once filled, the output equals the input from `L` cycles earlier. -/
theorem pipeline_eval_after (L : ℕ) (nl : Netlist PipeV)
    (hpipe : pipeline (L : ℤ) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨ty, x t⟩) (f : ℕ) (hf : L + 2 ≤ f)
    (t : ℕ) (ht : L ≤ t) : nl.eval inp f t .q 1 = some ⟨ty, x (t - L)⟩ := by
  rw [pipeline_eval L nl hpipe inp ty x hx f hf t, delayed_of_le 0 x ht]

end Casper.Blocks
