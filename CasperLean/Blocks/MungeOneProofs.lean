/- The generated one-division munge bypass, including output type reinterpretation. -/
import CasperLean.Blocks.Bus
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

def mungeOneDrawing (arith : Arith) (bp : ℤ) : Netlist MG where
  blocks := [(.din,.inport 1), (.reinterpretOut,.reinterpret arith bp), (.dout,.outport 1)]
  wires := [⟨.reinterpretOut,1,.dout,1⟩, ⟨.din,1,.reinterpretOut,1⟩]
  name
    | .din => "din" | .reinterpretOut => "reinterpret_out" | .dout => "dout"
    | .reinterpret => "reinterpret" | .split => "split" | .join => "join"

theorem mungeOne_clean (arith : Arith) (bp : ℤ) :
    (mungeOneDrawing arith bp).clean = mungeOneDrawing arith bp := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    simp only [mungeOneDrawing, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h|h|h <;> cases h
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [mungeOneDrawing, Netlist.driver]
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [mungeOneDrawing, Netlist.driver]
  · intro b p hb
    simp only [mungeOneDrawing, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h|h|h <;> cases h <;> simp [mungeOneDrawing]

/-- The standard one-division parameters produce the actual bypass drawing. -/
theorem munge_one_eq (w : ℕ) (arith : Arith) (bp : ℤ) (hw : 0 < w) (hbp : bp ≤ w) :
    munge ⟨1,[(w : ℤ)],[0],arith,bp⟩ = .ok (mungeOneDrawing arith bp) := by
  have hw0 : w ≠ 0 := by omega
  simp [munge, Casper.Munge.orderMod, Casper.Munge.findIdx, Casper.Munge.deleteAt,
    hw0, not_lt.mpr hbp, List.filter_cons,
    List.getD, List.range_succ]
  exact congrArg Except.ok (mungeOne_clean arith bp)

/-- The actual one-division graph preserves the raw word and actual input width,
sets arithmetic type and binary point, and clears the Boolean tag. There is no
latency or raw-bit fit assumption; the configured width is not an input-width check. -/
theorem munge_one_eval (w : ℕ) (arith : Arith) (bp : ℤ) (hw : 0 < w) (hbp : bp ≤ w)
    (nl : Netlist MG) (hg : munge ⟨1,[(w : ℤ)],[0],arith,bp⟩ = .ok nl)
    (inp : ℕ → ℕ → Option TV) (v : TV) (t f : ℕ) (hf : 3 ≤ f)
    (hv : inp 1 t = some v) :
    nl.eval inp f t .dout 1 =
      some ⟨{v.ty with arith := arith, bp := bp, bool := false},v.bits⟩ := by
  have hn : nl = mungeOneDrawing arith bp :=
    Except.ok.inj (hg.symm.trans (munge_one_eq w arith bp hw hbp))
  subst nl
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [(mungeOneDrawing arith bp).eval_outport inp (n := 1) (s := .reinterpretOut) (q := 1)
    (by simp [mungeOneDrawing, Netlist.prim]) (by simp [mungeOneDrawing, Netlist.driver])]
  rw [(mungeOneDrawing arith bp).eval_unary0 inp (p := .reinterpret arith bp) (s := .din) (q := 1)
    (by simp [mungeOneDrawing, Netlist.prim]) (by simp [mungeOneDrawing, Netlist.driver])
    rfl rfl rfl rfl (by intro n h; cases h)]
  rw [(mungeOneDrawing arith bp).eval_inport inp (n := 1)
    (by simp [mungeOneDrawing, Netlist.prim]), hv]
  rfl

end Casper.Blocks
