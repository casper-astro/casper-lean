/- Actual generated one-division munge execution, retaining raw words and types. -/
import CasperLean.Blocks.MungeOneProofs
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Exactly the final source reinterpretation. It preserves the actual input
width and raw bits, regardless of the configured division width. -/
def mungeOneValue (a : Arith) (bp : ℤ) (v : TV) : TV :=
  ⟨{v.ty with arith := a, bp := bp, bool := false},v.bits⟩

/-- Full finite output prefix, including missing samples and varying types. -/
def mungeOneRunStream (a : Arith) (bp : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t =>
    ((ins[0]?.bind (·[t]?)).getD none).map (mungeOneValue a bp)

private def moInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none

private def moState (a : Arith) (bp : ℤ) (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[moInput ins T],some #[mungeOneRunStream a bp ins T],
    some #[mungeOneRunStream a bp ins T]]

private theorem mo_reinterpret (a:Arith)(bp:ℤ)(ins:Array (Array (Option TV)))(T:ℕ)(src:Array (Option TV)) :
 runBlockStreams ins T (.reinterpret a bp) [src] =
 #[(List.range (T+1)).toArray.map fun t => (src[t]?.getD none).map (mungeOneValue a bp)] := by
  simp only [runBlockStreams, Prim.stateful, Bool.false_eq_true, ↓reduceIte,
    Prim.latency, List.map_cons, List.map_nil,
    List.mapM_cons, List.mapM_nil]
  congr 2
  congr 1
  funext t
  cases src[t]?.getD none <;> simp [Prim.evalComb,mungeOneValue]

private theorem mo_scan (a : Arith) (bp : ℤ) (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (mungeOneDrawing a bp) ins T (Array.replicate 3 none) =
      (moState a bp ins T,true) := by
  have hin : runBlockStreams ins T (.inport 1) [] = #[moInput ins T] := rfl
  have hout : ∀ xs : List (Array (Option TV)),
      runBlockStreams ins T (.outport 1) xs = #[xs.headD (Array.replicate (T+1) none)] := by
    intro xs
    rfl
  have hr : runBlockStreams ins T (.reinterpret a bp) [moInput ins T] =
      #[mungeOneRunStream a bp ins T] := by
    rw [mo_reinterpret]
    simp [moInput,mungeOneRunStream]
    intro j hj
    simp [show j < T+1 by omega]
  rw [runScan_eq_foldl]
  simp [mungeOneDrawing,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
    Prim.arity,List.findIdx?_cons,List.range_succ,hin,hout,hr,moState,
    show (Array.replicate 3 none : RunState) = #[none,none,none] from rfl]

private theorem mo_schedule (a : Arith) (bp : ℤ) (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (mungeOneDrawing a bp) ins T = moState a bp ins T := by
  let states := fun k => if k = 0 then Array.replicate 3 none else moState a bp ins T
  have h := runSchedule_of_scans (mungeOneDrawing a bp) ins T 1 states
    (by simp [mungeOneDrawing]) (by simp [states,mungeOneDrawing]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using mo_scan a bp ins T)
    (by simp [states,moState,mungeOneDrawing]) (by
      intro i hi
      change i < 3 at hi
      interval_cases i <;> simp [states,moState])
  simpa [states] using h

/-- Actual one-pass scheduler and collector of the bypass/reinterpret drawing. -/
theorem mungeOneDrawing_run (a : Arith) (bp : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (mungeOneDrawing a bp).run ins T = #[mungeOneRunStream a bp ins T] := by
  rw [run_eq_schedule,mo_schedule]
  simp [runCollect,mungeOneDrawing,moState,List.findIdx?_cons,List.range_succ]

/-- Every successful one-division initialization has the same bypass plus
reinterpret graph. All original validation and bookkeeping errors remain in
`hg`; no positivity or order normalization is silently imposed here. -/
theorem munge_one_success (p : MungeP) (hp : p.divisions = 1) (nl : Netlist MG)
 (hg : munge p = .ok nl) : nl = mungeOneDrawing p.arithTypeOut p.binPtOut := by
  simp only [munge,hp, show ¬((1:ℤ)<1) by omega,
    show (1:ℤ)<2 by omega, false_and, ite_false, ite_true] at hg
  dsimp only [bind, Except.bind, pure, Except.pure, throw] at hg
  split at hg
  · cases hg
  · split at hg
    · cases hg
    · split at hg
      · split at hg
        · cases hg
        · split at hg
          · cases hg
          · exact (Except.ok.inj hg).symm.trans (mungeOne_clean _ _)
      · cases hg

/-- Full streams of any successfully generated one-division instance. -/
theorem munge_one_run (p : MungeP) (hp : p.divisions = 1) (nl : Netlist MG)
    (hg : munge p = .ok nl) (ins : Array (Array (Option TV))) (T : ℕ) :
    nl.run ins T = #[mungeOneRunStream p.arithTypeOut p.binPtOut ins T] := by
  rw [munge_one_success p hp nl hg]
  exact mungeOneDrawing_run _ _ ins T

/-- Library semantics of any successful one-division initialization, retaining
all source validation behavior through the actual success equation. -/
theorem munge_one_sem_of_success (p : MungeP) (hp : p.divisions = 1) (nl : Netlist MG)
    (hg : munge p = .ok nl) (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (munge p) ins T = #[mungeOneRunStream p.arithTypeOut p.binPtOut ins T] := by
  rw [hg]
  exact munge_one_run p hp nl hg ins T

/-- Actual library semantics for the usual positive singleton mask. -/
theorem munge_one_sem (w : ℕ) (a : Arith) (bp : ℤ) (hw : 0 < w) (hbp : bp ≤ w)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (munge ⟨1,[(w:ℤ)],[0],a,bp⟩) ins T =
      #[mungeOneRunStream a bp ins T] := by
  rw [munge_one_eq w a bp hw hbp]
  exact mungeOneDrawing_run a bp ins T

/-- Pointwise semantics, including absent samples, without any raw-bit-fit or
input-width assumption. The configured width only validates the source mask. -/
theorem munge_one_sem_sample (w : ℕ) (a : Arith) (bp : ℤ) (hw : 0 < w) (hbp : bp ≤ w)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (munge ⟨1,[(w:ℤ)],[0],a,bp⟩) ins T)[0]?.bind (·[t]?)).getD none =
      ((ins[0]?.bind (·[t]?)).getD none).map (mungeOneValue a bp) := by
  rw [munge_one_sem w a bp hw hbp]
  simp [mungeOneRunStream,show t < T+1 by omega]

/-- Physical output of any successful one-division source mask, at the same
clock as its physical input. This is derived through the actual runner. -/
theorem munge_one_out (p : MungeP) (hp : p.divisions = 1) (nl : Netlist MG)
    (hg : munge p = .ok nl) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    nl.out inp fuel 1 t = (inp 1 t).map (mungeOneValue p.arithTypeOut p.binPtOut) := by
  rw [munge_one_success p hp nl hg]
  unfold Netlist.out
  dsimp only
  rw [mungeOneDrawing_run]
  simp [mungeOneDrawing,mungeOneRunStream]

end Casper.Blocks
