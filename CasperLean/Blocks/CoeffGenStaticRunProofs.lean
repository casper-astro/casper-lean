/- Exact two-scan runner for the generated singleton coeff_gen hierarchy. -/
import CasperLean.Blocks.CoeffGenStaticStructure
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

abbrev CoeffGenStaticStream := Array (Option TV)
abbrev CoeffGenStaticOutputs := Array CoeffGenStaticStream

def coeffGenStaticNone (T : ℕ) : CoeffGenStaticStream := Array.replicate (T+1) none

def coeffGenStaticInput (ins : Array CoeffGenStaticStream) (T k : ℕ) : CoeffGenStaticStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def coeffGenStaticConst (p : CoeffGenP) (k : ℤ) (imag : Bool)
    (ins : Array CoeffGenStaticStream) (T : ℕ) : CoeffGenStaticOutputs :=
  runBlockStreams ins T (if imag then coeffGenStaticImag p k else coeffGenStaticReal p k) []

def coeffGenStaticAt (outs : CoeffGenStaticOutputs) (T q : ℕ) : CoeffGenStaticStream :=
  outs[q]?.getD (coeffGenStaticNone T)

def coeffGenStaticPacked (p : CoeffGenP) (k : ℤ)
    (ins : Array CoeffGenStaticStream) (T : ℕ) : CoeffGenStaticOutputs :=
  runBlockStreams ins T coeffGenStaticPack
    [coeffGenStaticAt (coeffGenStaticConst p k false ins T) T 0,
     coeffGenStaticAt (coeffGenStaticConst p k true ins T) T 0]

/-- Physical output streams, including exact optional enable/misc passthroughs. -/
def coeffGenStaticRunStreams (p : CoeffGenP) (k : ℤ)
    (ins : Array CoeffGenStaticStream) (T : ℕ) : Array CoeffGenStaticStream :=
  let w := coeffGenStaticAt (coeffGenStaticPacked p k ins T) T 0
  if p.async then
    if p.misc then #[w,coeffGenStaticInput ins T 1,coeffGenStaticInput ins T 2]
    else #[w,coeffGenStaticInput ins T 1]
  else if p.misc then #[w,coeffGenStaticInput ins T 1] else #[w]

private def cgsState1 (p : CoeffGenP) (k : ℤ) (ins : Array CoeffGenStaticStream) (T : ℕ) : RunState :=
  let x := coeffGenStaticInput ins T 0
  let e := coeffGenStaticInput ins T 1
  let u := coeffGenStaticInput ins T 2
  let r := coeffGenStaticConst p k false ins T
  let i := coeffGenStaticConst p k true ins T
  if p.async then
    if p.misc then #[some #[x],none,none,some #[e],some #[e],some #[u],some #[u],some #[],some r,some i]
    else #[some #[x],none,none,some #[e],some #[e],some #[],some r,some i]
  else if p.misc then #[some #[x],none,none,some #[e],some #[e],some #[],some r,some i]
  else #[some #[x],none,none,some #[],some r,some i]

private def cgsState2 (p : CoeffGenP) (k : ℤ) (ins : Array CoeffGenStaticStream) (T : ℕ) : RunState :=
  let x := coeffGenStaticInput ins T 0
  let e := coeffGenStaticInput ins T 1
  let u := coeffGenStaticInput ins T 2
  let r := coeffGenStaticConst p k false ins T
  let i := coeffGenStaticConst p k true ins T
  let pk := coeffGenStaticPacked p k ins T
  let w := coeffGenStaticAt pk T 0
  if p.async then
    if p.misc then #[some #[x],some pk,some #[w],some #[e],some #[e],some #[u],some #[u],some #[],some r,some i]
    else #[some #[x],some pk,some #[w],some #[e],some #[e],some #[],some r,some i]
  else if p.misc then #[some #[x],some pk,some #[w],some #[e],some #[e],some #[],some r,some i]
  else #[some #[x],some pk,some #[w],some #[],some r,some i]

private theorem cgs_length (p : CoeffGenP) (k : ℤ) :
    (coeffGenStaticDrawing p k).blocks.length = 6+(if p.async then 2 else 0)+(if p.misc then 2 else 0) := by
  cases ha : p.async <;> cases hm : p.misc <;> simp [coeffGenStaticDrawing,ha,hm]

private theorem cgs_drivers (p : CoeffGenP) (k : ℤ) :
    runDrivers (coeffGenStaticDrawing p k) =
      if p.async then
        if p.misc then #[#[],#[some (8,1),some (9,1)],#[some (1,1)],#[],#[some (3,1)],#[],#[some (5,1)],#[some (0,1)],#[],#[]]
        else #[#[],#[some (6,1),some (7,1)],#[some (1,1)],#[],#[some (3,1)],#[some (0,1)],#[],#[]]
      else if p.misc then #[#[],#[some (6,1),some (7,1)],#[some (1,1)],#[],#[some (3,1)],#[some (0,1)],#[],#[]]
      else #[#[],#[some (4,1),some (5,1)],#[some (1,1)],#[some (0,1)],#[],#[]] := by
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [runDrivers,coeffGenStaticDrawing,ha,hm,coeffGenStaticPack,coeffGenStaticTerm,
      coeffGenStaticReal,coeffGenStaticImag,Netlist.driver,Prim.arity,List.findIdx?_cons,
      List.find?_cons,List.range_succ]

private def cgsPrims (p : CoeffGenP) (k : ℤ) : Array Prim :=
  if p.async then
    if p.misc then #[.inport 1,coeffGenStaticPack,.outport 1,.inport 2,.outport 2,
      .inport 3,.outport 3,coeffGenStaticTerm,coeffGenStaticReal p k,coeffGenStaticImag p k]
    else #[.inport 1,coeffGenStaticPack,.outport 1,.inport 2,.outport 2,
      coeffGenStaticTerm,coeffGenStaticReal p k,coeffGenStaticImag p k]
  else if p.misc then #[.inport 1,coeffGenStaticPack,.outport 1,.inport 2,.outport 2,
      coeffGenStaticTerm,coeffGenStaticReal p k,coeffGenStaticImag p k]
  else #[.inport 1,coeffGenStaticPack,.outport 1,coeffGenStaticTerm,coeffGenStaticReal p k,coeffGenStaticImag p k]

private theorem cgs_prim (p : CoeffGenP) (k : ℤ) (j : ℕ) :
    runPrim (coeffGenStaticDrawing p k) j = (cgsPrims p k)[j]?.getD (.inport 0) := by
  cases ha : p.async <;> cases hm : p.misc <;> simp [runPrim,coeffGenStaticDrawing,cgsPrims,ha,hm]

private theorem cgs_scan0 (p : CoeffGenP) (k : ℤ) (ins : Array CoeffGenStaticStream) (T : ℕ) :
    runScan (coeffGenStaticDrawing p k) ins T
      (Array.replicate (coeffGenStaticDrawing p k).blocks.length none) = (cgsState1 p k ins T,true) := by
  have h0 : runBlockStreams ins T (.inport 1) [] = #[coeffGenStaticInput ins T 0] := rfl
  have h1 : runBlockStreams ins T (.inport 2) [] = #[coeffGenStaticInput ins T 1] := rfl
  have h2 : runBlockStreams ins T (.inport 3) [] = #[coeffGenStaticInput ins T 2] := rfl
  have hr : runBlockStreams ins T (coeffGenStaticReal p k) [] = coeffGenStaticConst p k false ins T := rfl
  have hi : runBlockStreams ins T (coeffGenStaticImag p k) [] = coeffGenStaticConst p k true ins T := rfl
  have hterm (x : CoeffGenStaticStream) : runBlockStreams ins T coeffGenStaticTerm [x] = #[] := by simp [coeffGenStaticTerm,runBlockStreams]
  have hout (n : ℕ) (x : CoeffGenStaticStream) : runBlockStreams ins T (.outport n) [x] = #[x] := rfl
  rw [runScan_eq_foldl,cgs_length]
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [ha,hm,runStep,runInputs,cgs_prim,cgsPrims,cgs_drivers,Prim.arity,
      coeffGenStaticPack,coeffGenStaticTerm,coeffGenStaticReal,coeffGenStaticImag,
      h0,h1,h2,hout,cgsState1,List.range_succ,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      show (Array.replicate 6 none : RunState) = #[none,none,none,none,none,none] from rfl,
      show (Array.replicate 8 none : RunState) = #[none,none,none,none,none,none,none,none] from rfl,
      show (Array.replicate 10 none : RunState) = #[none,none,none,none,none,none,none,none,none,none] from rfl]
  all_goals
    constructor
    · exact hterm _
    · constructor
      · exact hr
      · exact hi

private theorem cgs_scan1 (p : CoeffGenP) (k : ℤ) (ins : Array CoeffGenStaticStream) (T : ℕ) :
    runScan (coeffGenStaticDrawing p k) ins T (cgsState1 p k ins T) = (cgsState2 p k ins T,true) := by
  have hp : runBlockStreams ins T coeffGenStaticPack
      [coeffGenStaticAt (coeffGenStaticConst p k false ins T) T 0,
       coeffGenStaticAt (coeffGenStaticConst p k true ins T) T 0] = coeffGenStaticPacked p k ins T := rfl
  rw [runScan_eq_foldl,cgs_length]
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [ha,hm,runStep,runInputs,cgs_prim,cgsPrims,cgs_drivers,Prim.arity,
      coeffGenStaticPack,coeffGenStaticTerm,coeffGenStaticReal,coeffGenStaticImag,
      cgsState1,cgsState2,coeffGenStaticAt,List.range_succ,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  all_goals
    have hp' := hp
    dsimp only [coeffGenStaticPack,coeffGenStaticAt,coeffGenStaticNone] at hp'
    constructor
    · exact hp'
    · rw [hp']
      rfl

private theorem cgs_schedule (p : CoeffGenP) (k : ℤ) (ins : Array CoeffGenStaticStream) (T : ℕ) :
    runSchedule (coeffGenStaticDrawing p k) ins T = cgsState2 p k ins T := by
  let states : ℕ → RunState := fun i =>
    if i = 0 then Array.replicate (coeffGenStaticDrawing p k).blocks.length none
    else if i = 1 then cgsState1 p k ins T else cgsState2 p k ins T
  have h := runSchedule_of_scans (coeffGenStaticDrawing p k) ins T 2 states (by omega)
    (by simp [states])
    (by
      intro i hi
      interval_cases i
      · simpa [states] using cgs_scan0 p k ins T
      · simpa [states] using cgs_scan1 p k ins T)
    (by cases ha : p.async <;> cases hm : p.misc <;> simp [states,cgsState2,cgs_length,ha,hm])
    (by
      intro i hi
      have hi10 : i < 10 := by rw [cgs_length] at hi; split at hi <;> split at hi <;> omega
      interval_cases i <;> cases ha : p.async <;> cases hm : p.misc <;>
        simp_all [states,cgsState2,cgs_length])
  simpa [states] using h

/-- Exact output streams of the actual singleton-coefficient generated graph.
    Inputs may be absent or vary in type; constants are generated each cycle. -/
theorem coeffGenStaticDrawing_run (p : CoeffGenP) (k : ℤ)
    (ins : Array CoeffGenStaticStream) (T : ℕ) :
    (coeffGenStaticDrawing p k).run ins T = coeffGenStaticRunStreams p k ins T := by
  rw [run_eq_schedule,cgs_schedule]
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [runCollect,coeffGenStaticDrawing,cgsState2,coeffGenStaticRunStreams,
      ha,hm,coeffGenStaticPack,coeffGenStaticTerm,coeffGenStaticReal,coeffGenStaticImag,
      List.range_succ,List.findIdx?_cons,coeffGenStaticAt,coeffGenStaticNone]

/-- Exact generated semantics, with the coefficient expression left unchanged. -/
theorem coeffGenStatic_sem (p : CoeffGenP) (k : ℤ)
    (hfft : 0 < p.FFTSize) (hk : p.coeffs = [k])
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (fuel T : ℕ) (ins : Array CoeffGenStaticStream) :
    Netlist.sem fuel (coeffGen p override) ins T = coeffGenStaticRunStreams p k ins T := by
  rw [coeffGenStatic_generate p k hfft hk override]
  exact coeffGenStaticDrawing_run p k ins T

end Casper.Blocks
