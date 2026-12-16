/- Original two-scan general twiddle scheduler, preserving optional streams. -/
import CasperLean.Blocks.TwiddleGeneralGenerator
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

abbrev TGStream := Array (Option TV)
abbrev TGOutputs := Array TGStream

/-- Parameters of the original enclosing graph, including its child implementations. -/
structure TwiddleGeneralRunContext where
  p : TwiddleP
  quant : ℤ
  overflow : ℤ
  coeff : Array TGStream → ℕ → Array TGStream
  mult : Array TGStream → ℕ → Array TGStream
  convert : Array TGStream → ℕ → Array TGStream

def TwiddleGeneralRunContext.graph (c : TwiddleGeneralRunContext) : Netlist TW :=
  twiddleGeneralRaw c.p c.quant c.overflow c.coeff c.mult c.convert

def tgNone (T : ℕ) : TGStream := Array.replicate (T+1) none

def tgInput (ins : Array TGStream) (T k : ℕ) : TGStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def tgAt (outs : TGOutputs) (T q : ℕ) : TGStream := outs[q]?.getD (tgNone T)

def tgCreatePrim (c : TwiddleGeneralRunContext) : Prim :=
  runPrim c.graph (if c.p.async then 8 else 6)
def tgCoeffPrim (c : TwiddleGeneralRunContext) : Prim :=
  runPrim c.graph (if c.p.async then 9 else 7)
def tgTermPrim (c : TwiddleGeneralRunContext) : Prim := runPrim c.graph 10
def tgExpandPrim (c : TwiddleGeneralRunContext) : Prim :=
  runPrim c.graph (if c.p.async then 11 else 8)
def tgMultPrim (c : TwiddleGeneralRunContext) : Prim :=
  runPrim c.graph (if c.p.async then 12 else 9)
def tgConvertPrim (c : TwiddleGeneralRunContext) : Prim :=
  runPrim c.graph (if c.p.async then 13 else 10)
def tgExpand1Prim (c : TwiddleGeneralRunContext) : Prim :=
  runPrim c.graph (if c.p.async then 14 else 11)

def tgCreate (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : TGOutputs :=
  runBlockStreams ins T (tgCreatePrim c)
    ([tgInput ins T 1,tgInput ins T 2,tgInput ins T 0] ++
      if c.p.async then [tgInput ins T 3] else [])

def tgCoeff (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : TGOutputs :=
  runBlockStreams ins T (tgCoeffPrim c)
    (if c.p.async then [tgInput ins T 2,tgInput ins T 3,tgAt (tgCreate c ins T) T 0]
     else [tgInput ins T 2,tgAt (tgCreate c ins T) T 0])

def tgTerm (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : TGOutputs :=
  runBlockStreams ins T (tgTermPrim c) [tgAt (tgCoeff c ins T) T 1]

def tgExpand (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : TGOutputs :=
  runBlockStreams ins T (tgExpandPrim c) [tgAt (tgCoeff c ins T) T (if c.p.async then 2 else 1)]

def tgMult (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : TGOutputs :=
  runBlockStreams ins T (tgMultPrim c)
    [tgAt (tgCoeff c ins T) T 0,tgAt (tgExpand c ins T) T 0,tgAt (tgExpand c ins T) T 1]

def tgConvert (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : TGOutputs :=
  runBlockStreams ins T (tgConvertPrim c)
    [tgAt (tgMult c ins T) T 0,tgAt (tgMult c ins T) T 1]

def tgExpand1 (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : TGOutputs :=
  runBlockStreams ins T (tgExpand1Prim c) [tgAt (tgConvert c ins T) T 1]

/-- Exact physical outputs, in ao, bwo, sync and optional dvalid order. -/
def twiddleGeneralRunStreams (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : Array TGStream :=
  if c.p.async then #[tgAt (tgExpand1 c ins T) T 1,tgAt (tgConvert c ins T) T 0,
    tgAt (tgExpand1 c ins T) T 0,tgAt (tgExpand1 c ins T) T 2]
  else #[tgAt (tgExpand1 c ins T) T 1,tgAt (tgConvert c ins T) T 0,
    tgAt (tgExpand1 c ins T) T 0]

private def tgState1 (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : RunState :=
  let s := tgInput ins T 2
  let a := tgInput ins T 0
  let b := tgInput ins T 1
  let en := tgInput ins T 3
  let cr := tgCreate c ins T
  let cf := tgCoeff c ins T
  let ex := tgExpand c ins T
  let mul := tgMult c ins T
  let cv := tgConvert c ins T
  let ex1 := tgExpand1 c ins T
  if c.p.async then #[some #[s],none,some #[a],none,some #[b],none,some #[en],none,
    some cr,some cf,some (tgTerm c ins T),some ex,some mul,some cv,some ex1]
  else #[some #[s],none,some #[a],none,some #[b],none,some cr,some cf,some ex,some mul,some cv,some ex1]

private def tgState2 (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : RunState :=
  let s := tgInput ins T 2
  let a := tgInput ins T 0
  let b := tgInput ins T 1
  let en := tgInput ins T 3
  let cr := tgCreate c ins T
  let cf := tgCoeff c ins T
  let ex := tgExpand c ins T
  let mul := tgMult c ins T
  let cv := tgConvert c ins T
  let ex1 := tgExpand1 c ins T
  if c.p.async then #[some #[s],some #[tgAt ex1 T 0],some #[a],some #[tgAt ex1 T 1],
    some #[b],some #[tgAt cv T 0],some #[en],some #[tgAt ex1 T 2],
    some cr,some cf,some (tgTerm c ins T),some ex,some mul,some cv,some ex1]
  else #[some #[s],some #[tgAt ex1 T 0],some #[a],some #[tgAt ex1 T 1],
    some #[b],some #[tgAt cv T 0],some cr,some cf,some ex,some mul,some cv,some ex1]

private theorem tg_length (c : TwiddleGeneralRunContext) :
    c.graph.blocks.length = if c.p.async then 15 else 12 := by
  cases ha : c.p.async <;> simp [TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha]

private theorem tg_drivers (c : TwiddleGeneralRunContext) :
    runDrivers c.graph = if c.p.async then
      #[#[],#[some (14,1)],#[],#[some (14,2)],#[],#[some (13,1)],#[],#[some (14,3)],
        #[some (4,1),some (0,1),some (2,1),some (6,1)],#[some (0,1),some (6,1),some (8,1)],
        #[some (9,2)],#[some (9,3)],#[some (9,1),some (11,1),some (11,2)],
        #[some (12,1),some (12,2)],#[some (13,2)]]
      else #[#[],#[some (11,1)],#[],#[some (11,2)],#[],#[some (10,1)],
        #[some (4,1),some (0,1),some (2,1)],#[some (0,1),some (6,1)],
        #[some (7,2)],#[some (7,1),some (8,1),some (8,2)],
        #[some (9,1),some (9,2)],#[some (10,2)]] := by
  cases ha : c.p.async <;>
    simp [runDrivers,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,
      Netlist.driver,Prim.arity,List.findIdx?_cons,List.find?_cons,List.range_succ]


private def tgPrims (c : TwiddleGeneralRunContext) : Array Prim :=
  if c.p.async then #[.inport 3,.outport 3,.inport 1,.outport 1,.inport 2,.outport 2,
    .inport 4,.outport 4,tgCreatePrim c,tgCoeffPrim c,tgTermPrim c,tgExpandPrim c,
    tgMultPrim c,tgConvertPrim c,tgExpand1Prim c]
  else #[.inport 3,.outport 3,.inport 1,.outport 1,.inport 2,.outport 2,
    tgCreatePrim c,tgCoeffPrim c,tgExpandPrim c,tgMultPrim c,tgConvertPrim c,tgExpand1Prim c]

private theorem tg_prim (c : TwiddleGeneralRunContext) (i : ℕ) :
    runPrim c.graph i = (tgPrims c)[i]?.getD (.inport 0) := by
  cases ha : c.p.async <;>
    simp [runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,tgPrims,
      tgCreatePrim,tgCoeffPrim,tgTermPrim,tgExpandPrim,tgMultPrim,tgConvertPrim,tgExpand1Prim]


private theorem tg_in_arity (k : ℕ) : (Prim.inport k).arity = 0 := rfl
private theorem tg_out_arity (k : ℕ) : (Prim.outport k).arity = 1 := rfl
private theorem tg_create_arity (c : TwiddleGeneralRunContext) :
    (tgCreatePrim c).arity = if c.p.async then 4 else 3 := by
  cases ha : c.p.async <;> simp [tgCreatePrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,Prim.arity]
private theorem tg_coeff_arity (c : TwiddleGeneralRunContext) :
    (tgCoeffPrim c).arity = if c.p.async then 3 else 2 := by
  cases ha : c.p.async <;> simp [tgCoeffPrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,Prim.arity]
private theorem tg_term_arity (c : TwiddleGeneralRunContext) (ha : c.p.async = true) :
    (tgTermPrim c).arity = 1 := by
  simp [tgTermPrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,Prim.arity]
private theorem tg_expand_arity (c : TwiddleGeneralRunContext) : (tgExpandPrim c).arity = 1 := by
  cases ha : c.p.async <;> simp [tgExpandPrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,Prim.arity]
private theorem tg_mult_arity (c : TwiddleGeneralRunContext) : (tgMultPrim c).arity = 3 := by
  cases ha : c.p.async <;> simp [tgMultPrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,Prim.arity]
private theorem tg_convert_arity (c : TwiddleGeneralRunContext) : (tgConvertPrim c).arity = 2 := by
  cases ha : c.p.async <;> simp [tgConvertPrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,Prim.arity]
private theorem tg_expand1_arity (c : TwiddleGeneralRunContext) : (tgExpand1Prim c).arity = 1 := by
  cases ha : c.p.async <;> simp [tgExpand1Prim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha,Prim.arity]

private theorem tg_scan0 (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) :
    runScan c.graph ins T (Array.replicate c.graph.blocks.length none) = (tgState1 c ins T,true) := by
  have hi0 : runBlockStreams ins T (.inport 1) [] = #[tgInput ins T 0] := rfl
  have hi1 : runBlockStreams ins T (.inport 2) [] = #[tgInput ins T 1] := rfl
  have hi2 : runBlockStreams ins T (.inport 3) [] = #[tgInput ins T 2] := rfl
  have hi3 : runBlockStreams ins T (.inport 4) [] = #[tgInput ins T 3] := rfl
  rw [runScan_eq_foldl,tg_length]
  cases ha : c.p.async <;>
    simp [ha,runStep,runInputs,tg_prim,tgPrims,tg_drivers,
      tg_in_arity,tg_out_arity,tg_create_arity,tg_coeff_arity,tg_term_arity,tg_expand_arity,tg_mult_arity,
      tg_convert_arity,tg_expand1_arity,hi0,hi1,hi2,hi3,tgState1,
      tgCreate,tgCoeff,tgTerm,tgExpand,tgMult,tgConvert,tgExpand1,tgAt,tgNone,List.range_succ,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      show (Array.replicate 12 none : RunState) = #[none,none,none,none,none,none,none,none,none,none,none,none] from rfl,
      show (Array.replicate 15 none : RunState) = #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none] from rfl]


private theorem tg_scan1 (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) :
    runScan c.graph ins T (tgState1 c ins T) = (tgState2 c ins T,true) := by
  have hout (k : ℕ) (x : TGStream) : runBlockStreams ins T (.outport k) [x] = #[x] := rfl
  rw [runScan_eq_foldl,tg_length]
  cases ha : c.p.async <;>
    simp [ha,runStep,runInputs,tg_prim,tgPrims,tg_drivers,tg_out_arity,
      tgState1,tgState2,tgAt,tgNone,hout,List.range_succ,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem tg_schedule (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) :
    runSchedule c.graph ins T = tgState2 c ins T := by
  let states : ℕ → RunState := fun i =>
    if i = 0 then Array.replicate c.graph.blocks.length none
    else if i = 1 then tgState1 c ins T else tgState2 c ins T
  have h := runSchedule_of_scans c.graph ins T 2 states (by omega)
    (by simp [states])
    (by
      intro i hi
      interval_cases i
      · simpa [states] using tg_scan0 c ins T
      · simpa [states] using tg_scan1 c ins T)
    (by cases ha : c.p.async <;> simp [states,tgState2,tg_length,ha])
    (by
      intro i hi
      have hi15 : i < 15 := by rw [tg_length] at hi; split at hi <;> omega
      interval_cases i <;> cases ha : c.p.async <;> simp_all [states,tgState2,tg_length])
  simpa [states] using h

/-- Exact parent runner, including missing samples and changing metadata. Each
library node invokes the semantics actually stored in this generated graph. -/
theorem twiddleGeneralRaw_run (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) :
    c.graph.run ins T = twiddleGeneralRunStreams c ins T := by
  rw [run_eq_schedule,tg_schedule]
  cases ha : c.p.async <;>
    simp [runCollect,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,tgState2,
      twiddleGeneralRunStreams,ha,List.range_succ,List.findIdx?_cons,tgAt,tgNone]


/-- Context assembled exclusively from the actual proved child runners. -/
def twiddleGeneralStaticContext (p : TwiddleP) (k : ℤ) (q : BusConvertQuant) (o : Ovf) :
    TwiddleGeneralRunContext where
  p := p
  quant := q.code
  overflow := twiddleGeneralOverflowValue o
  coeff := fun ins T => coeffGenStaticRunStreams (twiddleGeneralCoeffParams p) k ins T
  mult := fun ins T => busMultTwiddleRunStreams (twiddleGeneralMultCfg p)
    (twiddleGeneralMultLatency p) true (twiddleGeneralMultImpl p) ins T
  convert := fun ins T => busConvertRunStreams
    (busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
      (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o)
    p.convLatency true ins T

/-- Actual parent semantics for the source's singleton coefficient branch.
The optional input streams and their type tags can vary arbitrarily. -/
theorem twiddleGeneralStatic_sem (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array TGStream → ℕ → Array TGStream))
    (fuel T : ℕ) (ins : Array TGStream) :
    Netlist.sem fuel (twiddleGeneral p override) ins T =
      twiddleGeneralRunStreams (twiddleGeneralStaticContext p k q o) ins T := by
  rw [twiddleGeneralStatic_generate p k hn hf hi hc hbp hfan hfloat hk q o hq ho override]
  exact twiddleGeneralRaw_run (twiddleGeneralStaticContext p k q o) ins T

/-- The exact library binding used by an enclosing FFT block. -/
theorem twiddleGeneralStatic_subSem (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array TGStream → ℕ → Array TGStream)) :
    subSem (twiddleGeneral p override) =
      .ok (fun ins T => twiddleGeneralRunStreams (twiddleGeneralStaticContext p k q o) ins T) := by
  rw [twiddleGeneralStatic_generate p k hn hf hi hc hbp hfan hfloat hk q o hq ho override]
  change Except.ok (fun ins T => (twiddleGeneralStaticContext p k q o).graph.run ins T) = _
  congr 1
  funext ins T
  exact twiddleGeneralRaw_run (twiddleGeneralStaticContext p k q o) ins T

end Casper.Blocks
