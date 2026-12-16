/- Actual generated synchronous behavioral `cmult` drawing. -/
import CasperLean.Blocks.Cmult
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Core.ArithmeticProofs
import CasperLean.Core.LibraryLemmas
import CasperLean.Core.ComplexBits
import CasperLean.Blocks.FFTPlumbingRunProofs

namespace Casper.Blocks

open Casper.HW Casper.Fixed

/-- Parameters for the fixed-point, synchronous behavioral, zero-latency case. -/
structure CmultSyncCfg where
  wa : ℕ
  wb : ℕ
  wo : ℕ
  bpa : ℤ
  bpb : ℤ
  bpo : ℤ
  q : Quant
  o : Ovf
  conj : Bool

def cmultSyncP (c : CmultSyncCfg) : CmultP :=
  { nBitsA := c.wa, binPtA := c.bpa, nBitsB := c.wb, binPtB := c.bpb,
    nBitsAb := c.wo, binPtAb := c.bpo, quantization := c.q, overflow := c.o,
    multLatency := 0, addLatency := 0, convLatency := 0, inLatency := 0, pipelineLatency := 0,
    conjugated := c.conj }

private def cmultName : CM → String
  | .a => "a" | .b => "b" | .aRep => "a_replicate" | .bRep => "b_replicate"
  | .aExp => "a_expand" | .bExp => "b_expand" | .rere => "rere" | .imim => "imim"
  | .imre => "imre" | .reim => "reim" | .pipe k => s!"pipeline{k}" | .addRe => "addsub_re"
  | .addIm => "addsub_im" | .convRe => "convert_re" | .convIm => "convert_im"
  | .riToC => "ri_to_c" | .ab => "ab" | .en => "en" | .enRep k => s!"en_replicate{k}"
  | .enExp k => s!"en_expand{k}" | .den => "den" | .dvalid => "dvalid"

private def cmultRep : Prim := .lib "casper_library_bus/bus_replicate"
    [("replication", toString (2 : ℕ)), ("csp_latency", toString (0 : ℕ)), ("misc", "off")] 1 1
    (Netlist.sem 64 (busReplicate ⟨2, 0, false, false⟩))

private def cmultExp (w : ℕ) (bp : ℤ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", "4"),
     ("outputWidth", mat2str (List.replicate 4 (w : ℤ))),
     ("outputBinaryPt", mat2str (List.replicate 4 bp)),
     ("outputArithmeticType", mat2str (List.replicate 4 1))] 1 4
    (Netlist.sem 64 (busExpand ⟨true, 4, List.replicate 4 (w : ℤ),
      List.replicate 4 bp, List.replicate 4 1⟩))

private def cmultPack : Prim := .lib "casper_library_misc/ri_to_c" [] 2 1
  (Netlist.sem 64 (pure riToC : Except String _))

/-- Explicit non-cleaned drawing in the zero-latency synchronous behavioral branch. -/
def cmultSyncRaw (c : CmultSyncCfg) : Netlist CM :=
  let mult : Prim := .mult 0 true false
  let conv : Prim := .xconvert .signed c.wo c.bpo c.q c.o 0
  Netlist.mk [(.a, .inport 1), (.b, .inport 2), (.aRep, cmultRep), (.bRep, cmultRep),
    (.aExp, cmultExp c.wa c.bpa), (.bExp, cmultExp c.wb c.bpb),
    (.rere, mult), (.imim, mult), (.imre, mult), (.reim, mult),
    (.addRe, .addFull (!c.conj) 0), (.addIm, .addFull c.conj 0),
    (.convRe, conv), (.convIm, conv), (.riToC, cmultPack), (.ab, .outport 1)]
    [⟨.a, 1, .aRep, 1⟩, ⟨.b, 1, .bRep, 1⟩, ⟨.aRep, 1, .aExp, 1⟩, ⟨.bRep, 1, .bExp, 1⟩,
     ⟨.aExp, 1, .rere, 1⟩, ⟨.bExp, 1, .rere, 2⟩, ⟨.aExp, 2, .imim, 1⟩, ⟨.bExp, 2, .imim, 2⟩,
     ⟨.aExp, 4, .imre, 1⟩, ⟨.bExp, 3, .imre, 2⟩, ⟨.aExp, 3, .reim, 1⟩, ⟨.bExp, 4, .reim, 2⟩,
     ⟨.rere, 1, .addRe, 1⟩, ⟨.imim, 1, .addRe, 2⟩, ⟨.imre, 1, .addIm, 1⟩,
     ⟨.reim, 1, .addIm, 2⟩, ⟨.addRe, 1, .convRe, 1⟩, ⟨.addIm, 1, .convIm, 1⟩,
     ⟨.convRe, 1, .riToC, 1⟩, ⟨.convIm, 1, .riToC, 2⟩, ⟨.riToC, 1, .ab, 1⟩]
    cmultName

/-- Generator output after its normal `clean_blocks` pass. -/
def cmultSyncDrawing (c : CmultSyncCfg) : Netlist CM := (cmultSyncRaw c).clean

theorem cmult_sync_eq (c : CmultSyncCfg) (ha : 0 < c.wa) (hb : 0 < c.wb)
    (hba : c.bpa ≤ c.wa) (hbb : c.bpb ≤ c.wb) (hbo : c.bpo ≤ c.wo) :
    cmult (cmultSyncP c) = .ok (cmultSyncDrawing c) := by
  have ha' : c.wa ≠ 0 := by omega
  have hb' : c.wb ≠ 0 := by omega
  simp [cmult, cmultSyncP, cmultSyncDrawing, cmultSyncRaw, cmultRep, cmultExp,
    cmultPack, ha', hb', not_lt.mpr hba, not_lt.mpr hbb, not_lt.mpr hbo]
  rfl

/-- Every block in this static drawing is connected and survives `clean_blocks`. -/
theorem cmultSync_clean (c : CmultSyncCfg) : cmultSyncDrawing c = cmultSyncRaw c := by
  unfold cmultSyncDrawing
  apply Netlist.clean_eq_self
  · intro blk p hb j hj
    simp only [cmultSyncRaw, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h
    all_goals simp only [cmultRep, cmultExp, cmultPack, Prim.arity] at hj
    all_goals have hj2 : j < 2 := by omega
    all_goals interval_cases j <;> simp [cmultSyncRaw, Netlist.driver] at *
  · intro blk p hb
    simp only [cmultSyncRaw, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h <;> simp [cmultSyncRaw]

private theorem cm_prim_a (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .a = some (.inport 1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_b (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .b = some (.inport 2) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_aRep (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .aRep = some (cmultRep) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_bRep (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .bRep = some (cmultRep) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_aExp (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .aExp = some (cmultExp c.wa c.bpa) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_bExp (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .bExp = some (cmultExp c.wb c.bpb) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_rere (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .rere = some (.mult 0 true false) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_imim (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .imim = some (.mult 0 true false) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_imre (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .imre = some (.mult 0 true false) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_reim (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .reim = some (.mult 0 true false) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_addRe (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .addRe = some (.addFull (!c.conj) 0) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_addIm (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .addIm = some (.addFull c.conj 0) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_convRe (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .convRe = some (.xconvert .signed c.wo c.bpo c.q c.o 0) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_convIm (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .convIm = some (.xconvert .signed c.wo c.bpo c.q c.o 0) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_riToC (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .riToC = some (cmultPack) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_prim_ab (c : CmultSyncCfg) :
    (cmultSyncDrawing c).prim .ab = some (.outport 1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.prim]

private theorem cm_driver_aRep1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .aRep 1 = some (.a,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_bRep1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .bRep 1 = some (.b,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_aExp1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .aExp 1 = some (.aRep,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_bExp1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .bExp 1 = some (.bRep,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_rere1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .rere 1 = some (.aExp,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_rere2 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .rere 2 = some (.bExp,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_imim1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .imim 1 = some (.aExp,2) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_imim2 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .imim 2 = some (.bExp,2) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_imre1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .imre 1 = some (.aExp,4) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_imre2 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .imre 2 = some (.bExp,3) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_reim1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .reim 1 = some (.aExp,3) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_reim2 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .reim 2 = some (.bExp,4) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_addRe1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .addRe 1 = some (.rere,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_addRe2 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .addRe 2 = some (.imim,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_addIm1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .addIm 1 = some (.imre,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_addIm2 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .addIm 2 = some (.reim,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_convRe1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .convRe 1 = some (.addRe,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_convIm1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .convIm 1 = some (.addIm,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_riToC1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .riToC 1 = some (.convRe,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_riToC2 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .riToC 2 = some (.convIm,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_driver_ab1 (c : CmultSyncCfg) :
    (cmultSyncDrawing c).driver .ab 1 = some (.riToC,1) := by
  simp [cmultSync_clean, cmultSyncRaw, Netlist.driver]

private theorem cm_eval_mult (c : CmultSyncCfg) (inp : ℕ → ℕ → Option TV)
    (blk s₁ s₂ : CM) (q₁ q₂ f t : ℕ) (x y : TV)
    (hp : (cmultSyncDrawing c).prim blk = some (.mult 0 true false))
    (hd₁ : (cmultSyncDrawing c).driver blk 1 = some (s₁,q₁))
    (hd₂ : (cmultSyncDrawing c).driver blk 2 = some (s₂,q₂))
    (hx : (cmultSyncDrawing c).eval inp f t s₁ q₁ = some x)
    (hy : (cmultSyncDrawing c).eval inp f t s₂ q₂ = some y)
    (hfx : SignedFitted x) (hfy : SignedFitted y) :
    ∃ z : TV, (cmultSyncDrawing c).eval inp (f+1) t blk 1 = some z ∧
      z.ty.w = x.ty.w + y.ty.w ∧ z.ty.bp = x.ty.bp + y.ty.bp ∧
      SignedFitted z ∧ z.val = x.val * y.val := by
  obtain ⟨z, he, hw, hbp, hfit, hval⟩ := evalComb_mult_signed x y hfx hfy 0 true false
  refine ⟨z, ?_, hw, hbp, hfit, hval⟩
  rw [(cmultSyncDrawing c).eval_binary0 inp hp hd₁ hd₂ rfl rfl rfl rfl
    (by intro n h; cases h), hx, hy]
  exact he

private theorem cm_eval_add (c : CmultSyncCfg) (inp : ℕ → ℕ → Option TV)
    (blk s₁ s₂ : CM) (f t : ℕ) (x y : TV) (sub : Bool)
    (hp : (cmultSyncDrawing c).prim blk = some (.addFull sub 0))
    (hd₁ : (cmultSyncDrawing c).driver blk 1 = some (s₁,1))
    (hd₂ : (cmultSyncDrawing c).driver blk 2 = some (s₂,1))
    (hx : (cmultSyncDrawing c).eval inp f t s₁ 1 = some x)
    (hy : (cmultSyncDrawing c).eval inp f t s₂ 1 = some y)
    (hfx : SignedFitted x) (hfy : SignedFitted y) (hbp : x.ty.bp = y.ty.bp) :
    ∃ z : TV, (cmultSyncDrawing c).eval inp (f+1) t blk 1 = some z ∧
      z.ty.w = max x.ty.w y.ty.w + 1 ∧ z.ty.bp = x.ty.bp ∧ SignedFitted z ∧
      z.val = (if sub then x.val - y.val else x.val + y.val) := by
  obtain ⟨z, he, hw, hbpz, hfit, hval⟩ := evalComb_addFull_signed x y hfx hfy hbp sub 0
  refine ⟨z, ?_, hw, hbpz, hfit, hval⟩
  rw [(cmultSyncDrawing c).eval_binary0 inp hp hd₁ hd₂ rfl rfl rfl rfl
    (by intro n h; cases h), hx, hy]
  exact he

private theorem cm_eval_convert (c : CmultSyncCfg) (inp : ℕ → ℕ → Option TV)
    (blk s : CM) (f t : ℕ) (x : TV)
    (hp : (cmultSyncDrawing c).prim blk = some (.xconvert .signed c.wo c.bpo c.q c.o 0))
    (hd : (cmultSyncDrawing c).driver blk 1 = some (s,1))
    (hx : (cmultSyncDrawing c).eval inp f t s 1 = some x) :
    (cmultSyncDrawing c).eval inp (f+1) t blk 1 =
      some ⟨{w := c.wo, arith := .signed, bp := c.bpo},
        toBits c.wo (fit c.o true c.wo (requant c.q x.val x.ty.bp c.bpo))⟩ := by
  rw [(cmultSyncDrawing c).eval_unary0 inp hp hd rfl rfl rfl rfl
    (by intro n h; cases h), hx]
  rfl

/-- A signed fixed-point component with raw fitted bits. -/
def cmLane (w : ℕ) (bp : ℤ) (bits : ℕ) : TV := ⟨{w := w, arith := .signed, bp := bp}, bits⟩

private theorem cmLane_fit (w bits : ℕ) (bp : ℤ) (hw : 0 < w) (h : bits < 2^w) :
    SignedFitted (cmLane w bp bits) := by
  exact ⟨hw, rfl, rfl, h⟩

/-- The two's-complement value of a lane. -/
def cmVal (w bits : ℕ) : ℤ := ofBits true w bits

private theorem cmLane_val (w bits : ℕ) (bp : ℤ) : (cmLane w bp bits).val = cmVal w bits := rfl

/-- One output component of the specified complex multiplication. -/
def cmWord (c : CmultSyncCfg) (z : ℤ) : ℕ :=
  toBits c.wo (fit c.o true c.wo (requant c.q z (c.bpa+c.bpb) c.bpo))

/-- Real result before output quantization. -/
def cmReal (c : CmultSyncCfg) (ar ai br bi : ℕ) : ℤ :=
  if !c.conj then cmVal c.wa ar * cmVal c.wb br - cmVal c.wa ai * cmVal c.wb bi
  else cmVal c.wa ar * cmVal c.wb br + cmVal c.wa ai * cmVal c.wb bi

/-- Imaginary result before output quantization. -/
def cmImag (c : CmultSyncCfg) (ar ai br bi : ℕ) : ℤ :=
  if c.conj then cmVal c.wa ai * cmVal c.wb br - cmVal c.wa ar * cmVal c.wb bi
  else cmVal c.wa ai * cmVal c.wb br + cmVal c.wa ar * cmVal c.wb bi

/-- Packed real-then-imaginary output. -/
def cmOutput (c : CmultSyncCfg) (ar ai br bi : ℕ) : TV :=
  ⟨{w := c.wo+c.wo}, cmWord c (cmReal c ar ai br bi) * 2^c.wo +
    cmWord c (cmImag c ar ai br bi)⟩

private theorem cm_from_lanes (c : CmultSyncCfg) (inp : ℕ → ℕ → Option TV)
    (g t ar ai br bi : ℕ) (hwa : 0 < c.wa) (hwb : 0 < c.wb)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa) (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb)
    (ha1 : (cmultSyncDrawing c).eval inp (g+3) t .aExp 1 = some (cmLane c.wa c.bpa ar))
    (ha2 : (cmultSyncDrawing c).eval inp (g+3) t .aExp 2 = some (cmLane c.wa c.bpa ai))
    (ha3 : (cmultSyncDrawing c).eval inp (g+3) t .aExp 3 = some (cmLane c.wa c.bpa ar))
    (ha4 : (cmultSyncDrawing c).eval inp (g+3) t .aExp 4 = some (cmLane c.wa c.bpa ai))
    (hb1 : (cmultSyncDrawing c).eval inp (g+3) t .bExp 1 = some (cmLane c.wb c.bpb br))
    (hb2 : (cmultSyncDrawing c).eval inp (g+3) t .bExp 2 = some (cmLane c.wb c.bpb bi))
    (hb3 : (cmultSyncDrawing c).eval inp (g+3) t .bExp 3 = some (cmLane c.wb c.bpb br))
    (hb4 : (cmultSyncDrawing c).eval inp (g+3) t .bExp 4 = some (cmLane c.wb c.bpb bi)) :
    (cmultSyncDrawing c).eval inp (g+8) t .ab 1 = some (cmOutput c ar ai br bi) := by
  obtain ⟨rr, herr, hwrr, hprr, hfrr, hvrr⟩ :=
    cm_eval_mult c inp .rere .aExp .bExp 1 1 (g+3) t _ _ (cm_prim_rere c)
      (cm_driver_rere1 c) (cm_driver_rere2 c) ha1 hb1
      (cmLane_fit c.wa ar c.bpa hwa har) (cmLane_fit c.wb br c.bpb hwb hbr)
  obtain ⟨ii, heii, hwii, hpii, hfii, hvii⟩ :=
    cm_eval_mult c inp .imim .aExp .bExp 2 2 (g+3) t _ _ (cm_prim_imim c)
      (cm_driver_imim1 c) (cm_driver_imim2 c) ha2 hb2
      (cmLane_fit c.wa ai c.bpa hwa hai) (cmLane_fit c.wb bi c.bpb hwb hbi)
  obtain ⟨ir, heir, hwir, hpir, hfir, hvir⟩ :=
    cm_eval_mult c inp .imre .aExp .bExp 4 3 (g+3) t _ _ (cm_prim_imre c)
      (cm_driver_imre1 c) (cm_driver_imre2 c) ha4 hb3
      (cmLane_fit c.wa ai c.bpa hwa hai) (cmLane_fit c.wb br c.bpb hwb hbr)
  obtain ⟨ri, heri, hwri, hpri, hfri, hvri⟩ :=
    cm_eval_mult c inp .reim .aExp .bExp 3 4 (g+3) t _ _ (cm_prim_reim c)
      (cm_driver_reim1 c) (cm_driver_reim2 c) ha3 hb4
      (cmLane_fit c.wa ar c.bpa hwa har) (cmLane_fit c.wb bi c.bpb hwb hbi)
  simp only [cmLane] at hwrr hwii hwir hwri hprr hpii hpir hpri hvrr hvii hvir hvri
  have hpr : rr.ty.bp = ii.ty.bp := by rw [hprr, hpii]
  have hpi : ir.ty.bp = ri.ty.bp := by rw [hpir, hpri]
  obtain ⟨r, her, hwr, hpr', hfr, hvr⟩ :=
    cm_eval_add c inp .addRe .rere .imim (g+4) t rr ii (!c.conj) (cm_prim_addRe c)
      (cm_driver_addRe1 c) (cm_driver_addRe2 c) herr heii hfrr hfii hpr
  obtain ⟨i, hei, hwi, hpi', hfi, hvi⟩ :=
    cm_eval_add c inp .addIm .imre .reim (g+4) t ir ri c.conj (cm_prim_addIm c)
      (cm_driver_addIm1 c) (cm_driver_addIm2 c) heir heri hfir hfri hpi
  have hrbp : r.ty.bp = c.bpa+c.bpb := by rw [hpr', hprr]
  have hibp : i.ty.bp = c.bpa+c.bpb := by rw [hpi', hpir]
  have hrval : r.val = cmReal c ar ai br bi := by
    rw [hvr, hvrr, hvii]
    simp [cmReal, TV.val, cmVal]
  have hival : i.val = cmImag c ar ai br bi := by
    rw [hvi, hvir, hvri]
    simp [cmImag, TV.val, cmVal]
  have hcr := cm_eval_convert c inp .convRe .addRe (g+5) t r
    (cm_prim_convRe c) (cm_driver_convRe1 c) her
  have hci := cm_eval_convert c inp .convIm .addIm (g+5) t i
    (cm_prim_convIm c) (cm_driver_convIm1 c) hei
  simp only [hrval, hrbp] at hcr
  simp only [hival, hibp] at hci
  change (cmultSyncDrawing c).eval inp (g+6) t .convRe 1 =
    some ⟨{w := c.wo, arith := .signed, bp := c.bpo}, cmWord c (cmReal c ar ai br bi)⟩ at hcr
  change (cmultSyncDrawing c).eval inp (g+6) t .convIm 1 =
    some ⟨{w := c.wo, arith := .signed, bp := c.bpo}, cmWord c (cmImag c ar ai br bi)⟩ at hci
  rw [(cmultSyncDrawing c).eval_outport inp (cm_prim_ab c) (cm_driver_ab1 c)]
  apply (cmultSyncDrawing c).eval_lib_binary_value inp (cm_prim_riToC c)
    (cm_driver_riToC1 c) (cm_driver_riToC2 c) (g+6) t 1 _ _ _ hcr hci
  intro ins hre him
  change ((riToC.run ins t)[0]?.bind (·[t]?)).getD none = some (cmOutput c ar ai br bi)
  simpa [cmOutput] using riToC_run_value t t ins _ _ (Nat.le_refl t) hre him

/-- Packed real/imaginary input at the top-level port. -/
def cmPacked (w ar ai : ℕ) : TV :=
  ⟨{w := 2*w}, Casper.ComplexBits.packed w ar ai⟩

/-- Fitted component bits make the packed input fit its full bus width. -/
theorem cmPacked_fitted (w ar ai : ℕ) (har : ar < 2^w) (hai : ai < 2^w) :
    (cmPacked w ar ai).bits < 2^(cmPacked w ar ai).ty.w := by
  exact Casper.ComplexBits.packed_lt w ar ai har hai

private def cmDup (w ar ai : ℕ) : TV :=
  ⟨{w := 4*w}, Casper.ComplexBits.dup w ar ai⟩

private theorem cm_rep_eval (c : CmultSyncCfg) (inp : ℕ → ℕ → Option TV)
    (rep src : CM) (f t w ar ai : ℕ)
    (hp : (cmultSyncDrawing c).prim rep = some cmultRep)
    (hd : (cmultSyncDrawing c).driver rep 1 = some (src,1))
    (hx : (cmultSyncDrawing c).eval inp f t src 1 = some (cmPacked w ar ai)) :
    (cmultSyncDrawing c).eval inp (f+1) t rep 1 = some (cmDup w ar ai) := by
  apply (cmultSyncDrawing c).eval_lib_unary_value inp hp hd f t 1 (cmPacked w ar ai) _ hx
  intro ins hv
  have h := busReplicate_two_sem_value false 64 t t ins (cmPacked w ar ai) (Nat.le_refl t) hv
  have hw : 2*w + 2*w = 4*w := by omega
  simpa [cmultRep, cmPacked, cmDup, Casper.ComplexBits.dup, hw] using h

private theorem cm_expand_eval (c : CmultSyncCfg) (inp : ℕ → ℕ → Option TV)
    (exp rep : CM) (f t w ar ai q : ℕ) (bp : ℤ)
    (hw : 0 < w) (hbp : bp ≤ w) (har : ar < 2^w) (hai : ai < 2^w) (hq : q < 4)
    (hp : (cmultSyncDrawing c).prim exp = some (cmultExp w bp))
    (hd : (cmultSyncDrawing c).driver exp 1 = some (rep,1))
    (hx : (cmultSyncDrawing c).eval inp f t rep 1 = some (cmDup w ar ai)) :
    (cmultSyncDrawing c).eval inp (f+1) t exp (q+1) =
      some (cmLane w bp (if q%2=0 then ar else ai)) := by
  apply (cmultSyncDrawing c).eval_lib_unary_value inp hp hd f t (q+1) (cmDup w ar ai) _ hx
  intro ins hv
  have h := busExpand_four_sem_value w bp q 64 t t hw hbp ins (cmDup w ar ai) hq
    (Nat.le_refl t) rfl hv
  simpa [cmultExp, cmDup, cmLane, Casper.ComplexBits.dup_slice w ar ai har hai q hq] using h

private theorem cm_from_input (c : CmultSyncCfg) (inp : ℕ → ℕ → Option TV)
    (g t ar ai br bi : ℕ) (hwa : 0 < c.wa) (hwb : 0 < c.wb)
    (hba : c.bpa ≤ c.wa) (hbb : c.bpb ≤ c.wb)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa) (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb)
    (ha : inp 1 t = some (cmPacked c.wa ar ai))
    (hb : inp 2 t = some (cmPacked c.wb br bi)) :
    (cmultSyncDrawing c).eval inp (g+8) t .ab 1 = some (cmOutput c ar ai br bi) := by
  have ha0 : (cmultSyncDrawing c).eval inp (g+1) t .a 1 = some (cmPacked c.wa ar ai) := by
    rw [(cmultSyncDrawing c).eval_inport inp (cm_prim_a c)]
    exact ha
  have hb0 : (cmultSyncDrawing c).eval inp (g+1) t .b 1 = some (cmPacked c.wb br bi) := by
    rw [(cmultSyncDrawing c).eval_inport inp (cm_prim_b c)]
    exact hb
  have hap := cm_rep_eval c inp .aRep .a (g+1) t c.wa ar ai
    (cm_prim_aRep c) (cm_driver_aRep1 c) ha0
  have hbp := cm_rep_eval c inp .bRep .b (g+1) t c.wb br bi
    (cm_prim_bRep c) (cm_driver_bRep1 c) hb0
  have ha1 : (cmultSyncDrawing c).eval inp (g+3) t .aExp 1 = some (cmLane c.wa c.bpa ar) := by
    simpa using cm_expand_eval c inp .aExp .aRep (g+2) t c.wa ar ai 0 c.bpa hwa hba har hai
      (by decide) (cm_prim_aExp c) (cm_driver_aExp1 c) hap
  have ha2 : (cmultSyncDrawing c).eval inp (g+3) t .aExp 2 = some (cmLane c.wa c.bpa ai) := by
    simpa using cm_expand_eval c inp .aExp .aRep (g+2) t c.wa ar ai 1 c.bpa hwa hba har hai
      (by decide) (cm_prim_aExp c) (cm_driver_aExp1 c) hap
  have ha3 : (cmultSyncDrawing c).eval inp (g+3) t .aExp 3 = some (cmLane c.wa c.bpa ar) := by
    simpa using cm_expand_eval c inp .aExp .aRep (g+2) t c.wa ar ai 2 c.bpa hwa hba har hai
      (by decide) (cm_prim_aExp c) (cm_driver_aExp1 c) hap
  have ha4 : (cmultSyncDrawing c).eval inp (g+3) t .aExp 4 = some (cmLane c.wa c.bpa ai) := by
    simpa using cm_expand_eval c inp .aExp .aRep (g+2) t c.wa ar ai 3 c.bpa hwa hba har hai
      (by decide) (cm_prim_aExp c) (cm_driver_aExp1 c) hap
  have hb1 : (cmultSyncDrawing c).eval inp (g+3) t .bExp 1 = some (cmLane c.wb c.bpb br) := by
    simpa using cm_expand_eval c inp .bExp .bRep (g+2) t c.wb br bi 0 c.bpb hwb hbb hbr hbi
      (by decide) (cm_prim_bExp c) (cm_driver_bExp1 c) hbp
  have hb2 : (cmultSyncDrawing c).eval inp (g+3) t .bExp 2 = some (cmLane c.wb c.bpb bi) := by
    simpa using cm_expand_eval c inp .bExp .bRep (g+2) t c.wb br bi 1 c.bpb hwb hbb hbr hbi
      (by decide) (cm_prim_bExp c) (cm_driver_bExp1 c) hbp
  have hb3 : (cmultSyncDrawing c).eval inp (g+3) t .bExp 3 = some (cmLane c.wb c.bpb br) := by
    simpa using cm_expand_eval c inp .bExp .bRep (g+2) t c.wb br bi 2 c.bpb hwb hbb hbr hbi
      (by decide) (cm_prim_bExp c) (cm_driver_bExp1 c) hbp
  have hb4 : (cmultSyncDrawing c).eval inp (g+3) t .bExp 4 = some (cmLane c.wb c.bpb bi) := by
    simpa using cm_expand_eval c inp .bExp .bRep (g+2) t c.wb br bi 3 c.bpb hwb hbb hbr hbi
      (by decide) (cm_prim_bExp c) (cm_driver_bExp1 c) hbp
  exact cm_from_lanes c inp g t ar ai br bi hwa hwb har hai hbr hbi ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4

/-- For the actual generated synchronous behavioral graph with all latencies
zero, the packed result is complex multiplication followed by the requested
componentwise quantization and overflow policy. Conjugation false computes
`A*B`; true computes `A*conj(B)`. The two input words are packed real-first,
and each component is fitted in its signed width. The top-level result uses
`Netlist.eval`; the replicate, expand, and packing libraries use their actual
`Netlist.run` semantics. No top-level `run`/`eval` correspondence is claimed. -/
theorem cmult_sync_correct (c : CmultSyncCfg)
    (hwa : 0 < c.wa) (hwb : 0 < c.wb)
    (hba : c.bpa ≤ c.wa) (hbb : c.bpb ≤ c.wb) (hbo : c.bpo ≤ c.wo)
    (inp : ℕ → ℕ → Option TV) (t ar ai br bi : ℕ)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa) (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb)
    (ha : inp 1 t = some (cmPacked c.wa ar ai))
    (hb : inp 2 t = some (cmPacked c.wb br bi))
    (f : ℕ) (hf : 8 ≤ f) :
    ∃ nl, cmult (cmultSyncP c) = .ok nl ∧ nl.eval inp f t .ab 1 = some (cmOutput c ar ai br bi) := by
  refine ⟨cmultSyncDrawing c, cmult_sync_eq c hwa hwb hba hbb hbo, ?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+8 := ⟨f-8, by omega⟩
  exact cm_from_input c inp g t ar ai br bi hwa hwb hba hbb har hai hbr hbi ha hb

/-- The same contract for any netlist returned by the specialized generator. -/
theorem cmult_sync_eval (c : CmultSyncCfg)
    (hwa : 0 < c.wa) (hwb : 0 < c.wb)
    (hba : c.bpa ≤ c.wa) (hbb : c.bpb ≤ c.wb) (hbo : c.bpo ≤ c.wo)
    (inp : ℕ → ℕ → Option TV) (t ar ai br bi : ℕ)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa) (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb)
    (ha : inp 1 t = some (cmPacked c.wa ar ai))
    (hb : inp 2 t = some (cmPacked c.wb br bi))
    (f : ℕ) (hf : 8 ≤ f) (nl : Netlist CM) (hg : cmult (cmultSyncP c) = .ok nl) :
    nl.eval inp f t .ab 1 = some (cmOutput c ar ai br bi) := by
  obtain ⟨nl', hg', he⟩ := cmult_sync_correct c hwa hwb hba hbb hbo inp t ar ai br bi
    har hai hbr hbi ha hb f hf
  have h : nl' = nl := Except.ok.inj (hg'.symm.trans hg)
  simpa [h] using he

/-- With a positive output width, decoding each packed result component gives
the specified quantized integer after overflow handling. -/
theorem cmOutput_decoded (c : CmultSyncCfg) (hwo : 0 < c.wo) (ar ai br bi : ℕ) :
    ofBits true c.wo ((cmOutput c ar ai br bi).bits / 2^c.wo % 2^c.wo) =
      fit c.o true c.wo (requant c.q (cmReal c ar ai br bi) (c.bpa+c.bpb) c.bpo) ∧
    ofBits true c.wo ((cmOutput c ar ai br bi).bits % 2^c.wo) =
      fit c.o true c.wo (requant c.q (cmImag c ar ai br bi) (c.bpa+c.bpb) c.bpo) := by
  have hr : cmWord c (cmReal c ar ai br bi) < 2^c.wo := by
    exact toBits_lt _ _
  have hi : cmWord c (cmImag c ar ai br bi) < 2^c.wo := by
    exact toBits_lt _ _
  have hp : 0 < 2^c.wo := by positivity
  have hh : (cmOutput c ar ai br bi).bits / 2^c.wo % 2^c.wo = cmWord c (cmReal c ar ai br bi) := by
    change (cmWord c (cmReal c ar ai br bi) * 2^c.wo + cmWord c (cmImag c ar ai br bi)) /
      2^c.wo % 2^c.wo = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi, Nat.zero_add,
      Nat.mod_eq_of_lt hr]
  have hl : (cmOutput c ar ai br bi).bits % 2^c.wo = cmWord c (cmImag c ar ai br bi) := by
    change (cmWord c (cmReal c ar ai br bi) * 2^c.wo + cmWord c (cmImag c ar ai br bi)) %
      2^c.wo = _
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [hh, hl]
  exact ⟨ofBits_toBits_fit_signed c.o c.wo _ hwo, ofBits_toBits_fit_signed c.o c.wo _ hwo⟩

/-- Decoding the actual generated output recovers both signed, fitted and
requantized complex components. -/
theorem cmult_sync_eval_decoded (c : CmultSyncCfg)
    (hwa : 0 < c.wa) (hwb : 0 < c.wb) (hwo : 0 < c.wo)
    (hba : c.bpa ≤ c.wa) (hbb : c.bpb ≤ c.wb) (hbo : c.bpo ≤ c.wo)
    (inp : ℕ → ℕ → Option TV) (t ar ai br bi : ℕ)
    (har : ar < 2^c.wa) (hai : ai < 2^c.wa) (hbr : br < 2^c.wb) (hbi : bi < 2^c.wb)
    (ha : inp 1 t = some (cmPacked c.wa ar ai))
    (hb : inp 2 t = some (cmPacked c.wb br bi))
    (f : ℕ) (hf : 8 ≤ f) (nl : Netlist CM) (hg : cmult (cmultSyncP c) = .ok nl) :
    (nl.eval inp f t .ab 1).map (fun v =>
      (ofBits true c.wo (v.bits / 2^c.wo % 2^c.wo), ofBits true c.wo (v.bits % 2^c.wo))) =
      some (fit c.o true c.wo (requant c.q (cmReal c ar ai br bi) (c.bpa+c.bpb) c.bpo),
        fit c.o true c.wo (requant c.q (cmImag c ar ai br bi) (c.bpa+c.bpb) c.bpo)) := by
  rw [cmult_sync_eval c hwa hwb hba hbb hbo inp t ar ai br bi har hai hbr hbi ha hb f hf nl hg]
  simp only [Option.map_some]
  obtain ⟨hr,hi⟩ := cmOutput_decoded c hwo ar ai br bi
  rw [hr,hi]

end Casper.Blocks
