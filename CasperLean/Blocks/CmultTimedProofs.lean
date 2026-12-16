/- The actual synchronous behavioral cmult graph with independent pipeline latencies. -/
import CasperLean.Blocks.CmultProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Preserve the fixed-point arithmetic configuration and set all four source latencies. -/
def cmultTimedP (c : CmultSyncCfg) (I M A C : ℕ) : CmultP :=
  { cmultSyncP c with inLatency := I, multLatency := M, addLatency := A, convLatency := C }

private def cmtName : CM → String
  | .a => "a" | .b => "b" | .aRep => "a_replicate" | .bRep => "b_replicate"
  | .aExp => "a_expand" | .bExp => "b_expand" | .rere => "rere" | .imim => "imim"
  | .imre => "imre" | .reim => "reim" | .pipe k => s!"pipeline{k}" | .addRe => "addsub_re"
  | .addIm => "addsub_im" | .convRe => "convert_re" | .convIm => "convert_im"
  | .riToC => "ri_to_c" | .ab => "ab" | .en => "en" | .enRep k => s!"en_replicate{k}"
  | .enExp k => s!"en_expand{k}" | .den => "den" | .dvalid => "dvalid"

def cmultTimedRep (I : ℕ) : Prim := .lib "casper_library_bus/bus_replicate"
    [("replication", toString (2 : ℕ)), ("csp_latency", toString I), ("misc", "off")] 1 1
    (Netlist.sem 64 (busReplicate ⟨2, I, false, false⟩))

def cmultTimedExp (w : ℕ) (bp : ℤ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", "4"),
     ("outputWidth", mat2str (List.replicate 4 (w : ℤ))),
     ("outputBinaryPt", mat2str (List.replicate 4 bp)),
     ("outputArithmeticType", mat2str (List.replicate 4 1))] 1 4
    (Netlist.sem 64 (busExpand ⟨true, 4, List.replicate 4 (w : ℤ),
      List.replicate 4 bp, List.replicate 4 1⟩))

def cmultTimedPack : Prim := .lib "casper_library_misc/ri_to_c" [] 2 1
  (Netlist.sem 64 (pure riToC : Except String _))

def cmultTimedRaw (c : CmultSyncCfg) (I M A C : ℕ) : Netlist CM :=
  let mult : Prim := .mult M true false
  let conv : Prim := .xconvert .signed c.wo c.bpo c.q c.o C
  Netlist.mk [(.a, .inport 1), (.b, .inport 2), (.aRep, cmultTimedRep I), (.bRep, cmultTimedRep I),
    (.aExp, cmultTimedExp c.wa c.bpa), (.bExp, cmultTimedExp c.wb c.bpb),
    (.rere, mult), (.imim, mult), (.imre, mult), (.reim, mult),
    (.addRe, .addFull (!c.conj) A), (.addIm, .addFull c.conj A),
    (.convRe, conv), (.convIm, conv), (.riToC, cmultTimedPack), (.ab, .outport 1)]
    [⟨.a, 1, .aRep, 1⟩, ⟨.b, 1, .bRep, 1⟩, ⟨.aRep, 1, .aExp, 1⟩, ⟨.bRep, 1, .bExp, 1⟩,
     ⟨.aExp, 1, .rere, 1⟩, ⟨.bExp, 1, .rere, 2⟩, ⟨.aExp, 2, .imim, 1⟩, ⟨.bExp, 2, .imim, 2⟩,
     ⟨.aExp, 4, .imre, 1⟩, ⟨.bExp, 3, .imre, 2⟩, ⟨.aExp, 3, .reim, 1⟩, ⟨.bExp, 4, .reim, 2⟩,
     ⟨.rere, 1, .addRe, 1⟩, ⟨.imim, 1, .addRe, 2⟩, ⟨.imre, 1, .addIm, 1⟩,
     ⟨.reim, 1, .addIm, 2⟩, ⟨.addRe, 1, .convRe, 1⟩, ⟨.addIm, 1, .convIm, 1⟩,
     ⟨.convRe, 1, .riToC, 1⟩, ⟨.convIm, 1, .riToC, 2⟩, ⟨.riToC, 1, .ab, 1⟩]
    cmtName

/-- Direct normalization of the actual initializer, including its cleanup call. -/
theorem cmultTimed_generate (c : CmultSyncCfg) (I M A C : ℕ)
    (ha : 0 < c.wa) (hb : 0 < c.wb) (hba : c.bpa ≤ c.wa)
    (hbb : c.bpb ≤ c.wb) (hbo : c.bpo ≤ c.wo) :
    cmult (cmultTimedP c I M A C) = .ok (cmultTimedRaw c I M A C).clean := by
  have ha' : c.wa ≠ 0 := by omega
  have hb' : c.wb ≠ 0 := by omega
  simp [cmult, cmultTimedP, cmultSyncP, cmultTimedRaw, cmultTimedRep, cmultTimedExp,
    cmultTimedPack, ha', hb', not_lt.mpr hba, not_lt.mpr hbb, not_lt.mpr hbo]
  rfl

/-- The emitted sixteen-node graph has all inputs driven and survives source cleanup. -/
theorem cmultTimed_clean (c : CmultSyncCfg) (I M A C : ℕ) :
    (cmultTimedRaw c I M A C).clean = cmultTimedRaw c I M A C := by
  apply Netlist.clean_eq_self
  · intro blk p hb j hj
    simp only [cmultTimedRaw, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h
    all_goals simp only [cmultTimedRep, cmultTimedExp, cmultTimedPack, Prim.arity] at hj
    all_goals have hj2 : j < 2 := by omega
    all_goals interval_cases j <;> simp [cmultTimedRaw, Netlist.driver] at *
  · intro blk p hb
    simp only [cmultTimedRaw, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h <;> simp [cmultTimedRaw]

/-- Success and exact drawing for every legal fixed-point configuration and natural latency. -/
theorem cmultTimed_eq (c : CmultSyncCfg) (I M A C : ℕ)
    (ha : 0 < c.wa) (hb : 0 < c.wb) (hba : c.bpa ≤ c.wa)
    (hbb : c.bpb ≤ c.wb) (hbo : c.bpo ≤ c.wo) :
    cmult (cmultTimedP c I M A C) = .ok (cmultTimedRaw c I M A C) := by
  rw [cmultTimed_generate c I M A C ha hb hba hbb hbo, cmultTimed_clean]

/-- The old combinational drawing is the zero-latency instance. -/
theorem cmultTimed_zero (c : CmultSyncCfg) :
    cmultTimedRaw c 0 0 0 0 = cmultSyncRaw c := rfl

end Casper.Blocks
