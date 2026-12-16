/- Exact source graph and validation of twiddle_stage_2. -/
import CasperLean.Blocks.Twiddle
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def twiddleStageTwoMca (p : TwiddleP) : ℕ := p.multLatency+p.convLatency+p.addLatency

def twiddleStageTwoLatency (p : TwiddleP) : ℕ := p.bramLatency+twiddleStageTwoMca p

def twiddleStageTwoNeg (p : TwiddleP) : Prim :=
  .lib "casper_library_bus/bus_negate"
    [("n_bits_in", "repmat(input_bit_width, 1, n_inputs)"), ("bin_pt_in", toString p.binPtIn),
     ("floating_point", "off"), ("float_type", "single"), ("exp_width", "8"),
     ("frac_width", "24"), ("cmplx", "off"), ("misc", "off"), ("overflow", "1"),
     ("csp_latency", toString (1+p.convLatency))] 1 1
    (Netlist.sem 64 (busNegate ⟨List.replicate p.nInputs (p.inputBitWidth : ℤ),
      [p.binPtIn],false,[1],false,1+p.convLatency,false⟩))

def twiddleStageTwoDelayLatency (p : TwiddleP) : ℕ → ℕ
  | 0 => twiddleStageTwoLatency p
  | 2 | 3 => twiddleStageTwoMca p-1
  | 4 => p.bramLatency+p.multLatency+p.addLatency-2
  | 8 | 9 => twiddleStageTwoMca p
  | _ => p.bramLatency

/-- Source primitives, retaining the actual reset/enable counter and saturating negate. -/
def twiddleStageTwoPrims (p : TwiddleP) : TW → Prim
  | .ai => .inport 1 | .bi => .inport 2 | .syncIn => .inport 3 | .dvi => .inport 4
  | .ao => .outport 1 | .bwo => .outport 2 | .syncOut => .outport 3 | .dvo => .outport 4
  | .mungeIn => twMungeIn p | .busExpand => twHalves p | .negate => twiddleStageTwoNeg p
  | .counter => .counter {w:=p.FFTSize-1,rst:=true,en:=p.async}
  | .slice => .sliceU 1 0 false
  | .mux0 => .mux 2 (twiddleStageTwoMca p) | .mux1 => .mux 2 1
  | .busCreate => twBusCreate2 | .mungeOut => twMungeOut p
  | .delay k => if k<10 then .delay (twiddleStageTwoDelayLatency p k) true else .inport 0
  | _ => .inport 0

/-- The original 23-node order, with the four optional valid/enable nodes appended. -/
def twiddleStageTwoNodes (p : TwiddleP) : List TW :=
  [.ai,.bi,.syncIn,.mungeIn,.busExpand,.delay 5,.delay 0,.delay 6,.counter,.slice,.delay 7,
   .negate,.mux0,.delay 2,.delay 3,.delay 4,.delay 8,.mux1,.busCreate,.mungeOut,.ao,.bwo,.syncOut] ++
    if p.async then [.dvi,.delay 1,.delay 9,.dvo] else []

def twiddleStageTwoWires (p : TwiddleP) : List (Wire TW) :=
  [⟨.syncIn,1,.delay 7,1⟩,⟨.bi,1,.mungeIn,1⟩,⟨.ai,1,.delay 0,1⟩,
   ⟨.mungeIn,1,.busExpand,1⟩,⟨.busExpand,2,.delay 6,1⟩,⟨.busExpand,1,.delay 5,1⟩,
   ⟨.busExpand,1,.negate,1⟩,⟨.delay 5,1,.mux0,2⟩,⟨.delay 0,1,.ao,1⟩,
   ⟨.delay 6,1,.mux0,3⟩,⟨.delay 6,1,.delay 3,1⟩,⟨.counter,1,.slice,1⟩,
   ⟨.slice,1,.delay 2,1⟩,⟨.slice,1,.mux0,1⟩,⟨.delay 7,1,.counter,1⟩,
   ⟨.delay 7,1,.delay 8,1⟩,⟨.negate,1,.delay 4,1⟩,⟨.mux0,1,.busCreate,1⟩,
   ⟨.delay 2,1,.mux1,1⟩,⟨.delay 3,1,.mux1,2⟩,⟨.delay 4,1,.mux1,3⟩,
   ⟨.delay 8,1,.syncOut,1⟩,⟨.mux1,1,.busCreate,2⟩,⟨.busCreate,1,.mungeOut,1⟩,
   ⟨.mungeOut,1,.bwo,1⟩] ++ if p.async then
    [⟨.dvi,1,.delay 1,1⟩,⟨.delay 1,1,.counter,2⟩,⟨.delay 1,1,.delay 9,1⟩,⟨.delay 9,1,.dvo,1⟩] else []

def twiddleStageTwoRaw (p : TwiddleP) : Netlist TW where
  blocks := (twiddleStageTwoNodes p).map fun key => (key,twiddleStageTwoPrims p key)
  wires := twiddleStageTwoWires p
  name := twName

/-- The source empty branch precedes every floating-point and latency check. -/
theorem twiddleStageTwo_empty (p : TwiddleP) (hn : p.nInputs=0) :
    twiddleStage2 p = .ok ⟨[],[],twName⟩ := by simp [twiddleStage2,hn,pure,Except.pure]

theorem twiddleStageTwo_floating_error (p : TwiddleP) (hn : p.nInputs≠0) (hf : p.floatingPoint=true) :
    twiddleStage2 p = .error "floating point: not modelled" := by
  simp [twiddleStage2,hn,hf,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,Bind.bind,Except.bind]

/-- Preserve the initializer's exact negative-delay guard and error string. -/
theorem twiddleStageTwo_delay_error (p : TwiddleP) (hn : p.nInputs≠0) (hf : p.floatingPoint=false)
    (hbad : twiddleStageTwoMca p=0 ∨ p.bramLatency+p.multLatency+p.addLatency<2) :
    twiddleStage2 p = .error "twiddle_stage_2_init.m: negative Delay latency (not modelled)" := by
  have hb : p.multLatency+p.convLatency+p.addLatency=0 ∨ p.bramLatency+p.multLatency+p.addLatency<2 := hbad
  simp only [twiddleStage2,hn,hf,hb,Bool.false_eq_true,ite_false,ite_true,Bind.bind,Except.bind]
  rfl

set_option maxHeartbeats 1000000 in
/-- Exact actual initializer, retaining its cleanup operation. -/
theorem twiddleStageTwo_generate (p : TwiddleP) (hn : p.nInputs≠0) (hf : p.floatingPoint=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency) :
    twiddleStage2 p = .ok (twiddleStageTwoRaw p).clean := by
  have hb : ¬(p.multLatency+p.convLatency+p.addLatency=0 ∨ p.bramLatency+p.multLatency+p.addLatency<2) := by
    unfold twiddleStageTwoMca at hm
    omega
  simp only [twiddleStage2,hn,hf,hb,Bool.false_eq_true,ite_false,Bind.bind,Except.bind,pure,Except.pure]
  cases ha : p.async <;>
    simp [twiddleStageTwoRaw,twiddleStageTwoNodes,twiddleStageTwoWires,
      twiddleStageTwoPrims,twiddleStageTwoDelayLatency,twiddleStageTwoLatency,twiddleStageTwoMca,
      twiddleStageTwoNeg,ha]

def twiddleStageTwoIndex : TW → ℕ
  | .ai => 0 | .bi => 1 | .syncIn => 2 | .mungeIn => 3 | .busExpand => 4
  | .delay 5 => 5 | .delay 0 => 6 | .delay 6 => 7 | .counter => 8 | .slice => 9
  | .delay 7 => 10 | .negate => 11 | .mux0 => 12 | .delay 2 => 13 | .delay 3 => 14
  | .delay 4 => 15 | .delay 8 => 16 | .mux1 => 17 | .busCreate => 18 | .mungeOut => 19
  | .ao => 20 | .bwo => 21 | .syncOut => 22 | .dvi => 23 | .delay 1 => 24
  | .delay 9 => 25 | .dvo => 26 | _ => 0

@[simp] theorem twiddleStageTwoNodes_length (p : TwiddleP) :
    (twiddleStageTwoNodes p).length = if p.async then 27 else 23 := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,ha]

theorem twiddleStageTwoIndex_get (p : TwiddleP) :
    (twiddleStageTwoNodes p).map twiddleStageTwoIndex = List.range (if p.async then 27 else 23) := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,twiddleStageTwoIndex,ha,List.range_succ]

theorem twiddleStageTwoIndex_node (p : TwiddleP) (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    (twiddleStageTwoNodes p)[twiddleStageTwoIndex key]? = some key := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,ha] at hk
  all_goals rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [twiddleStageTwoNodes,twiddleStageTwoIndex,ha]

def twiddleStageTwoDeps (p : TwiddleP) : TW → List (TW × ℕ)
  | .mungeIn => [(.bi,1)] | .busExpand => [(.mungeIn,1)]
  | .counter => [(.delay 7,1)] ++ if p.async then [(.delay 1,1)] else []
  | .slice => [(.counter,1)] | .negate => [(.busExpand,1)]
  | .mux0 => [(.slice,1),(.delay 5,1),(.delay 6,1)]
  | .mux1 => [(.delay 2,1),(.delay 3,1),(.delay 4,1)]
  | .busCreate => [(.mux0,1),(.mux1,1)] | .mungeOut => [(.busCreate,1)]
  | .ao => [(.delay 0,1)] | .bwo => [(.mungeOut,1)] | .syncOut => [(.delay 8,1)] | .dvo => [(.delay 9,1)]
  | .delay 0 => [(.ai,1)] | .delay 1 => [(.dvi,1)] | .delay 2 => [(.slice,1)]
  | .delay 3 => [(.delay 6,1)] | .delay 4 => [(.negate,1)]
  | .delay 5 => [(.busExpand,1)] | .delay 6 => [(.busExpand,2)]
  | .delay 7 => [(.syncIn,1)] | .delay 8 => [(.delay 7,1)] | .delay 9 => [(.delay 1,1)]
  | _ => []

set_option maxHeartbeats 1000000 in
theorem twiddleStageTwoDeps_length (p : TwiddleP) (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    (twiddleStageTwoDeps p key).length = (twiddleStageTwoPrims p key).arity := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,ha] at hk
  all_goals rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [twiddleStageTwoDeps,twiddleStageTwoPrims,twiddleStageTwoNeg,
    twMungeIn,twMungeOut,twHalves,twBusCreate2,Prim.arity,ha]

set_option maxHeartbeats 1000000 in
theorem twiddleStageTwoDeps_mem (p : TwiddleP) (key : TW) (hk : key ∈ twiddleStageTwoNodes p)
    (v : TW × ℕ) (hv : v ∈ twiddleStageTwoDeps p key) : v.1 ∈ twiddleStageTwoNodes p := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,ha] at hk
  all_goals rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [twiddleStageTwoDeps,ha] at hv
  all_goals rcases hv with rfl | rfl | rfl
  all_goals simp [twiddleStageTwoNodes,ha]

set_option maxHeartbeats 1000000 in
theorem twiddleStageTwoRaw_driver (p : TwiddleP) (key : TW) (hk : key ∈ twiddleStageTwoNodes p)
    (j : ℕ) (hj : j<(twiddleStageTwoDeps p key).length) :
    (twiddleStageTwoRaw p).driver key (j+1) = (twiddleStageTwoDeps p key)[j]? := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,ha] at hk
  all_goals rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [twiddleStageTwoDeps,ha,Bool.false_eq_true,ite_false,ite_true,
    List.length_append,List.length_cons,List.length_nil] at hj
  all_goals try omega
  all_goals interval_cases j
  all_goals simp [Netlist.driver,twiddleStageTwoRaw,twiddleStageTwoWires,twiddleStageTwoDeps,ha]

set_option maxHeartbeats 1000000 in
theorem twiddleStageTwoRaw_clean (p : TwiddleP) : (twiddleStageTwoRaw p).clean = twiddleStageTwoRaw p := by
  apply Netlist.clean_eq_self
  · intro key prim hp j hj
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    rw [← twiddleStageTwoDeps_length p key hk] at hj
    rw [twiddleStageTwoRaw_driver p key hk j hj]
    simp [hj]
  · intro key prim hp
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    change ∃ w ∈ twiddleStageTwoWires p, w.src=key ∨ w.dst=key
    cases ha : p.async <;> simp [twiddleStageTwoNodes,ha] at hk
    all_goals rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [twiddleStageTwoWires,ha]

theorem twiddleStageTwo_eq (p : TwiddleP) (hn : p.nInputs≠0) (hf : p.floatingPoint=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency) :
    twiddleStage2 p = .ok (twiddleStageTwoRaw p) := by
  rw [twiddleStageTwo_generate p hn hf hm hl,twiddleStageTwoRaw_clean]

theorem twiddleStageTwoRaw_get (p : TwiddleP) (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    (twiddleStageTwoRaw p).blocks[twiddleStageTwoIndex key]? = some (key,twiddleStageTwoPrims p key) := by
  simp [twiddleStageTwoRaw,twiddleStageTwoIndex_node p key hk]

theorem twiddleStageTwoRaw_find (p : TwiddleP) (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    (twiddleStageTwoRaw p).blocks.toArray.findIdx? (·.1=key) = some (twiddleStageTwoIndex key) := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,ha] at hk
  all_goals rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [twiddleStageTwoRaw,twiddleStageTwoNodes,twiddleStageTwoIndex,ha,List.findIdx?_cons]

theorem twiddleStageTwoRaw_runPrim (p : TwiddleP) (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    runPrim (twiddleStageTwoRaw p) (twiddleStageTwoIndex key) = twiddleStageTwoPrims p key := by
  simp [runPrim,twiddleStageTwoRaw_get p key hk]

theorem twiddleStageTwoRaw_runDrivers (p : TwiddleP) (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    (runDrivers (twiddleStageTwoRaw p))[twiddleStageTwoIndex key]? =
      some (((twiddleStageTwoDeps p key).map fun v => some (twiddleStageTwoIndex v.1,v.2)).toArray) := by
  unfold runDrivers
  rw [Array.getElem?_map]
  simp only [List.getElem?_toArray,twiddleStageTwoRaw_get p key hk,Option.map_some]
  rw [← twiddleStageTwoDeps_length p key hk]
  congr 2
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hjD : j<(twiddleStageTwoDeps p key).length := by simpa using hj'
    simp only [List.getElem_map,List.getElem_range]
    rw [twiddleStageTwoRaw_driver p key hk j hjD,List.getElem?_eq_getElem hjD]
    have hs := twiddleStageTwoDeps_mem p key hk _ (List.getElem_mem hjD)
    have hf : (twiddleStageTwoRaw p).blocks.findIdx? (·.1=(twiddleStageTwoDeps p key)[j].1) =
        some (twiddleStageTwoIndex (twiddleStageTwoDeps p key)[j].1) := by
      simpa using twiddleStageTwoRaw_find p _ hs
    simp [hf]

end Casper.Blocks
