/-
  Complete clocked `-j` quarter-turn and butterfly behavioral contract for
  `m2025a-lean`'s working `twiddle_coeff_1_init.m` (`twiddleCoeff1`).

  For `nInputs = 0`, the generator emits the empty drawing (`#[]`).
  For `nInputs > 0`, `twiddleCoeff1 p` constructs the full 14-node (sync) or
  17-node (async) netlist (`munge_in` → `bus_expand` → `negate_real`/`db` →
  `bus_create` → `munge_out`, plus `da`, `dsync`, and optional `den`) and its
  `Netlist.run` execution refines the independent `-j` quarter-turn behavioral
  specification:
  * `ao` delays `ai` by `L = 1 + multLatency + addLatency + convLatency`;
  * `bwo` delays each lane `(b_re, b_im)` by `L` and rotates by `-j` with
    saturating negation `(b_re, b_im) ↦ (b_im, negSat W b_re)`, yielding the
    exact quarter-turn butterfly `(a + (-j)·b, a - (-j)·b)`;
  * `sync_out` delays `sync_in` by `L`, and in `async = true` mode `dvalid`
    delays `en` by `L`.
-/
import CasperLean.Core.NetlistPorts
import CasperLean.Core.RunRegisteredCombLemmas
import CasperLean.Blocks.Twiddle
import CasperLean.Blocks.ComplexConjOutputLemmas
import CasperLean.Blocks.MungeRunProofs
import CasperLean.Blocks.BusExpandEqualRunProofs
import CasperLean.Blocks.BusNegateBroadcastRunProofs
import CasperLean.Blocks.FFTPlumbingRunProofs
import CasperLean.Blocks.ConvertOfRunLemmas
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks.TwiddleCoeffOne

open Casper Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

abbrev Streams := Array (Array (Option TV))

def emptyDrawing : Netlist TW := ⟨[], [], twName⟩

def negRealPrim (p : TwiddleP) : Prim :=
  let L := p.latencyS
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  .lib "casper_library_bus/bus_negate"
    [("n_bits_in", "repmat(input_bit_width, 1, n_inputs)"), ("bin_pt_in", toString p.binPtIn),
     ("cmplx", "off"), ("misc", "off"), ("overflow", "1"), ("floating_point", "off"),
     ("csp_latency", toString L)] 1 1
    (Netlist.sem 64 (busNegate ⟨List.replicate n iw, [p.binPtIn], false, [1], false, L, false⟩))

def activeRaw (p : TwiddleP) : Netlist TW :=
  let L := p.latencyS
  let blocks : List (TW × Prim) :=
    [(.ai, .inport 1), (.bi, .inport 2), (.syncIn, .inport 3),
     (.ao, .outport 1), (.bwo, .outport 2), (.syncOut, .outport 3),
     (.dsync, .delay L true), (.da, .delay L true), (.mungeIn, twMungeIn p),
     (.busExpand, twHalves p), (.negateReal, negRealPrim p), (.db, .delay L true),
     (.busCreate, twBusCreate2), (.mungeOut, twMungeOut p)] ++
    (if p.async then [(.en, .inport 4), (.den, .delay L true), (.dvalid, .outport 4)] else [])
  let wires : List (Wire TW) :=
    [⟨.syncIn, 1, .dsync, 1⟩, ⟨.dsync, 1, .syncOut, 1⟩,
     ⟨.ai, 1, .da, 1⟩, ⟨.da, 1, .ao, 1⟩, ⟨.bi, 1, .mungeIn, 1⟩, ⟨.mungeIn, 1, .busExpand, 1⟩,
     ⟨.busExpand, 1, .negateReal, 1⟩, ⟨.busExpand, 2, .db, 1⟩, ⟨.db, 1, .busCreate, 1⟩,
     ⟨.negateReal, 1, .busCreate, 2⟩, ⟨.busCreate, 1, .mungeOut, 1⟩, ⟨.mungeOut, 1, .bwo, 1⟩] ++
    (if p.async then [⟨.en, 1, .den, 1⟩, ⟨.den, 1, .dvalid, 1⟩] else [])
  ⟨blocks, wires, twName⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 15000 in
theorem activeRaw_clean (p : TwiddleP) : (activeRaw p).clean = activeRaw p := by
  cases ha : p.async
  · apply Netlist.clean_eq_self
    · intro blk prim hb j hj
      simp [activeRaw, ha] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩
      all_goals simp [twMungeIn, twHalves, negRealPrim, twBusCreate2, twMungeOut, Prim.arity] at hj
      all_goals have hj2 : j < 2 := by omega
      all_goals interval_cases j <;> simp [activeRaw, Netlist.driver, ha] at *
    · intro blk prim hb
      simp [activeRaw, ha] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;>
        simp [activeRaw, ha]
  · apply Netlist.clean_eq_self
    · intro blk prim hb j hj
      simp [activeRaw, ha] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩
      all_goals simp [twMungeIn, twHalves, negRealPrim, twBusCreate2, twMungeOut, Prim.arity] at hj
      all_goals have hj2 : j < 2 := by omega
      all_goals interval_cases j <;> simp [activeRaw, Netlist.driver, ha] at *
    · intro blk prim hb
      simp [activeRaw, ha] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;>
        simp [activeRaw, ha]

theorem generation_partition (p : TwiddleP) :
    twiddleCoeff1 p = .ok (if p.nInputs = 0 then emptyDrawing else activeRaw p) := by
  by_cases h : p.nInputs = 0
  · simp [twiddleCoeff1, h, emptyDrawing]; rfl
  · simp only [twiddleCoeff1, h, ↓reduceIte]
    change Except.ok (activeRaw p).clean = Except.ok (activeRaw p)
    rw [activeRaw_clean]

theorem generated_empty (p : TwiddleP) (h : p.nInputs = 0) :
    twiddleCoeff1 p = .ok emptyDrawing := by
  simp [generation_partition, h]

theorem generated_active (p : TwiddleP) (h : 0 < p.nInputs) :
    twiddleCoeff1 p = .ok (activeRaw p) := by
  simp [generation_partition, Nat.ne_of_gt h]

theorem dispatch_contract (p : TwiddleP)
    (cosinSem : Option (Streams → Nat → Streams)) :
    twiddle "twiddle_coeff_1" p cosinSem = twiddleCoeff1 p := rfl

/-- Execute `twiddleCoeff1 p` over finite horizon `T`. -/
def execute (p : TwiddleP) (ins : Streams) (T : Nat) : Except String Streams := do
  let circuit ← twiddleCoeff1 p
  return circuit.run ins T

theorem empty_scheduler_state (ins : Streams) (T : Nat) :
    Netlist.runSchedule emptyDrawing ins T = #[] := by
  apply Netlist.runSchedule_of_scans emptyDrawing ins T 0 (fun _ => #[])
  · simp [emptyDrawing]
  · rfl
  · intro i hi; omega
  · rfl
  · intro i hi; simp [emptyDrawing] at hi

theorem empty_run (ins : Streams) (T : Nat) :
    emptyDrawing.run ins T = #[] := by
  rw [Netlist.run_eq_schedule, empty_scheduler_state]
  simp [Netlist.runCollect, emptyDrawing]

/-! ### Exact scheduler & stream equations for `activeRaw p` -/

def tc1At (outs : Streams) (T q : Nat) : Array (Option TV) :=
  outs[q]?.getD (Array.replicate (T + 1) none)

def tc1Input (ins : Streams) (T k : Nat) : Streams :=
  runBlockStreams ins T (.inport (k + 1)) []

def tc1Delay (ins : Streams) (T L : Nat) (src : Array (Option TV)) : Streams :=
  runBlockStreams ins T (.delay L true) [src]

def tc1MungeIn (p : TwiddleP) (ins : Streams) (T : Nat) : Streams :=
  runBlockStreams ins T (twMungeIn p) [tc1At (tc1Input ins T 1) T 0]

def tc1Halves (p : TwiddleP) (ins : Streams) (T : Nat) : Streams :=
  runBlockStreams ins T (twHalves p) [tc1At (tc1MungeIn p ins T) T 0]

def tc1NegReal (p : TwiddleP) (ins : Streams) (T : Nat) : Streams :=
  runBlockStreams ins T (negRealPrim p) [tc1At (tc1Halves p ins T) T 0]

def tc1Db (p : TwiddleP) (ins : Streams) (T : Nat) : Streams :=
  tc1Delay ins T p.latencyS (tc1At (tc1Halves p ins T) T 1)

def tc1Pack (p : TwiddleP) (ins : Streams) (T : Nat) : Streams :=
  runBlockStreams ins T twBusCreate2
    [tc1At (tc1Db p ins T) T 0, tc1At (tc1NegReal p ins T) T 0]

def tc1MungeOut (p : TwiddleP) (ins : Streams) (T : Nat) : Streams :=
  runBlockStreams ins T (twMungeOut p) [tc1At (tc1Pack p ins T) T 0]

def tc1Port (ins : Streams) (T port : Nat) (src : Streams) : Streams :=
  runBlockStreams ins T (.outport port) [tc1At src T 0]

def tc1Keys (async : Bool) : List TW :=
  [.ai, .bi, .syncIn, .ao, .bwo, .syncOut, .dsync, .da,
   .mungeIn, .busExpand, .negateReal, .db, .busCreate, .mungeOut] ++
  if async then [.en, .den, .dvalid] else []

def tc1Prim (p : TwiddleP) : TW → Prim
  | .ai => .inport 1 | .bi => .inport 2 | .syncIn => .inport 3 | .en => .inport 4
  | .ao => .outport 1 | .bwo => .outport 2 | .syncOut => .outport 3 | .dvalid => .outport 4
  | .dsync | .da | .db | .den => .delay p.latencyS true
  | .mungeIn => twMungeIn p | .busExpand => twHalves p | .negateReal => negRealPrim p
  | .busCreate => twBusCreate2 | .mungeOut => twMungeOut p
  | _ => .sink "unused" []

def tc1Index : TW → Nat
  | .ai => 0 | .bi => 1 | .syncIn => 2 | .ao => 3 | .bwo => 4 | .syncOut => 5
  | .dsync => 6 | .da => 7 | .mungeIn => 8 | .busExpand => 9 | .negateReal => 10
  | .db => 11 | .busCreate => 12 | .mungeOut => 13
  | .en => 14 | .den => 15 | .dvalid => 16
  | _ => 0

def tc1Deps : TW → List (TW × Nat)
  | .ai | .bi | .syncIn | .en => []
  | .ao => [(.da, 1)]
  | .bwo => [(.mungeOut, 1)]
  | .syncOut => [(.dsync, 1)]
  | .dsync => [(.syncIn, 1)]
  | .da => [(.ai, 1)]
  | .mungeIn => [(.bi, 1)]
  | .busExpand => [(.mungeIn, 1)]
  | .negateReal => [(.busExpand, 1)]
  | .db => [(.busExpand, 2)]
  | .busCreate => [(.db, 1), (.negateReal, 1)]
  | .mungeOut => [(.busCreate, 1)]
  | .dvalid => [(.den, 1)]
  | .den => [(.en, 1)]
  | _ => []

def tc1Value (p : TwiddleP) (ins : Streams) (T : Nat) : TW → Streams
  | .ai => tc1Input ins T 0
  | .bi => tc1Input ins T 1
  | .syncIn => tc1Input ins T 2
  | .en => tc1Input ins T 3
  | .dsync => tc1Delay ins T p.latencyS (tc1At (tc1Input ins T 2) T 0)
  | .da => tc1Delay ins T p.latencyS (tc1At (tc1Input ins T 0) T 0)
  | .mungeIn => tc1MungeIn p ins T
  | .busExpand => tc1Halves p ins T
  | .negateReal => tc1NegReal p ins T
  | .db => tc1Db p ins T
  | .busCreate => tc1Pack p ins T
  | .mungeOut => tc1MungeOut p ins T
  | .den => tc1Delay ins T p.latencyS (tc1At (tc1Input ins T 3) T 0)
  | .ao => tc1Port ins T 1 (tc1Delay ins T p.latencyS (tc1At (tc1Input ins T 0) T 0))
  | .bwo => tc1Port ins T 2 (tc1MungeOut p ins T)
  | .syncOut => tc1Port ins T 3 (tc1Delay ins T p.latencyS (tc1At (tc1Input ins T 2) T 0))
  | .dvalid => tc1Port ins T 4 (tc1Delay ins T p.latencyS (tc1At (tc1Input ins T 3) T 0))
  | _ => #[]

def tc1Values (p : TwiddleP) (ins : Streams) (T : Nat) : Array Streams :=
  (activeRaw p).blocks.toArray.map fun v => tc1Value p ins T v.1

def tc1Outputs (p : TwiddleP) (ins : Streams) (T : Nat) : Streams :=
  #[tc1At (tc1Port ins T 1 (tc1Delay ins T p.latencyS (tc1At (tc1Input ins T 0) T 0))) T 0,
    tc1At (tc1Port ins T 2 (tc1MungeOut p ins T)) T 0,
    tc1At (tc1Port ins T 3 (tc1Delay ins T p.latencyS (tc1At (tc1Input ins T 2) T 0))) T 0] ++
  if p.async then
    #[tc1At (tc1Port ins T 4 (tc1Delay ins T p.latencyS (tc1At (tc1Input ins T 3) T 0))) T 0]
  else #[]

def tc1Drivers (async : Bool) : Array (Array (Option (Nat × Nat))) :=
  let base : Array (Array (Option (Nat × Nat))) :=
    #[#[], #[], #[], #[some (7, 1)], #[some (13, 1)], #[some (6, 1)],
      #[some (2, 1)], #[some (0, 1)], #[some (1, 1)], #[some (8, 1)],
      #[some (9, 1)], #[some (9, 2)], #[some (11, 1), some (10, 1)], #[some (12, 1)]]
  if async then base ++ #[#[], #[some (14, 1)], #[some (15, 1)]] else base

theorem tc1Raw_blocks (p : TwiddleP) :
    (activeRaw p).blocks = (tc1Keys p.async).map fun k => (k, tc1Prim p k) := by
  cases ha : p.async <;> simp [activeRaw, tc1Keys, tc1Prim, ha]

@[simp] theorem tc1Raw_length (p : TwiddleP) :
    (activeRaw p).blocks.length = if p.async then 17 else 14 := by
  cases ha : p.async <;> simp [activeRaw, ha]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem tc1Drivers_eq (p : TwiddleP) :
    runDrivers (activeRaw p) = tc1Drivers p.async := by
  cases ha : p.async <;> simp [runDrivers, activeRaw, Netlist.driver,
    twMungeIn, twHalves, negRealPrim, twBusCreate2, twMungeOut, Prim.arity,
    ha, List.findIdx?_cons, List.range_succ, tc1Drivers]

private theorem tc1Keys_index (async : Bool) (key : TW) (hk : key ∈ tc1Keys async) :
    (tc1Keys async)[tc1Index key]? = some key := by
  cases async <;> cases key <;> simp [tc1Keys, tc1Index] at *

private theorem tc1Keys_at (async : Bool) (i : Nat) (hi : i < (tc1Keys async).length) :
    ((tc1Keys async)[i]?).map tc1Index = some i := by
  cases async <;> simp only [tc1Keys, List.length_append, List.length_cons, List.length_nil,
    Bool.false_eq_true, ↓reduceIte] at hi
  all_goals interval_cases i <;> simp [tc1Keys, tc1Index]

private theorem tc1Deps_mem (async : Bool) (key : TW) (hk : key ∈ tc1Keys async)
    (v : TW × Nat) (hv : v ∈ tc1Deps key) : v.1 ∈ tc1Keys async := by
  cases async <;> cases key <;> simp [tc1Keys, tc1Deps] at hk hv ⊢ <;> aesop

private theorem tc1Deps_length (p : TwiddleP) (key : TW) (hk : key ∈ tc1Keys p.async) :
    (tc1Deps key).length = (tc1Prim p key).arity := by
  cases ha : p.async <;> cases key <;> simp [tc1Keys, ha] at hk
  all_goals simp [tc1Deps, tc1Prim, twMungeIn, twHalves, negRealPrim, twBusCreate2, twMungeOut, Prim.arity]

private theorem tc1Drivers_row (p : TwiddleP) (key : TW) (hk : key ∈ tc1Keys p.async) :
    (runDrivers (activeRaw p))[tc1Index key]? =
      some ((tc1Deps key).toArray.map fun v => some (tc1Index v.1, v.2)) := by
  rw [tc1Drivers_eq]
  cases ha : p.async <;> cases key <;> simp [tc1Keys, ha] at hk
  all_goals simp [tc1Drivers, tc1Index, tc1Deps]

private theorem tc1MapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem tc1MapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem tc1Range_get (xs : List (TW × Nat)) :
    (List.range xs.length).map (fun j => xs.getD j (.ai, 1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j _ hj'
    simp [List.getD, List.getElem?_eq_getElem hj']

private theorem tc1Raw_inputs (p : TwiddleP) (T : Nat) (st : RunState)
    (key : TW) (hk : key ∈ tc1Keys p.async) :
    runInputs (activeRaw p) T st (tc1Index key) =
      (tc1Deps key).mapM (fun d => (st[tc1Index d.1]!).map fun out => tc1At out T (d.2 - 1)) := by
  unfold runInputs
  have hprim : runPrim (activeRaw p) (tc1Index key) = tc1Prim p key := by
    simp [runPrim, tc1Raw_blocks, tc1Keys_index p.async key hk]
  rw [hprim, ← tc1Deps_length p key hk]
  conv_rhs => rw [← tc1Range_get (tc1Deps key)]
  simp only [List.mapM_map]
  apply tc1MapM_congr
  intro j hj
  have hj' : j < (tc1Deps key).length := List.mem_range.mp hj
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    tc1Drivers_row p key hk, List.getD, List.getElem?_eq_getElem hj', tc1At]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tc1Equations (p : TwiddleP) (ins : Streams) (T : Nat) :
    RunEquations (activeRaw p) ins T (tc1Values p ins T) := by
  intro i hi
  have hiN : i < (tc1Keys p.async).length := by
    simpa [tc1Values, tc1Raw_blocks] using hi
  let key := (tc1Keys p.async)[i]'hiN
  have hk : key ∈ tc1Keys p.async := List.getElem_mem hiN
  have hidx : tc1Index key = i := by
    have h := tc1Keys_at p.async i hiN
    simpa [key, List.getElem?_eq_getElem hiN] using h
  have hin : runInputs (activeRaw p) T ((tc1Values p ins T).map some) i =
      some ((tc1Deps key).map fun d => tc1At (tc1Value p ins T d.1) T (d.2 - 1)) := by
    rw [← hidx, tc1Raw_inputs p T _ key hk]
    apply tc1MapM_some
    intro d hd
    have hm := tc1Deps_mem p.async key hk d hd
    have hv : (tc1Values p ins T)[tc1Index d.1]? = some (tc1Value p ins T d.1) := by
      simp [tc1Values, tc1Raw_blocks, tc1Keys_index p.async d.1 hm]
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hv]
  refine ⟨_, hin, ?_⟩
  have hval : (tc1Values p ins T)[i] = tc1Value p ins T key := by
    simp [tc1Values, tc1Raw_blocks, key]
  have hprim : runPrim (activeRaw p) (tc1Index key) = tc1Prim p key := by
    simp [runPrim, tc1Raw_blocks, tc1Keys_index p.async key hk]
  rw [hval, ← hidx, hprim]
  have eqn (k : TW) (mem : k ∈ tc1Keys p.async) :
      tc1Value p ins T k = runBlockStreams ins T (tc1Prim p k)
        ((tc1Deps k).map fun d => tc1At (tc1Value p ins T d.1) T (d.2 - 1)) := by
    cases ha : p.async <;> cases k <;> simp [tc1Keys, ha] at mem
    all_goals rfl
  exact eqn key hk

def tc1Rank (i : Nat) : Nat := if 3 ≤ i ∧ i ≤ 5 then 1 else 0

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem tc1Driver_ready (p : TwiddleP)
    (i : Nat) (hi : i < (activeRaw p).blocks.length)
    (j : Nat) (hj : j < (runPrim (activeRaw p) i).arity)
    (src port : Nat)
    (hd : ((runDrivers (activeRaw p))[i]!)[j]?.getD none = some (src, port)) :
    src < (activeRaw p).blocks.length ∧
    (tc1Rank src < tc1Rank i ∨ (tc1Rank src = tc1Rank i ∧ src < i)) := by
  cases ha : p.async
  · have hi' : i < 14 := by simpa [ha] using hi
    interval_cases i
    all_goals simp [runPrim, activeRaw, ha, twMungeIn, twHalves, negRealPrim, twBusCreate2, twMungeOut, Prim.arity] at hj
    all_goals have hj2 : j < 2 := by omega
    all_goals interval_cases j
    all_goals simp [tc1Drivers_eq, tc1Drivers, ha] at hd
    all_goals rcases hd with ⟨rfl, rfl⟩
    all_goals simp [tc1Rank, ha]
  · have hi' : i < 17 := by simpa [ha] using hi
    interval_cases i
    all_goals simp [runPrim, activeRaw, ha, twMungeIn, twHalves, negRealPrim, twBusCreate2, twMungeOut, Prim.arity] at hj
    all_goals have hj2 : j < 2 := by omega
    all_goals interval_cases j
    all_goals simp [tc1Drivers_eq, tc1Drivers, ha] at hd
    all_goals rcases hd with ⟨rfl, rfl⟩
    all_goals simp [tc1Rank, ha]

private theorem tc1Inputs_ready (p : TwiddleP) (T pass i : Nat)
    (table : CORTable) (hs : table.size = (activeRaw p).blocks.length)
    (hi : i < table.size) (hr : tc1Rank i = pass) :
    runInputs (activeRaw p) T (corMask table tc1Rank pass i) i =
      runInputs (activeRaw p) T (table.map some) i := by
  apply runInputs_congr
  intro j hj src port hd
  have hh := tc1Driver_ready p i (by omega) j hj src port hd
  have hsrc : src < table.size := by omega
  have hready : corReady tc1Rank pass i src := by
    unfold corReady; rw [← hr]; exact hh.2
  rw [corMask_get]
  simp [hready, hsrc]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem tc1Inputs_blocked (p : TwiddleP) (T pass i : Nat)
    (table : CORTable) (hs : table.size = (activeRaw p).blocks.length)
    (hi : i < table.size) (hr : pass < tc1Rank i) :
    runInputs (activeRaw p) T (corMask table tc1Rank pass i) i = none := by
  have hp0 : pass = 0 := by
    have hh : tc1Rank i ≤ 1 := by simp [tc1Rank]; split_ifs <;> omega
    omega
  subst pass
  cases ha : p.async
  · have hi' : i < 14 := by simpa [ha] using (show i < (activeRaw p).blocks.length by omega)
    interval_cases i
    all_goals simp [tc1Rank] at hr
    all_goals unfold runInputs
    all_goals rw [tc1Drivers_eq]
    all_goals simp [runPrim, activeRaw, ha, Prim.arity, tc1Drivers, List.range_succ,
      corMask_get, corReady, tc1Rank]
  · have hi' : i < 17 := by simpa [ha] using (show i < (activeRaw p).blocks.length by omega)
    interval_cases i
    all_goals simp [tc1Rank] at hr
    all_goals unfold runInputs
    all_goals rw [tc1Drivers_eq]
    all_goals simp [runPrim, activeRaw, ha, Prim.arity, tc1Drivers, List.range_succ,
      corMask_get, corReady, tc1Rank]

private theorem tc1Schedule (p : TwiddleP) (ins : Streams) (T : Nat) :
    runSchedule (activeRaw p) ins T = (tc1Values p ins T).map some := by
  let table := tc1Values p ins T
  let states := fun pass => corMask table tc1Rank pass 0
  have hs : table.size = (activeRaw p).blocks.length := by simp [table, tc1Values]
  have hmask2 : corMask table tc1Rank 2 0 = table.map some := by
    apply Array.ext
    · simp
    · intro i hi hj
      have hr : tc1Rank i < 2 := by simp [tc1Rank]; split_ifs <;> omega
      simp only [corMask, Array.getElem_map, Array.getElem_mapIdx, corReady, hr, true_or, ite_true]
  have h := runSchedule_of_scans (activeRaw p) ins T 2 states
    (by cases ha : p.async <;> simp [ha])
    (by simp [states, corMask_zero, hs])
    (by
      intro pass hp
      have hscan := corScan (activeRaw p) ins T table tc1Rank pass hs
        (tc1Equations p ins T)
        (tc1Inputs_ready p T pass · table hs)
        (tc1Inputs_blocked p T pass · table hs)
      have hchg : corChanged tc1Rank pass table.size = true := by
        apply decide_eq_true
        have he : pass = 0 ∨ pass = 1 := by omega
        rcases he with rfl | rfl
        · exact ⟨0, by cases ha : p.async <;> simp [hs, ha], by simp [tc1Rank]⟩
        · exact ⟨3, by cases ha : p.async <;> simp [hs, ha], by simp [tc1Rank]⟩
      rw [hchg] at hscan
      exact hscan)
    (by simp [states, hs])
    (by
      intro i hi
      have hit : i < table.size := by omega
      change ((corMask table tc1Rank 2 0)[i]!).isSome = true
      rw [hmask2]
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states, table, hmask2] using h

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem activeRaw_run (p : TwiddleP) (ins : Streams) (T : Nat) :
    (activeRaw p).run ins T = tc1Outputs p ins T := by
  rw [run_eq_schedule, tc1Schedule]
  have hcol : ∀ st : RunState,
      runCollect (activeRaw p) T st =
        if p.async then
          #[(st[3]!.bind (·[0]?)).getD (Array.replicate (T + 1) none),
            (st[4]!.bind (·[0]?)).getD (Array.replicate (T + 1) none),
            (st[5]!.bind (·[0]?)).getD (Array.replicate (T + 1) none),
            (st[16]!.bind (·[0]?)).getD (Array.replicate (T + 1) none)]
        else
          #[(st[3]!.bind (·[0]?)).getD (Array.replicate (T + 1) none),
            (st[4]!.bind (·[0]?)).getD (Array.replicate (T + 1) none),
            (st[5]!.bind (·[0]?)).getD (Array.replicate (T + 1) none)] := by
    intro st
    cases ha : p.async <;> simp [runCollect, activeRaw, ha,
      twMungeIn, twHalves, negRealPrim, twBusCreate2, twMungeOut,
      List.findIdx?_cons, List.range_succ]
  rw [hcol]
  cases ha : p.async <;> simp [tc1Values, activeRaw, ha, tc1Value, tc1Outputs, tc1At]

/-- Independent specification of `execute p ins T` without invoking `Netlist.run`. -/
def contract (p : TwiddleP) (ins : Streams) (T : Nat) : Except String Streams :=
  if p.nInputs = 0 then .ok #[] else .ok (tc1Outputs p ins T)

theorem complete_contract (p : TwiddleP) (ins : Streams) (T : Nat) :
    execute p ins T = contract p ins T := by
  by_cases h : p.nInputs = 0
  · simp [execute, generation_partition, h, contract, empty_run]
  · simp [execute, generation_partition, h, contract, activeRaw_run]

/-! ### Independent `-j` quarter-turn & butterfly arithmetic specification -/

def negRealOutput (p : TwiddleP) (b : Nat → Nat) (t : Nat) : TV :=
  busNegateOutput (List.replicate p.nInputs ⟨p.inputBitWidth, p.binPtIn, .saturate⟩)
    p.latencyS (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 0) t

@[simp] theorem negRealOutput_ty (p : TwiddleP) (b : Nat → Nat) (t : Nat) :
    (negRealOutput p b t).ty = { w := p.nInputs * p.inputBitWidth } := by
  have hwidth : (negRealOutput p b t).ty.w = p.nInputs * p.inputBitWidth := by
    simpa [negRealOutput, busNegateWidths] using
      busNegateOutput_width (List.replicate p.nInputs ⟨p.inputBitWidth, p.binPtIn, .saturate⟩)
        p.latencyS (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 0) t
  change ({ w := (negRealOutput p b t).ty.w } : Ty) = _
  rw [hwidth]

def bwoData (p : TwiddleP) (b : Nat → Nat) (t : Nat) : TV :=
  mungeOutput (List.replicate (2 * p.nInputs) p.inputBitWidth)
    (complexConjOutputOrder p.nInputs) .unsigned 0
    (delayed p.latencyS 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 1) t *
      2 ^ (p.nInputs * p.inputBitWidth) + (negRealOutput p b t).bits)

@[simp] theorem bwoData_ty (p : TwiddleP) (b : Nat → Nat) (t : Nat) :
    (bwoData p b t).ty = { w := 2 * p.nInputs * p.inputBitWidth } := by
  simp [bwoData, mungeOutput]

private theorem tc1Delay_value (ins : Streams) (T L : Nat)
    (src : Array (Option TV)) (ty : Ty) (x : Nat → Nat)
    (hx : ∀ s ≤ T, src[s]?.getD none = some ⟨ty, x s⟩) (t : Nat) (ht : t ≤ T) :
    ((tc1Delay ins T L src)[0]?.bind (·[t]?)).getD none =
      some ⟨ty, delayed L 0 x t⟩ := by
  by_cases hle : L ≤ t
  · simp [tc1Delay, runBlockStreams, show t < T + 1 by omega, hx t ht, hx (t - L) (by omega), delayed, hle]
  · simp [tc1Delay, runBlockStreams, show t < T + 1 by omega, hx t ht, delayed, hle]

private theorem tc1_widths_pos (n w : Nat) (hw : 0 < w) :
    ∀ v ∈ List.replicate (2 * n) w, 0 < v := by
  intro v hv
  simpa [(List.mem_replicate.mp hv).2] using hw

private theorem tc1MungeIn_value (p : TwiddleP) (hn : 0 < p.nInputs) (hw : 0 < p.inputBitWidth)
    (ins : Streams) (T t : Nat) (ht : t ≤ T) (v : TV)
    (hwidth : v.ty.w = 2 * p.nInputs * p.inputBitWidth)
    (hb : (ins[1]?.bind (·[t]?)).getD none = some v) :
    ((tc1MungeIn p ins T)[0]?.bind (·[t]?)).getD none =
      some (complexConjGrouped p.nInputs p.inputBitWidth v.bits) := by
  unfold tc1MungeIn twMungeIn
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  change ((Netlist.sem 64 (munge ⟨2 * p.nInputs, List.replicate (2 * p.nInputs) (p.inputBitWidth : ℤ),
    complexConjOrderIn p.nInputs, .unsigned, 0⟩) #[tc1At (tc1Input ins T 1) T 0] T)[0]?.bind (·[t]?)).getD none = _
  rw [← complexConjInputOrder_cast]
  have h := munge_positive_sem_value (List.replicate (2 * p.nInputs) p.inputBitWidth)
    (complexConjInputOrder p.nInputs) .unsigned 0 (by simp; omega) (tc1_widths_pos _ _ hw)
    (by simpa using complexConjInputOrder_valid p.nInputs)
    (by simp only [complexConjInput_selected_width]; positivity) (by simp; omega)
    64 T t #[tc1At (tc1Input ins T 1) T 0] v (by simpa using hwidth)
    (by simpa [tc1At, tc1Input, runBlockStreams, show t < T + 1 by omega] using hb) ht
  simpa [mungeParams, List.map_replicate, complexConjGrouped, ← List.map_eq_flatMap, Function.comp_def] using h

private theorem tc1Halves_value (p : TwiddleP) (hn : 0 < p.nInputs) (hw : 0 < p.inputBitWidth)
    (ins : Streams) (T t q : Nat) (ht : t ≤ T) (hq : q < 2) (v : TV)
    (hwidth : v.ty.w = 2 * p.nInputs * p.inputBitWidth)
    (hb : (ins[1]?.bind (·[t]?)).getD none = some v) :
    ((tc1Halves p ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{ w := p.nInputs * p.inputBitWidth }, complexConjHalf p.nInputs p.inputBitWidth v.bits q⟩ := by
  have hi : (tc1At (tc1MungeIn p ins T) T 0)[t]?.getD none =
      some (complexConjGrouped p.nInputs p.inputBitWidth v.bits) := by
    simpa [tc1At, run_sample_default] using tc1MungeIn_value p hn hw ins T t ht v hwidth hb
  unfold tc1Halves twHalves
  rw [run_lib_sample ins T _ _ 1 2 _ _ q t hq]
  have h := busExpandEqual_sem_value 2 (p.nInputs * p.inputBitWidth) 0 false (by omega)
    (by positivity) (by positivity) q 64 T t hq ht
    #[tc1At (tc1MungeIn p ins T) T 0]
    (complexConjGrouped p.nInputs p.inputBitWidth v.bits) (by simp [Nat.mul_assoc])
    (by simpa using hi)
  simpa [Nat.mul_comm, Int.mul_comm, complexConjHalf] using h

private theorem tc1MungeOut_value (p : TwiddleP) (hn : 0 < p.nInputs) (hw : 0 < p.inputBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (ins : Streams) (T : Nat) (tyB : Ty) (b : Nat → Nat)
    (hwidth : tyB.w = 2 * p.nInputs * p.inputBitWidth)
    (hb : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB, b s⟩)
    (t : Nat) (ht : t ≤ T) :
    ((tc1MungeOut p ins T)[0]?.bind (·[t]?)).getD none = some (bwoData p b t) := by
  have hdb : ((tc1Db p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{ w := p.nInputs * p.inputBitWidth },
        delayed p.latencyS 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 1) t⟩ := by
    apply tc1Delay_value (ht := ht)
    intro s hs
    simpa [tc1At, run_sample_default] using
      tc1Halves_value p hn hw ins T s 1 hs (by omega) ⟨tyB, b s⟩ hwidth (hb s hs)
  have hneg : ((tc1NegReal p ins T)[0]?.bind (·[t]?)).getD none = some (negRealOutput p b t) := by
    unfold tc1NegReal negRealPrim
    rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
    apply busNegate_uniform_sem_value p.nInputs p.inputBitWidth hn hw p.binPtIn hbp
      .saturate p.latencyS false 64 T t _ { w := p.nInputs * p.inputBitWidth }
      (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 0) ht rfl
    intro s hs
    simpa [tc1At, run_sample_default] using
      tc1Halves_value p hn hw ins T s 0 hs (by omega) ⟨tyB, b s⟩ hwidth (hb s hs)
  have hneg' : ((tc1NegReal p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{ w := p.nInputs * p.inputBitWidth }, (negRealOutput p b t).bits⟩ := by
    have hv : negRealOutput p b t = ⟨{ w := p.nInputs * p.inputBitWidth }, (negRealOutput p b t).bits⟩ := by
      cases htv : negRealOutput p b t with
      | mk ty bits =>
        have hty := negRealOutput_ty p b t
        simp [htv] at hty
        subst ty; rfl
    exact hneg.trans (congrArg some hv)
  have hpack : ((tc1Pack p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{ w := 2 * p.nInputs * p.inputBitWidth },
        delayed p.latencyS 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 1) t *
          2 ^ (p.nInputs * p.inputBitWidth) + (negRealOutput p b t).bits⟩ := by
    unfold tc1Pack twBusCreate2
    rw [run_lib_sample ins T _ _ 2 1 _ _ 0 t (by omega)]
    have h := busCreate_two_sem_value 64 T t
      #[tc1At (tc1Db p ins T) T 0, tc1At (tc1NegReal p ins T) T 0]
      ⟨{ w := p.nInputs * p.inputBitWidth },
        delayed p.latencyS 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 1) t⟩
      ⟨{ w := p.nInputs * p.inputBitWidth }, (negRealOutput p b t).bits⟩ ht
      (by simpa [tc1At, run_sample_default] using hdb)
      (by simpa [tc1At, run_sample_default] using hneg')
    simpa [show p.nInputs * p.inputBitWidth + p.nInputs * p.inputBitWidth = 2 * p.nInputs * p.inputBitWidth by ring] using h
  unfold tc1MungeOut twMungeOut
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  simp only [Bind.bind, Pure.pure, ← List.map_eq_flatMap, List.flatMap_map]
  change ((Netlist.sem 64 (munge ⟨2 * p.nInputs, List.replicate (2 * p.nInputs) (p.inputBitWidth : ℤ),
    complexConjOrderOut p.nInputs, .unsigned, 0⟩)
    #[tc1At (tc1Pack p ins T) T 0] T)[0]?.bind (·[t]?)).getD none = _
  rw [← complexConjOutputOrder_cast]
  have h := munge_positive_sem_value (List.replicate (2 * p.nInputs) p.inputBitWidth)
    (complexConjOutputOrder p.nInputs) .unsigned 0 (by simp; omega) (tc1_widths_pos _ _ hw)
    (by simpa using complexConjOutputOrder_valid p.nInputs)
    (by simp only [complexConjOutput_selected_width]; positivity) (by simp; omega)
    64 T t #[tc1At (tc1Pack p ins T) T 0]
    ⟨{ w := 2 * p.nInputs * p.inputBitWidth },
      delayed p.latencyS 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 1) t *
        2 ^ (p.nInputs * p.inputBitWidth) + (negRealOutput p b t).bits⟩
    (by simp)
    (by simpa [tc1At, run_sample_default] using hpack) ht
  simpa [mungeParams, List.map_replicate, bwoData, ← List.map_eq_flatMap, Function.comp_def] using h

/-- Typed input streams on ports `(ai, bi, sync_in[, en])` through horizon `T`. -/
structure InputPrefix (p : TwiddleP) (ins : Streams) (T : Nat)
    (tyA tyB tyS tyE : Ty) (a b : Nat → Nat) (sync en : Nat → Nat) : Prop where
  widthB : tyB.w = 2 * p.nInputs * p.inputBitWidth
  ai : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA, a s⟩
  bi : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB, b s⟩
  syncIn : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨tyS, sync s⟩
  enIn : p.async = true → ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none = some ⟨tyE, en s⟩

theorem execute_outputs_contract (p : TwiddleP) (hn : 0 < p.nInputs)
    (hw : 0 < p.inputBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (ins : Streams) (T : Nat) (tyA tyB tyS tyE : Ty) (a b sync en : Nat → Nat)
    (H : InputPrefix p ins T tyA tyB tyS tyE a b sync en) :
    ∃ outs, execute p ins T = .ok outs ∧
      outs.size = (if p.async then 4 else 3) ∧
      (∀ t ≤ T, (outs[0]?.bind (·[t]?)).getD none = some ⟨tyA, delayed p.latencyS 0 a t⟩) ∧
      (∀ t ≤ T, (outs[1]?.bind (·[t]?)).getD none = some (bwoData p b t)) ∧
      (∀ t ≤ T, (outs[2]?.bind (·[t]?)).getD none = some ⟨tyS, delayed p.latencyS 0 sync t⟩) ∧
      (p.async = true → ∀ t ≤ T,
        (outs[3]?.bind (·[t]?)).getD none = some ⟨tyE, delayed p.latencyS 0 en t⟩) := by
  refine ⟨tc1Outputs p ins T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [complete_contract, contract, Nat.ne_of_gt hn]
  · cases ha : p.async <;> simp [tc1Outputs, ha]
  · intro t ht
    have hd := tc1Delay_value ins T p.latencyS (tc1At (tc1Input ins T 0) T 0) tyA a
      (fun s hs => by simpa [tc1At, tc1Input, runBlockStreams, show s < T + 1 by omega] using H.ai s hs) t ht
    cases ha : p.async <;> simpa [tc1Outputs, tc1Port, tc1At, run_sample_default, runBlockStreams,
      show t < T + 1 by omega, ha] using hd
  · intro t ht
    have hm := tc1MungeOut_value p hn hw hbp ins T tyB b H.widthB H.bi t ht
    cases ha : p.async <;> simpa [tc1Outputs, tc1Port, tc1At, run_sample_default, runBlockStreams,
      show t < T + 1 by omega, ha] using hm
  · intro t ht
    have hd := tc1Delay_value ins T p.latencyS (tc1At (tc1Input ins T 2) T 0) tyS sync
      (fun s hs => by simpa [tc1At, tc1Input, runBlockStreams, show s < T + 1 by omega] using H.syncIn s hs) t ht
    cases ha : p.async <;> simpa [tc1Outputs, tc1Port, tc1At, run_sample_default, runBlockStreams,
      show t < T + 1 by omega, ha] using hd
  · intro ha t ht
    have hd := tc1Delay_value ins T p.latencyS (tc1At (tc1Input ins T 3) T 0) tyE en
      (fun s hs => by simpa [tc1At, tc1Input, runBlockStreams, show s < T + 1 by omega] using H.enIn ha s hs) t ht
    simpa [tc1Outputs, tc1Port, tc1At, run_sample_default, runBlockStreams, show t < T + 1 by omega, ha] using hd

/-! ### Per-lane `-j` quarter-turn rotation `(b_re, b_im) ↦ (b_im, negSat W b_re)` & butterfly -/

private theorem tc1_field_uniform (n w x q : Nat) (hq : q < n) :
    field (List.replicate n w) x q = x / 2 ^ ((n - (q + 1)) * w) % 2 ^ w := by
  unfold field
  rw [List.getD_replicate w hq, List.drop_replicate]
  simp [Nat.mul_comm]

private theorem tc1_mod_mul_div (x a b : Nat) (ha : 0 < a) :
    (x % (a * b)) / a = (x / a) % b := by
  rw [Nat.mod_mul, Nat.add_comm, Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha)]
  simp

private theorem tc1_slice_mod (x e k w : Nat) (h : e + w ≤ k) :
    (x % 2 ^ k) / 2 ^ e % 2 ^ w = x / 2 ^ e % 2 ^ w := by
  have hk : 2 ^ k = (2 : Nat) ^ e * 2 ^ (k - e) := by
    rw [← pow_add]; congr 1; omega
  rw [hk, tc1_mod_mul_div _ _ _ (by positivity)]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

private theorem tc1_chunk_left (n w x q : Nat) (hq : q < n) :
    field (List.replicate n w) (x / 2 ^ (n * w) % 2 ^ (n * w)) q =
      field (List.replicate (2 * n) w) x q := by
  have hq2 : q < 2 * n := by omega
  rw [tc1_field_uniform n w _ q hq, tc1_field_uniform (2 * n) w x q hq2]
  have hbound : (n - (q + 1)) * w + w ≤ n * w := by
    have h := Nat.mul_le_mul_right w (show n - (q + 1) + 1 ≤ n by omega)
    simpa [Nat.add_mul] using h
  rw [tc1_slice_mod _ _ _ _ hbound, Nat.div_div_eq_div_mul, ← pow_add]
  have hidx : 2 * n - (q + 1) = n + (n - (q + 1)) := by omega
  rw [hidx, Nat.add_mul]

private theorem tc1_chunk_right (n w x q : Nat) (hq : q < n) :
    field (List.replicate n w) (x % 2 ^ (n * w)) q =
      field (List.replicate (2 * n) w) x (n + q) := by
  have hq2 : n + q < 2 * n := by omega
  rw [tc1_field_uniform n w _ q hq, tc1_field_uniform (2 * n) w x (n + q) hq2]
  have hbound : (n - (q + 1)) * w + w ≤ n * w := by
    have h := Nat.mul_le_mul_right w (show n - (q + 1) + 1 ≤ n by omega)
    simpa [Nat.add_mul] using h
  rw [tc1_slice_mod _ _ _ _ hbound]
  have hidx : 2 * n - (n + q + 1) = n - (q + 1) := by omega
  rw [hidx]

private theorem tc1_join_left (n w a b q : Nat) (hq : q < n) (hb : b < 2 ^ (n * w)) :
    field (List.replicate (2 * n) w) (a * 2 ^ (n * w) + b) q =
      field (List.replicate n w) a q := by
  rw [← tc1_chunk_left n w _ q hq]
  rw [Nat.mul_comm a (2 ^ (n * w)), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hb, add_zero]
  rw [tc1_field_uniform n w _ q hq, tc1_field_uniform n w a q hq]
  apply tc1_slice_mod
  have h := Nat.mul_le_mul_right w (show n - (q + 1) + 1 ≤ n by omega)
  simpa [Nat.add_mul] using h

private theorem tc1_join_right (n w a b q : Nat) (hq : q < n) (hb : b < 2 ^ (n * w)) :
    field (List.replicate (2 * n) w) (a * 2 ^ (n * w) + b) (n + q) =
      field (List.replicate n w) b q := by
  rw [← tc1_chunk_right n w _ q hq]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hb]

private theorem tc1_in_even (n q : Nat) (hq : q < n) :
    (complexConjInputOrder n)[q]? = some (2 * q) := by
  unfold complexConjInputOrder
  rw [List.getElem?_append_left (by simpa using hq)]
  simp [hq]

private theorem tc1_in_odd (n q : Nat) (hq : q < n) :
    (complexConjInputOrder n)[n + q]? = some (2 * q + 1) := by
  unfold complexConjInputOrder
  rw [List.getElem?_append_right (by simp)]
  simp [hq]

private theorem tc1_flat_get (n offset q j : Nat) (hq : q < n) (hj : j < 2) :
    ((List.range n).flatMap (fun i => [i, offset + i]))[2 * q + j]? =
      some (if j = 0 then q else offset + q) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : ((List.range n).flatMap (fun i => [i, offset + i])).length = 2 * n := by
      simp [List.length_flatMap, List.map_const']; omega
    by_cases hqn : q < n
    · rw [List.getElem?_append_left (by rw [hlen]; omega)]; exact ih hqn
    · have heq : q = n := by omega
      subst q
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      interval_cases j <;> simp

private theorem tc1_half_real (n w x q : Nat) (hq : q < n) :
    field (List.replicate n w) (complexConjHalf n w x 0) q =
      field (List.replicate (2 * n) w) x (2 * q) := by
  have hh : complexConjHalf n w x 0 = (complexConjGrouped n w x).bits / 2 ^ (n * w) % 2 ^ (n * w) := by
    simp [complexConjHalf, field]
  have hi : q < (complexConjInputOrder n).length := by simp; omega
  have h := mungeOutput_field (List.replicate (2 * n) w) (complexConjInputOrder n) .unsigned 0 x q hi
  have ho := (List.getElem?_eq_some_iff.mp (tc1_in_even n q hq)).choose_spec
  rw [hh, tc1_chunk_left n w _ q hq]
  simpa [complexConjGrouped, munge_uniform_widths _ _ _ (complexConjInputOrder_valid n), ho] using h

private theorem tc1_half_imag (n w x q : Nat) (hq : q < n) :
    field (List.replicate n w) (complexConjHalf n w x 1) q =
      field (List.replicate (2 * n) w) x (2 * q + 1) := by
  have hh : complexConjHalf n w x 1 = (complexConjGrouped n w x).bits % 2 ^ (n * w) := by
    simp [complexConjHalf, field]
  have hi : n + q < (complexConjInputOrder n).length := by simp; omega
  have h := mungeOutput_field (List.replicate (2 * n) w) (complexConjInputOrder n) .unsigned 0 x (n + q) hi
  have ho := (List.getElem?_eq_some_iff.mp (tc1_in_odd n q hq)).choose_spec
  rw [hh, tc1_chunk_right n w _ q hq]
  simpa [complexConjGrouped, munge_uniform_widths _ _ _ (complexConjInputOrder_valid n), ho] using h

private theorem negRealOutput_fitted (p : TwiddleP) (b : Nat → Nat) (t : Nat) :
    (negRealOutput p b t).bits < 2 ^ (p.nInputs * p.inputBitWidth) := by
  let lanes := List.replicate p.nInputs (⟨p.inputBitWidth, p.binPtIn, .saturate⟩ : BusNegateLane)
  let x := fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 0
  let vs := (List.range lanes.length).map (fun i => busNegateLaneValue lanes p.latencyS x t i)
  have hf : Fits (vs.map fun v => (v.bits, v.ty.w)) := by
    intro pair hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact busNegateLaneValue_fitted lanes p.latencyS x t i
  have hc := concat_lt (vs.map fun v => (v.bits, v.ty.w)) hf
  have hlt : (negRealOutput p b t).bits < 2 ^ (negRealOutput p b t).ty.w := by
    simpa [negRealOutput, busNegateOutput, lanes, x, vs, List.map_map, Function.comp_def] using hc
  simpa only [negRealOutput_ty] using hlt

/-- Every output real slot `2*q` carries input imaginary slot `2*q+1` delayed by `latencyS`. -/
theorem bwoData_real_field (p : TwiddleP) (b : Nat → Nat) (t q : Nat) (hq : q < p.nInputs) :
    field (List.replicate (2 * p.nInputs) p.inputBitWidth) (bwoData p b t).bits (2 * q) =
      delayed p.latencyS 0
        (fun s => field (List.replicate (2 * p.nInputs) p.inputBitWidth) (b s) (2 * q + 1)) t := by
  have hi : 2 * q < (complexConjOutputOrder p.nInputs).length := by simp; omega
  have hout : (complexConjOutputOrder p.nInputs)[2 * q]? = some q := by
    simpa [complexConjOutputOrder] using tc1_flat_get p.nInputs p.nInputs q 0 hq (by omega)
  have h := mungeOutput_field (List.replicate (2 * p.nInputs) p.inputBitWidth)
    (complexConjOutputOrder p.nInputs) .unsigned 0
    (delayed p.latencyS 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 1) t *
      2 ^ (p.nInputs * p.inputBitWidth) + (negRealOutput p b t).bits) (2 * q) hi
  have ho := (List.getElem?_eq_some_iff.mp hout).choose_spec
  have hh : field (List.replicate (2 * p.nInputs) p.inputBitWidth) (bwoData p b t).bits (2 * q) =
      field (List.replicate (2 * p.nInputs) p.inputBitWidth)
        (delayed p.latencyS 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 1) t *
          2 ^ (p.nInputs * p.inputBitWidth) + (negRealOutput p b t).bits) q := by
    simpa [bwoData, munge_uniform_widths _ _ _ (complexConjOutputOrder_valid p.nInputs), ho] using h
  rw [hh, tc1_join_left _ _ _ _ q hq (negRealOutput_fitted p b t)]
  by_cases ht : p.latencyS ≤ t
  · simp [delayed, ht, tc1_half_imag p.nInputs p.inputBitWidth (b (t - p.latencyS)) q hq]
  · simp [delayed, ht, field]

/-- Every output imaginary slot `2*q+1` carries the saturating signed negation of input real slot `2*q`
delayed by `latencyS`. -/
theorem bwoData_imag_field (p : TwiddleP) (b : Nat → Nat) (t q : Nat) (hq : q < p.nInputs) :
    field (List.replicate (2 * p.nInputs) p.inputBitWidth) (bwoData p b t).bits (2 * q + 1) =
      delayed p.latencyS 0 (fun s => toBits p.inputBitWidth (fit .saturate true p.inputBitWidth
        (-ofBits true p.inputBitWidth
          (field (List.replicate (2 * p.nInputs) p.inputBitWidth) (b s) (2 * q))))) t := by
  have hi : 2 * q + 1 < (complexConjOutputOrder p.nInputs).length := by simp; omega
  have hout : (complexConjOutputOrder p.nInputs)[2 * q + 1]? = some (p.nInputs + q) := by
    simpa [complexConjOutputOrder] using tc1_flat_get p.nInputs p.nInputs q 1 hq (by omega)
  have h := mungeOutput_field (List.replicate (2 * p.nInputs) p.inputBitWidth)
    (complexConjOutputOrder p.nInputs) .unsigned 0
    (delayed p.latencyS 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 1) t *
      2 ^ (p.nInputs * p.inputBitWidth) + (negRealOutput p b t).bits) (2 * q + 1) hi
  have ho := (List.getElem?_eq_some_iff.mp hout).choose_spec
  have hh : field (List.replicate (2 * p.nInputs) p.inputBitWidth) (bwoData p b t).bits (2 * q + 1) =
      field (List.replicate (2 * p.nInputs) p.inputBitWidth)
        (delayed p.latencyS 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 1) t *
          2 ^ (p.nInputs * p.inputBitWidth) + (negRealOutput p b t).bits) (p.nInputs + q) := by
    simpa [bwoData, munge_uniform_widths _ _ _ (complexConjOutputOrder_valid p.nInputs), ho] using h
  rw [hh, tc1_join_right _ _ _ _ q hq (negRealOutput_fitted p b t)]
  have hlen : q < (List.replicate p.nInputs (⟨p.inputBitWidth, p.binPtIn, .saturate⟩ : BusNegateLane)).length := by
    simpa using hq
  have hneg := busNegateOutput_field (List.replicate p.nInputs ⟨p.inputBitWidth, p.binPtIn, .saturate⟩)
    p.latencyS (fun s => complexConjHalf p.nInputs p.inputBitWidth (b s) 0) t q hlen
  simpa [negRealOutput, busNegateWidths, busNegateLaneBits, hq,
    tc1_half_real p.nInputs p.inputBitWidth _ q hq] using hneg

/-- Decoded signed `-j` quarter-turn rotation `(b_re, b_im) ↦ (b_im, fit .saturate (-b_re))`
on lane `q` after pipeline latency `latencyS`. -/
theorem quarter_turn_lane_decoded (p : TwiddleP) (hw : 0 < p.inputBitWidth)
    (b : Nat → Nat) (t q : Nat) (hq : q < p.nInputs) (ht : p.latencyS ≤ t) :
    let w := p.inputBitWidth
    let ws := List.replicate (2 * p.nInputs) w
    let bRe := ofBits true w (field ws (b (t - p.latencyS)) (2 * q))
    let bIm := ofBits true w (field ws (b (t - p.latencyS)) (2 * q + 1))
    let outRe := ofBits true w (field ws (bwoData p b t).bits (2 * q))
    let outIm := ofBits true w (field ws (bwoData p b t).bits (2 * q + 1))
    outRe = bIm ∧ outIm = fit .saturate true w (-bRe) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [bwoData_real_field p b t q hq, delayed_of_le 0 _ ht]
  · rw [bwoData_imag_field p b t q hq, delayed_of_le 0 _ ht]
    exact ofBits_toBits_fit_signed .saturate p.inputBitWidth _ hw

/-- Integer complex pair `(re, im)` with exact `-j` multiplication `mulNegJ (re, im) = (im, -re)`
and radix-2 butterfly `(a + (-j)·b, a - (-j)·b)`. -/
def mulNegJ (z : Int × Int) : Int × Int := (z.2, -z.1)

def butterflyNegJ (a b : Int × Int) : (Int × Int) × (Int × Int) :=
  let bw := mulNegJ b
  ((a.1 + bw.1, a.2 + bw.2), (a.1 - bw.1, a.2 - bw.2))

/-- Decode the packed ports before the butterfly's add/subtract stage.
The twiddle provides its two operands, including the one-LSB saturation
correction at the signed minimum. -/
def ButterflyContract (p : TwiddleP) (result : Except String Streams)
    (a b : Nat → Nat) (t q : Nat) : Prop :=
    let w := p.inputBitWidth
    let ws := List.replicate (2 * p.nInputs) w
    let aVec := (ofBits true w (field ws (a (t - p.latencyS)) (2 * q)),
                 ofBits true w (field ws (a (t - p.latencyS)) (2 * q + 1)))
    let bVec := (ofBits true w (field ws (b (t - p.latencyS)) (2 * q)),
                 ofBits true w (field ws (b (t - p.latencyS)) (2 * q + 1)))
    ∃ outs aoVal bwoVal,
      result = .ok outs ∧
      (outs[0]?.bind (·[t]?)).getD none = some aoVal ∧
      (outs[1]?.bind (·[t]?)).getD none = some bwoVal ∧
      (let aoVec := (ofBits true w (field ws aoVal.bits (2 * q)),
                     ofBits true w (field ws aoVal.bits (2 * q + 1)))
       let bwVec := (ofBits true w (field ws bwoVal.bits (2 * q)),
                     ofBits true w (field ws bwoVal.bits (2 * q + 1)))
       aoVec = aVec ∧
       bwVec = (bVec.2, fit .saturate true w (-bVec.1)) ∧
       (bVec.1 = -(2 : Int) ^ (w - 1) → bwVec.2 = (2 : Int) ^ (w - 1) - 1) ∧
       (bVec.1 ≠ -(2 : Int) ^ (w - 1) →
         ((aoVec.1 + bwVec.1, aoVec.2 + bwVec.2),
          (aoVec.1 - bwVec.1, aoVec.2 - bwVec.2)) = butterflyNegJ aVec bVec))

/-- Complete `-j` quarter-turn butterfly contract on the executed netlist outputs `(ao, bwo)`:
away from the signed minimum `b_re = -2^(W-1)`, the decoded `(ao, bwo)` lane pair forms the
exact algebraic `-j` butterfly `(a + (-j)·b, a - (-j)·b)`, and at the signed minimum `-b_re`
saturates to `+2^(W-1) - 1`. -/
theorem quarter_turn_butterfly_contract (p : TwiddleP) (hn : 0 < p.nInputs)
    (hw : 0 < p.inputBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (ins : Streams) (T : Nat) (tyA tyB tyS tyE : Ty) (a b sync en : Nat → Nat)
    (H : InputPrefix p ins T tyA tyB tyS tyE a b sync en)
    (t q : Nat) (ht : t ≤ T) (hlat : p.latencyS ≤ t) (hq : q < p.nInputs) :
    ButterflyContract p (execute p ins T) a b t q := by
  unfold ButterflyContract
  obtain ⟨outs, hexec, _, hao, hbwo, _, _⟩ :=
    execute_outputs_contract p hn hw hbp ins T tyA tyB tyS tyE a b sync en H
  refine ⟨outs, ⟨tyA, delayed p.latencyS 0 a t⟩, bwoData p b t, hexec, hao t ht, hbwo t ht, ?_⟩
  dsimp only
  have haoEq : delayed p.latencyS 0 a t = a (t - p.latencyS) := delayed_of_le 0 a hlat
  have hrot := quarter_turn_lane_decoded p hw b t q hq hlat
  dsimp only at hrot
  refine ⟨by simp [haoEq], Prod.ext hrot.1 hrot.2, ?_, fun hnotmin => ?_⟩
  · intro rail
    rw [hrot.2, rail]
    have hp : (0 : Int) < 2 ^ (p.inputBitWidth - 1) := by positivity
    simp only [fit, lo, hi, ↓reduceIte]
    omega
  have hrange := ofBits_signed_bounds p.inputBitWidth
    (field (List.replicate (2 * p.nInputs) p.inputBitWidth) (b (t - p.latencyS)) (2 * q)) hw (by
          rw [tc1_field_uniform _ _ _ _ (by omega)]
          exact Nat.mod_lt _ (Nat.two_pow_pos _))
  have hfit : fit .saturate true p.inputBitWidth
      (-ofBits true p.inputBitWidth
        (field (List.replicate (2 * p.nInputs) p.inputBitWidth) (b (t - p.latencyS)) (2 * q))) =
      -ofBits true p.inputBitWidth
        (field (List.replicate (2 * p.nInputs) p.inputBitWidth) (b (t - p.latencyS)) (2 * q)) := by
    unfold fit lo hi
    simp only [↓reduceIte]
    have h1 : -(2 : Int) ^ (p.inputBitWidth - 1) <
        ofBits true p.inputBitWidth
          (field (List.replicate (2 * p.nInputs) p.inputBitWidth) (b (t - p.latencyS)) (2 * q)) := by
      omega
    omega
  simp [haoEq, hrot.1, hrot.2, hfit, butterflyNegJ, mulNegJ]

/-- Relational behavioral contract covering both `nInputs = 0` (empty drawing) and
`0 < nInputs` (exact clocked `-j` quarter-turn netlist execution). -/
def OutcomeContract (p : TwiddleP) (ins : Streams) (T : Nat)
    (result : Except String Streams) : Prop :=
  (p.nInputs = 0 ∧ result = .ok #[]) ∨
  (0 < p.nInputs ∧ result = .ok (tc1Outputs p ins T) ∧
    (0 < p.inputBitWidth → p.binPtIn ≤ p.inputBitWidth →
      ∀ tyA tyB tyS tyE a b sync en,
        InputPrefix p ins T tyA tyB tyS tyE a b sync en →
        (∀ t ≤ T, (tc1Outputs p ins T)[0]?.bind (·[t]?) = some (some ⟨tyA, delayed p.latencyS 0 a t⟩)) ∧
        (∀ t ≤ T, (tc1Outputs p ins T)[1]?.bind (·[t]?) = some (some (bwoData p b t))) ∧
        (∀ t ≤ T, (tc1Outputs p ins T)[2]?.bind (·[t]?) = some (some ⟨tyS, delayed p.latencyS 0 sync t⟩)) ∧
        (p.async = true → ∀ t ≤ T,
          (tc1Outputs p ins T)[3]?.bind (·[t]?) = some (some ⟨tyE, delayed p.latencyS 0 en t⟩)) ∧
        (∀ t q, t ≤ T → p.latencyS ≤ t → q < p.nInputs → ButterflyContract p result a b t q)))

/-- Principal certified behavioral theorem for `twiddle_coeff_1` (audited in `Axioms.lean`). -/
theorem relational_complete_contract (p : TwiddleP) (ins : Streams) (T : Nat) :
    OutcomeContract p ins T (execute p ins T) := by
  rw [complete_contract]
  by_cases hz : p.nInputs = 0
  · exact Or.inl ⟨hz, by simp [contract, hz]⟩
  · have hn : 0 < p.nInputs := Nat.pos_of_ne_zero hz
    refine Or.inr ⟨hn, by simp [contract, hz], ?_⟩
    intro hw hbp tyA tyB tyS tyE a b sync en H
    obtain ⟨outs, hexec, _, hao, hbwo, hsync, hen⟩ :=
      execute_outputs_contract p hn hw hbp ins T tyA tyB tyS tyE a b sync en H
    rw [complete_contract, contract, ite_eq_right hz] at hexec
    cases hexec
    have liftOpt : ∀ (arr : Streams) (idx t : Nat) (v : TV),
        idx < arr.size → (arr[idx]?.bind (·[t]?)).getD none = some v →
        arr[idx]?.bind (·[t]?) = some (some v) := by
      intro arr idx t v hidx hget
      rw [Array.getElem?_eq_getElem hidx] at hget ⊢
      cases hcell : arr[idx][t]? with
      | none => simp [hcell] at hget
      | some ov => simp [hcell] at hget ⊢; exact hget
    have hsize : (tc1Outputs p ins T).size = if p.async then 4 else 3 := by
      cases ha : p.async <;> simp [tc1Outputs, ha]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; exact liftOpt _ 0 t _ (by rw [hsize]; split <;> omega) (hao t ht)
    · intro t ht; exact liftOpt _ 1 t _ (by rw [hsize]; split <;> omega) (hbwo t ht)
    · intro t ht; exact liftOpt _ 2 t _ (by rw [hsize]; split <;> omega) (hsync t ht)
    · intro ha t ht; exact liftOpt _ 3 t _ (by rw [hsize, ite_eq_left ha]; omega) (hen ha t ht)
    · rw [← complete_contract]
      exact quarter_turn_butterfly_contract p hn hw hbp ins T tyA tyB tyS tyE a b sync en H

def maskDefaults : TwiddleP := { nInputs := 0 }
def initializerFallbacks : TwiddleP := { nInputs := 2 }

theorem mask_default_success : twiddleCoeff1 maskDefaults = .ok emptyDrawing :=
  generated_empty maskDefaults rfl

theorem initializer_fallback_active :
    twiddleCoeff1 initializerFallbacks = .ok (activeRaw initializerFallbacks) :=
  generated_active initializerFallbacks (by decide)

end Casper.Blocks.TwiddleCoeffOne

namespace Casper.Blocks.TwiddleCoeffOne
namespace Simulink
open Casper.Simulink
open Casper.HW Casper.HW.Netlist

variable (p : TwiddleP) (ty : Ty)

-- Populated interface. The zero-lane mask emits no drawing (see generated_empty).
def inputs : Ports :=
  join (bus Bool ty) (bus (PLift (p.async = true)) flagTy)

def outputs := inputs

def encode (x : Casper.Simulink.Stream (inputs p ty)) (t : Nat) : Bridge.Bank :=
  let base := #[Bridge.history (fun s => (x s).tv (.inl false)) t,
    Bridge.history (fun s => (x s).tv (.inl true)) t,
    Bridge.history (fun s => ⟨flagTy, (x s).sync.toNat⟩) t]
  if h : p.async then base.push (Bridge.history (fun s => (x s).tv (.inr ⟨h⟩)) t)
  else base

def decode (t : Nat) (ys : Bridge.Bank) : PortFrame (outputs p ty) :=
  ⟨fun i => Bridge.unpack _ (Bridge.read ys (Sum.elim Bool.toNat (fun _ => 3) i) t),
    ((Bridge.read ys 2 t).map TV.bits).getD 0 != 0⟩

def block : SimulinkBlock (inputs p ty) (outputs p ty) :=
  ⟨fun x t => decode p ty t ((execute p (encode p ty x t) t).toOption.getD #[])⟩

theorem spec : Spec (block p ty) (fun x t =>
    decode p ty t ((contract p (encode p ty x t) t).toOption.getD #[])) := by
  intro x
  funext t
  exact congrArg (fun ys => decode p ty t (ys.toOption.getD #[]))
    (complete_contract p (encode p ty x t) t)

theorem sync (hn : 0 < p.nInputs) :
    SyncContract (block p ty) p.latencyS := by
  have hnz : p.nInputs ≠ 0 := Nat.ne_of_gt hn
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  have hsyncIn : ∀ s ≤ t, ((encode p ty x t)[2]?.bind (·[s]?)).getD none =
      some ⟨flagTy, (x s).sync.toNat⟩ := by
    intro s hs
    unfold encode
    split <;> simp [Bridge.history, show s < t + 1 by omega]
  have hd := tc1Delay_value (encode p ty x t) t p.latencyS
    (tc1At (tc1Input (encode p ty x t) t 2) t 0) flagTy (fun s => (x s).sync.toNat)
    (fun s hs => by simpa [tc1At, tc1Input, runBlockStreams, show s < t + 1 by omega] using hsyncIn s hs)
    t le_rfl
  have hout2 : Bridge.read (tc1Outputs p (encode p ty x t) t) 2 t =
      some ⟨flagTy, delayed p.latencyS 0 (fun s => (x s).sync.toNat) t⟩ := by
    cases ha : p.async <;> simpa [Bridge.read, tc1Outputs, tc1Port, tc1At, run_sample_default, runBlockStreams,
      show t < t + 1 by omega, ha] using hd
  change (((Bridge.read ((execute p (encode p ty x t) t).toOption.getD #[]) 2 t).map TV.bits).getD 0 != 0) = _
  rw [complete_contract, contract, ite_eq_right hnz]
  change (((Bridge.read (tc1Outputs p (encode p ty x t) t) 2 t).map TV.bits).getD 0 != 0) = _
  rw [hout2]
  by_cases hle : p.latencyS ≤ t
  · simp [delayed, hle, shift, pulses]
  · simp [delayed, hle, shift]

end Simulink
end Casper.Blocks.TwiddleCoeffOne
