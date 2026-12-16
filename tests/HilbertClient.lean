import CasperLean.Candidates

/-! A downstream consumer of the pending Hilbert API. All examples use the
public candidate entry point and the exported contracts. They introduce no
alternative resolver, arithmetic implementation, or pipeline runner. -/
namespace Casper.Blocks.HilbertFamily.Client

#check family_fixed_contract
#check family_single_contract
#check family_custom_contract
#check Resolved.configuration_partition
#check Resolved.live_configuration_partition
#check Graph.fixed_graph_contract
#check Graph.float_graph_contract
#check resolved_graph_execution

-- Successful resolution supplies genuine positive dimensions and exact guards.
example (p : Parameters) (c : Config) (h : resolve p = .circuit c) :
    0 < c.lanes ∧ 0 < c.width :=
  (Resolved.positive_dimensions p c h).2.2

example (p : Parameters) (c : Config) :
    resolve p = .circuit c ↔ Resolved.CircuitGuards p ∧ Resolved.CircuitFields p c :=
  Resolved.successful_iff p c

example (p : Parameters) (c : Config) (h : resolve p = .circuit c) :
    c.misc = true ↔ p.misc = "on" := Resolved.exact_misc_flag p c h

-- A smallest supported custom format.
example (n a : Nat) (hn : 0 < n) (unusedConvLatency : Int) :
    ∃ p, resolve p = .circuit ⟨n, 4, 0, .custom, 2, 2, a, 0, false⟩ ∧
      p.convLatency = unusedConvLatency :=
  Resolved.every_positive_custom_class n 2 2 a unusedConvLatency hn
    (by decide) (by decide) false

-- The graph interpreter connects to the public run for every successful input.
example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (x : History (Frame (Component c.mode) c.lanes)) (m : History α) (t : Nat) :
    runGraph c x m t = run c x m t := resolved_graph_execution p c hc x m t

-- A consumer can combine graph refinement, numerical correctness, timing,
-- and misc delivery without unfolding any implementation definition.
example (c : Config) (hn : c.lanes ≠ 0) (hm : c.misc = true)
    (x : History (Frame Int c.lanes)) (m : History α)
    (legal : ∀ s v, x s = some v → FrameLegal (halfRange (c.width-1)) v)
    (s : Nat) (v : Frame Int c.lanes) (u : α) (hx : x s = some v) (hu : m s = some u) :
    runGraph { c with mode := .fixed } x m (s+c.addLatency+c.convLatency) =
      (some (fixedFormula (halfRange (c.width-1)) v), some u) := by
  exact (graph_execution_bridge { c with mode := .fixed } hn x m
    (s+c.addLatency+c.convLatency)).trans (joint_fixed_delivery c hn hm x m legal s v u hx hu)

example (c : Config) (hn : c.lanes ≠ 0) (hm : c.misc = true)
    (x : History (Frame Float.Value c.lanes)) (m : History α)
    (s : Nat) (v : Frame Float.Value c.lanes) (u : α)
    (hx : x s = some v) (hu : m s = some u) :
    runGraph { c with mode := .single } x m (s+c.addLatency) =
      (some (executeFloat (floatFormat c) v), some u) := by
  exact (graph_execution_bridge { c with mode := .single } hn x m
    (s+c.addLatency)).trans (joint_single_delivery c hn hm x m s v u hx hu)

example (c : Config) (hn : c.lanes ≠ 0) (hm : c.misc = true)
    (x : History (Frame Float.Value c.lanes)) (m : History α)
    (s : Nat) (v : Frame Float.Value c.lanes) (u : α)
    (hx : x s = some v) (hu : m s = some u) :
    runGraph { c with mode := .custom } x m (s+c.addLatency) =
      (some (executeFloat (floatFormat c) v), some u) := by
  exact (graph_execution_bridge { c with mode := .custom } hn x m
    (s+c.addLatency)).trans (joint_float_delivery c hn hm x m s v u hx hu)

example (c : Config) (x : History α) (t : Nat) :
    Graph.miscHistory c x t = sideband c x t := Graph.misc_history_bridge c x t

example (c : Config) (hn : c.lanes = 0)
    (x : History (Frame (Component c.mode) c.lanes)) (m : History α) (t : Nat) :
    run c x m t = (none, none) := empty_family_contract c hn x m t

-- These facts read the generated drawing's actual wires, including the
-- noncommutative odd-imaginary subtraction and the output permutation.
example (c : Config) (hn : c.lanes ≠ 0) :
    Graph.incoming (wires c) (arithmeticName c "sub_odd_imag/1") = some "bus_expand_b/1" ∧
    Graph.incoming (wires c) (arithmeticName c "sub_odd_imag/2") = some "bus_expand_a/1" :=
  ⟨(Graph.subtraction_input_ports c hn).1, (Graph.subtraction_input_ports c hn).2.1⟩

example (c : Config) (hn : c.lanes ≠ 0) :
    Graph.wiredOutputPermutation (Graph.drawing c) = some [0, 2, 3, 1] :=
  Graph.source_output_permutation c hn

example (g : Graph.Drawing) (x : Frame Int n) (name : String)
    (h : Graph.incoming g.edges (name ++ "/1") = none) :
    Graph.mungeAt g x name = none := Graph.missing_input_rejected g x name h

-- Source-clock identity is independent of whether two payloads are equal.
example (c : Config) (hn : c.lanes ≠ 0)
    (x : History (Frame Int c.lanes))
    (legal : ∀ s v, x s = some v → FrameLegal (halfRange (c.width-1)) v)
    (t u : Nat) (e f : Event (Outputs Int c.lanes))
    (he : evalFixedTagged c x t = some e) (hf : evalFixedTagged c x u = some f)
    (hs : e.sourceClock = f.sourceClock) : t = u :=
  tagged_fixed_no_duplication c hn x legal t u e f he hf hs

example (z : Int) : HalfEven z (roundHalf z) := round_half_contract z

example : convertFixed 8 15 = 7 := positive_difference_saturates 8 (by decide)

example : Float.add Float.Format.single (Float.one Float.Format.single)
    (Float.one Float.Format.single) = Float.one Float.Format.single :=
  Float.single_one_add_one

example : Float.add Float.witnessFormat (.finite 14) (.finite 14) = .finite 14 :=
  Float.custom_subnormal_and_overflow_witnesses.2.1

example : Mask.initializeMask Mask.cold [] =
    .live ⟨1,18,17,.fixed,8,24,1,1,false⟩ (Mask.save false Mask.cold.hashcell (Mask.key [])) :=
  Mask.direct_off_default

example (p : Parameters) (hf : p.floatingPoint = 1) (ht : p.floatType ≠ 2) :
    p.nInputs.toNat * (resolvedWidth p).toNat = p.nInputs.toNat * 32 :=
  (Resolved.single_bus_dimensions p hf ht).2.1

example (c : Config) (custom : Bool) :
    Drawing.project (Drawing.hierarchy c custom) = Graph.drawing c :=
  Drawing.hierarchy_projection c custom

example (parent name ref : String) (found : List Mask.Match)
    (link : Rat → Mask.Link) (force : Bool) (h : Rat)
    (hkeep : Mask.reuse parent name ref found link force = .keep h)
    (existing lib updates : Mask.ParamMap) (q : String)
    (hom : ∀ kv ∈ updates, kv.1 ≠ q) :
    (Mask.reuseParams parent name ref found link force existing lib updates).map (·.lookup q) =
      some (existing.lookup q) :=
  Mask.reuse_preserves_omitted parent name ref found link force h hkeep existing lib updates q hom

example (rest : List Drawing.ChildCall) (parentSaved : Mask.Saved) :
    let badAddsub : Drawing.ChildCall :=
      ⟨.addsub, Mask.cold, [], fun _ => Mask.num (-1), ⟨[], []⟩, ⟨[], []⟩⟩
    Drawing.runChildren [] (badAddsub :: rest) parentSaved = .failed .addsub [] :=
  Drawing.short_circuit_witness rest parentSaved

end Casper.Blocks.HilbertFamily.Client
