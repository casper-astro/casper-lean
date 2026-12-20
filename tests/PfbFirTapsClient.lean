import CasperLean.Candidates

namespace Casper.PfbFirTaps.Client

-- The public umbrella exposes the exhaustive request contract with its real type.
example (raw : RawConfig) : SourceContract raw (plan raw) :=
  configuration_coverage raw

-- A caller supplies source-domain inputs, never a child-correctness hypothesis.
example (raw : RawConfig) (hf : floatEnabled raw.floatingPoint = false)
    (ha : SourceAdmissible raw) (x : History) (t : Nat) :
    execute (resolve raw) x t = specification (resolve raw) x t :=
  (source_fixed_complete raw hf ha x t).2.1

example (raw : RawConfig) (hf : floatEnabled raw.floatingPoint = true)
    (ha : SourceAdmissible raw) (x : History) (t : Nat) :
    plan raw = .floating (resolve raw) (normalizeFloat raw) ∧
    allSlicesPositive (drawPfbFirTaps (resolve raw) (normalizeFloat raw)) :=
  ⟨(source_float_complete raw hf ha x t).1, (source_float_complete raw hf ha x t).2.1⟩

example (c : Resolved) (x : History) (t : Nat) (ht : 0 < c.taps)
    (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    execute c x t = specification c x t :=
  (complete_contract c x ht hd hc t).1

example (c : Resolved) (x : History) (o1 o2 : CollisionOracle) (t : Nat) (ht : 0 < c.taps) :
    executeFrameWithOracle c x o1 t = executeFrameWithOracle c x o2 t :=
  ram_collision_oracle_invariant c x o1 o2 t ht

example (c : Resolved) (x : History) (t : Nat) :
    syncExec c x t = syncSpec c x t ∧ syncExecInit c x t = syncSpec c x t :=
  ⟨sync_contract c x t, sync_init_contract c x t⟩

example (r : Resolved) (phase : Nat → Nat) (t : Nat) :
    selectedReadAddress r phase t = phase t :=
  bank_selection_aligned r phase t

example (c : Resolved) (x : History) (t lane : Nat)
    (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) (hl : lane < components c) :
    signedDecode (outputWidth c)
      (fieldBits (outputWidth c) (components c) lane (arithmeticSpec c x t)) =
      laneSumSpec c x t lane :=
  packed_output_lane_decodes_exactly c x t lane hd hc hl

example (c : Resolved) (x : History) (t : Nat) (ht : 0 < c.taps) :
    executePacket c x (t + totalLatency c) = some (referencePacket c x t) :=
  output_identity c x t ht

example (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) (he : enabled c x t = true) :
    (execute c x (t + totalLatency c)).dout = some (arithmeticSpec c x t) ∧
      (c.asyncMode = true → (execute c x (t + totalLatency c)).dvalid = some true) :=
  output_progress c x t ht he

example (c : Resolved) (ht : 0 < c.taps) (hd : 0 < syncLength c) :
    ∃ t, (execute c witnessInput t).syncOut = some true :=
  productive_sync_witness c ht hd

example (r : Resolved) (f : FloatRequest) (ht : 0 < r.taps) (hs : 0 < r.streams) :
    allSlicesPositive (drawPfbFirTaps r f) ∧
    (∀ b ∈ (drawPfbFirTaps r f).nodes, b.ref ≠ "casper_library_misc/fixed_to_float") ∧
    "dout" ∈ nodeNames (drawPfbFirTaps r f) :=
  ⟨drawing_slices_positive r f,
   drawing_never_instantiates_fixed_to_float r f,
   (drawing_public_and_routing_contract r f ht hs).2.2.2.2.1⟩

example (c : Resolved) (x : History) (t₀ : Nat)
    (ha : c.asyncMode = true) (ht : 1 < c.taps)
    (hidle : (x t₀).sync = true ∧ (x t₀).en = false)
    (hrun : ∀ k, k < depth c * (c.taps - 1) →
      (x (t₀ + 1 + k)).sync = false ∧ (x (t₀ + 1 + k)).en = true) :
    (execute c x (t₀ + depth c * (c.taps - 1) + totalLatency c)).syncOut = some true ∧
    phaseExec c x (t₀ + depth c * (c.taps - 1) + 1) = 0 :=
  ⟨(idle_sync_fires_in_phase c x t₀ ha ht hidle hrun).2.2.2.2.1,
   (idle_sync_fires_in_phase c x t₀ ha ht hidle hrun).2.2.2.2.2.2.2⟩

example : ¬ FloatRouted 427 :=
  fixed_to_float_output_unreachable

end Casper.PfbFirTaps.Client
