import CasperLean.Blocks.FftFamilyContract

/-!
Total descendant classification in the pinned parent's construction order.
Every failure retains the complete accepted child outcome. Readiness is proved
equivalent to an inhabited source-matching Network, not assumed as a property
of desired outputs. The direct-child table extracts actual resolver outputs;
outside generated indices it repeats its existing first resolved child.
-/
namespace Casper.FftFamily

theorem direct_ready_for_children (p : Parameters) (ready : FreshReady p)
    (resolved : FftDirectFamily.resolveSource
      (FftDirectFamily.activeContext (directParameters p)) (directParameters p) =
        .stages .ready) :
    FftDirectFamily.ReadyForChildren (directParameters p) := by
  have validated : FftDirectFamily.Dimensions (directParameters p) ∧
      FftDirectFamily.BusFits (directParameters p) ∧
      FftDirectFamily.firstInvalidMultiplier
        (FftDirectFamily.normalizedMultiplierSpec (directParameters p)) = none := by
    unfold FftDirectFamily.resolveSource FftDirectFamily.buildRequest at resolved
    by_cases dim : FftDirectFamily.Dimensions (directParameters p)
    · by_cases fits : FftDirectFamily.BusFits (directParameters p)
      · cases spec : FftDirectFamily.firstInvalidMultiplier
            (FftDirectFamily.normalizedMultiplierSpec (directParameters p)) with
        | none => exact ⟨dim, fits, rfl⟩
        | some k => simp [FftDirectFamily.activeContext, dim, fits, spec,
            show (directParameters p).fftSize ≠ 0 from ne_of_gt ready.1] at resolved
      · simp [FftDirectFamily.activeContext, dim, fits,
            show (directParameters p).fftSize ≠ 0 from ne_of_gt ready.1] at resolved
    · simp [FftDirectFamily.activeContext, dim,
            show (directParameters p).fftSize ≠ 0 from ne_of_gt ready.1] at resolved
  refine ⟨ready.1, ready.2.2.1, ?_, validated⟩
  rcases ready.2.2.2.2.1 with dynamic | available
  · exact Or.inl dynamic
  · right
    cases hardcoded : p.hardcodeShifts with
    | false =>
        simp [directParameters, directShifts, hardcoded, FftDirectFamily.stageCount]
    | true =>
        have positive := ready.1
        have below := ready.2.1
        have splitSize : (gap p).toNat + p.nInputs.toNat = p.fftSize.toNat := by
          unfold gap
          omega
        have remaining : p.nInputs.toNat ≤ p.shiftSchedule.length - (gap p).toNat := by
          omega
        simp [directParameters, directShifts, hardcoded, FftDirectFamily.stageCount,
          List.length_take, List.length_drop, Nat.min_eq_left remaining]

theorem direct_alias_free (p : Parameters) (ready : FreshReady p) :
    FftDirectFamily.AliasFreeInterface (directParameters p) := by
  exact FftDirectFamily.all_ports_injective _

/-- A successful source-order traversal supplies a concrete resolver witness
for every member of its finite table, including the final member. -/
theorem resolved_direct_cells (cells : List FftDirectFamily.StageCell)
    (ready : FftDirectFamily.resolveStageCells cells = .ready) :
    ∀ cell ∈ cells, ∃ parameters config,
      cell.request = .child parameters ∧
        ButterflyDirectFamily.resolve parameters = .ready config := by
  induction cells with
  | nil => simp
  | cons first rest ih =>
      cases request : first.request with
      | scheduleIndexFailure stage =>
          simp [FftDirectFamily.resolveStageCells, request] at ready
      | child parameters =>
          cases outcome : ButterflyDirectFamily.resolve parameters <;>
            try { simp [FftDirectFamily.resolveStageCells, request, outcome] at ready }
          case ready config =>
            have tailReady : FftDirectFamily.resolveStageCells rest = .ready := by
              simpa [FftDirectFamily.resolveStageCells, request, outcome] using ready
            intro cell member
            rcases List.mem_cons.mp member with equal | inRest
            · subst cell
              exact ⟨parameters, config, request, outcome⟩
            · exact ih tailReady cell inRest

theorem resolved_direct_children (p : Parameters) (parentReady : FreshReady p)
    (ready : FftDirectFamily.resolveSource
      (FftDirectFamily.activeContext (directParameters p)) (directParameters p) =
        .stages .ready) :
    ∀ stage group, stage < FftDirectFamily.stageCount (directParameters p) →
      group < 2 ^ stage → ∃ config,
        ButterflyDirectFamily.resolve
          (FftDirectFamily.stageParameters (directParameters p) stage group) = .ready config := by
  have directReady := direct_ready_for_children p parentReady ready
  have cellsReady : FftDirectFamily.resolveStageCells
      (FftDirectFamily.sourceStageCells (directParameters p)) = .ready := by
    simpa only [FftDirectFamily.resolveSource,
      FftDirectFamily.active_request_ready _ directReady,
      FftDirectFamily.SourceResolution.stages.injEq] using ready
  intro stage group stageBound groupBound
  have member : FftDirectFamily.stageCell (directParameters p) stage group ∈
      FftDirectFamily.sourceStageCells (directParameters p) := by
    simp only [FftDirectFamily.sourceStageCells, List.mem_flatMap]
    refine ⟨stage, List.mem_range.mpr stageBound, ?_⟩
    exact List.mem_map.mpr ⟨group, List.mem_range.mpr groupBound, rfl⟩
  obtain ⟨parameters, config, request, resolved⟩ := resolved_direct_cells _ cellsReady _ member
  have requested := FftDirectFamily.available_stage_request (directParameters p) stage group
    (FftDirectFamily.ready_schedule_available _ directReady stage stageBound)
  have parameterEq : parameters =
      FftDirectFamily.stageParameters (directParameters p) stage group := by
    change FftDirectFamily.stageRequest (directParameters p) stage group = .child parameters at request
    rw [requested] at request
    exact (FftDirectFamily.StageRequest.child.inj request).symm
  subst parameters
  exact ⟨config, resolved⟩

def resolvedDirectChild? (parameters : ButterflyDirectFamily.Parameters) :
    Option ButterflyDirectFamily.Config :=
  match ButterflyDirectFamily.resolve parameters with
  | .ready config => some config
  | _ => none

theorem resolved_direct_child_present (parameters : ButterflyDirectFamily.Parameters)
    (ready : ∃ config, ButterflyDirectFamily.resolve parameters = .ready config) :
    (resolvedDirectChild? parameters).isSome = true := by
  obtain ⟨config, ready⟩ := ready
  simp [resolvedDirectChild?, ready]

theorem resolved_direct_child_get (parameters : ButterflyDirectFamily.Parameters)
    (present : (resolvedDirectChild? parameters).isSome = true) :
    ButterflyDirectFamily.resolve parameters =
      .ready ((resolvedDirectChild? parameters).get present) := by
  revert present
  unfold resolvedDirectChild?
  cases outcome : ButterflyDirectFamily.resolve parameters <;> simp

/-- This computable constructor uses only source geometry, source alias
exclusion and the actual resolver. No child correctness is a premise. -/
def resolvedDirectNetwork (p : Parameters) (parentReady : FreshReady p)
    (ready : FftDirectFamily.resolveSource
      (FftDirectFamily.activeContext (directParameters p)) (directParameters p) =
        .stages .ready) : FftDirectFamily.Network := by
  have children := resolved_direct_children p parentReady ready
  have firstStage : 0 < FftDirectFamily.stageCount (directParameters p) := by
    have positive := parentReady.1
    change 0 < p.nInputs.toNat
    omega
  let fallback := (resolvedDirectChild?
    (FftDirectFamily.stageParameters (directParameters p) 0 0)).get
      (resolved_direct_child_present _ (children 0 0 firstStage (by decide)))
  refine
    { source := directParameters p
      sourceReady := direct_ready_for_children p parentReady ready
      aliasFree := direct_alias_free p parentReady
      child := fun stage group =>
        if bounds : stage < FftDirectFamily.stageCount (directParameters p) ∧
            group < 2 ^ stage then
          (resolvedDirectChild?
            (FftDirectFamily.stageParameters (directParameters p) stage group)).get
              (resolved_direct_child_present _ (children stage group bounds.1 bounds.2))
        else fallback
      childReady := ?_ }
  intro stage group stageBound groupBound
  rw [dif_pos ⟨stageBound, groupBound⟩]
  exact resolved_direct_child_get _ _

theorem resolved_direct_network_source (p : Parameters) (parentReady : FreshReady p)
    (ready : FftDirectFamily.resolveSource
      (FftDirectFamily.activeContext (directParameters p)) (directParameters p) =
        .stages .ready) :
    (resolvedDirectNetwork p parentReady ready).source = directParameters p := rfl

theorem direct_network_of_resolution (p : Parameters) (parentReady : FreshReady p)
    (ready : FftDirectFamily.resolveSource
      (FftDirectFamily.activeContext (directParameters p)) (directParameters p) =
        .stages .ready) :
    ∃ network : FftDirectFamily.Network, network.source = directParameters p :=
  ⟨resolvedDirectNetwork p parentReady ready, rfl⟩

inductive DescendantResolution
  | wrapperPopup (assignment : String × String)
  | wrapperExpand (reason : String)
  | core (outcome : Blocks.BiplexCoreFamily.Resolution)
  | complex (outcome : BiplexCplxUnscrambler.Resolution)
  | direct (outcome : FftDirectFamily.SourceResolution)
  | final (outcome : FftUnscrambler.CallbackResult)
  | finalWidth (actual expected : Nat)
  | ready

/-- Check the parent's SID16 popup assignments before entering the wrapper.
Its even/odd buses and pol0/pol1 expanders precede the core and complex
unscrambler. The direct and optional final child precede the width check. -/
def descendantResolution (p : Parameters) (bcuSync finalSync : Bool) : DescendantResolution :=
  match wrapperPopupError p with
  | some assignment => .wrapperPopup assignment
  | none =>
      match wrapperExpandError p with
      | some reason => .wrapperExpand reason
      | none =>
          match Blocks.BiplexCoreFamily.resolve (coreParameters p) with
          | .ready _ =>
              match BiplexCplxUnscrambler.resolve (bcuParameters p) bcuSync with
              | .active _ =>
                  match FftDirectFamily.resolveSource
                      (FftDirectFamily.activeContext (directParameters p)) (directParameters p) with
                  | .stages .ready =>
                      if p.unscramble then
                        match FftUnscrambler.resolveCircuit
                            (FftUnscrambler.resolvedContext (unscramblerParameters p))
                            (unscramblerParameters p) finalSync with
                        | .error reason => .final reason
                        | .ok _ =>
                            if FinalWidthsAgree p then .ready
                            else .finalWidth (FftDirectFamily.finalWordWidth (directParameters p))
                              (2 * (finalWidth p).toNat)
                      else .ready
                  | outcome => .direct outcome
              | outcome => .complex outcome
          | outcome => .core outcome

def descendantsReady (p : Parameters) (bcuSync finalSync : Bool) : Bool :=
  match descendantResolution p bcuSync finalSync with
  | .ready => true
  | _ => false

def CoreResolved (p : Parameters) : Prop :=
  ∃ config, Blocks.BiplexCoreFamily.resolve (coreParameters p) = .ready config

def ComplexResolved (p : Parameters) (bcuSync : Bool) : Prop :=
  ∃ config, BiplexCplxUnscrambler.resolve (bcuParameters p) bcuSync = .active config

def DirectResolved (p : Parameters) : Prop :=
  FftDirectFamily.resolveSource
    (FftDirectFamily.activeContext (directParameters p)) (directParameters p) = .stages .ready

def FinalResolved (p : Parameters) (finalSync : Bool) : Prop :=
  p.unscramble = false ∨ (p.unscramble = true ∧ FinalWidthsAgree p ∧ ∃ config,
    FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters p))
      (unscramblerParameters p) finalSync = .ok config)

/-- Independent first-failure relation: previous descendants succeeded, the
reported term is the actual inherited result, and it is not a success term. -/
def DescendantContract (p : Parameters) (bcuSync finalSync : Bool) :
    DescendantResolution → Prop
  | .wrapperPopup assignment => wrapperPopupError p = some assignment
  | .wrapperExpand reason => wrapperPopupError p = none ∧ wrapperExpandError p = some reason
  | .core outcome =>
      wrapperPopupError p = none ∧ wrapperExpandError p = none ∧
      Blocks.BiplexCoreFamily.resolve (coreParameters p) = outcome ∧
        ¬ ∃ config, outcome = .ready config
  | .complex outcome =>
      wrapperPopupError p = none ∧ wrapperExpandError p = none ∧ CoreResolved p ∧
        BiplexCplxUnscrambler.resolve (bcuParameters p) bcuSync = outcome ∧
        ¬ ∃ config, outcome = .active config
  | .direct outcome =>
      wrapperPopupError p = none ∧ wrapperExpandError p = none ∧ CoreResolved p ∧ ComplexResolved p bcuSync ∧
        FftDirectFamily.resolveSource
          (FftDirectFamily.activeContext (directParameters p)) (directParameters p) = outcome ∧
        outcome ≠ .stages .ready
  | .final outcome =>
      wrapperPopupError p = none ∧ wrapperExpandError p = none ∧ CoreResolved p ∧
        ComplexResolved p bcuSync ∧ DirectResolved p ∧ p.unscramble = true ∧
        FftUnscrambler.resolveCircuit
          (FftUnscrambler.resolvedContext (unscramblerParameters p))
          (unscramblerParameters p) finalSync = .error outcome
  | .finalWidth actual expected =>
      wrapperPopupError p = none ∧ wrapperExpandError p = none ∧ CoreResolved p ∧ ComplexResolved p bcuSync ∧
        DirectResolved p ∧ p.unscramble = true ∧
        (∃ config, FftUnscrambler.resolveCircuit
          (FftUnscrambler.resolvedContext (unscramblerParameters p))
          (unscramblerParameters p) finalSync = .ok config) ∧
        ¬ FinalWidthsAgree p ∧ actual = FftDirectFamily.finalWordWidth (directParameters p) ∧
        expected = 2 * (finalWidth p).toNat
  | .ready =>
      wrapperPopupError p = none ∧ wrapperExpandError p = none ∧ CoreResolved p ∧
        ComplexResolved p bcuSync ∧ DirectResolved p ∧ FinalResolved p finalSync

theorem descendant_resolution_contract (p : Parameters) (bcuSync finalSync : Bool) :
    DescendantContract p bcuSync finalSync (descendantResolution p bcuSync finalSync) := by
  cases popup : wrapperPopupError p
  case some assignment => simp [descendantResolution, DescendantContract, popup]
  cases wrapper : wrapperExpandError p with
  | some reason => simp [descendantResolution, DescendantContract, popup, wrapper]
  | none =>
      cases core : Blocks.BiplexCoreFamily.resolve (coreParameters p) with
      | empty => simp [descendantResolution, DescendantContract, popup, wrapper, core]
      | fftTooSmall size => simp [descendantResolution, DescendantContract, popup, wrapper, core]
      | sourceFailure stage reason => simp [descendantResolution, DescendantContract, popup, wrapper, core]
      | childResult stage result => simp [descendantResolution, DescendantContract, popup, wrapper, core]
      | ready config =>
          cases complex : BiplexCplxUnscrambler.resolve (bcuParameters p) bcuSync with
          | cleared => simp [descendantResolution, DescendantContract, popup, wrapper, CoreResolved, core, complex]
          | outsideCounterWidth =>
              simp [descendantResolution, DescendantContract, popup, wrapper, CoreResolved, core, complex]
          | childRejected | outsideLatencyDomain =>
              simp [descendantResolution, DescendantContract, popup, wrapper, CoreResolved, core, complex]
          | active bcu =>
              cases direct : FftDirectFamily.resolveSource
                  (FftDirectFamily.activeContext (directParameters p)) (directParameters p) with
              | request outcome =>
                  simp [descendantResolution, DescendantContract, popup, wrapper, CoreResolved, ComplexResolved,
                    core, complex, direct]
              | stages outcome =>
                  cases outcome with
                  | scheduleIndexFailure stage =>
                      simp [descendantResolution, DescendantContract, popup, wrapper, CoreResolved, ComplexResolved,
                        core, complex, direct]
                  | childResult stage group result =>
                      simp [descendantResolution, DescendantContract, popup, wrapper, CoreResolved, ComplexResolved,
                        core, complex, direct]
                  | ready =>
                      cases enabled : p.unscramble with
                      | false =>
                          simp [descendantResolution, DescendantContract, popup, wrapper, CoreResolved,
                            ComplexResolved, DirectResolved, FinalResolved, core, complex, direct, enabled]
                      | true =>
                          cases final : FftUnscrambler.resolveCircuit
                              (FftUnscrambler.resolvedContext (unscramblerParameters p))
                              (unscramblerParameters p) finalSync with
                          | error reason =>
                              simp [descendantResolution, DescendantContract, popup, wrapper, CoreResolved,
                                ComplexResolved, DirectResolved, core, complex, direct, enabled, final]
                          | ok result =>
                              by_cases widths : FinalWidthsAgree p <;>
                                simp [descendantResolution, DescendantContract, popup, wrapper, CoreResolved,
                                ComplexResolved, DirectResolved, FinalResolved,
                                core, complex, direct, enabled, final, widths]

theorem descendant_success_iff (p : Parameters) (bcuSync finalSync : Bool) :
    descendantResolution p bcuSync finalSync = .ready ↔
      wrapperPopupError p = none ∧ wrapperExpandError p = none ∧ CoreResolved p ∧ ComplexResolved p bcuSync ∧
        DirectResolved p ∧ FinalResolved p finalSync := by
  constructor
  · intro ready
    have contract := descendant_resolution_contract p bcuSync finalSync
    rw [ready] at contract
    exact contract
  · rintro ⟨popup, wrapper, ⟨core, coreReady⟩, ⟨bcu, bcuReady⟩, directReady, finalReady⟩
    change FftDirectFamily.resolveSource
      (FftDirectFamily.activeContext (directParameters p)) (directParameters p) =
        .stages .ready at directReady
    rcases finalReady with bypass | ⟨enabled, widths, final, finalReady⟩
    · simp [descendantResolution, popup, wrapper, coreReady, bcuReady, directReady, bypass]
    · simp [descendantResolution, popup, wrapper, coreReady, bcuReady, directReady,
        enabled, finalReady, widths]

/-- Existing Network evidence implies the same total source diagnostic is
ready, including its source-selected final branch. -/
theorem network_descendants_ready (network : Network) :
    descendantResolution network.source network.bcuSyncEnable network.finalSyncEnable = .ready := by
  apply (descendant_success_iff _ _ _).2
  refine ⟨network.wrapperPopupReady, network.wrapperReady, ⟨network.core, network.coreReady⟩, ?_, ?_, ?_⟩
  · exact ⟨bcuConfig network, (source_contract network).2.2.1⟩
  · change FftDirectFamily.resolveSource
      (FftDirectFamily.activeContext (directParameters network.source))
        (directParameters network.source) = .stages .ready
    rw [← network.directSource]
    exact FftDirectFamily.network_source_resolution network.direct
  · cases network.final with
    | bypass disabled => exact Or.inl disabled
    | reorder config enabled ready => exact Or.inr ⟨enabled, network.finalWidthReady enabled, config, ready⟩

/-- No accepted descendant-ready class is silently omitted from the runtime
domain: the diagnostic supplies all fields of an actual Network. -/
theorem ready_iff_network (p : Parameters) (bcuSync finalSync : Bool)
    (parentReady : FreshReady p) :
    descendantResolution p bcuSync finalSync = .ready ↔
      ∃ network : Network, network.source = p ∧
        network.bcuSyncEnable = bcuSync ∧ network.finalSyncEnable = finalSync := by
  constructor
  · intro ready
    obtain ⟨popup, wrapper, ⟨core, coreReady⟩, ⟨bcu, bcuReady⟩, directReady, finalReady⟩ :=
      (descendant_success_iff p bcuSync finalSync).1 ready
    have positive : 0 < (bcuParameters p).fftSize := by
      have below := parentReady.2.1
      change 0 < p.fftSize - p.nInputs
      omega
    have latency : 0 ≤ (bcuParameters p).bramLatency := by
      by_contra negative
      have negativeLatency : (bcuParameters p).bramLatency < 0 := by omega
      rw [(BiplexCplxUnscrambler.negative_latency _ _ positive.ne' negativeLatency).1] at bcuReady
      cases bcuReady
    have fits : BiplexCplxUnscrambler.childFits (bcuParameters p) := by
      by_contra reject
      simp [BiplexCplxUnscrambler.resolve, positive.ne', not_lt.mpr latency,
        not_lt.mpr positive.le, reject] at bcuReady
    let direct := resolvedDirectNetwork p parentReady directReady
    have directSource : direct.source = directParameters p := rfl
    rcases finalReady with disabled | ⟨enabled, widths, final, finalReady⟩
    · exact ⟨⟨p, parentReady, popup, wrapper, core, coreReady, direct, directSource,
        bcuSync, positive, latency, fits, finalSync, .bypass disabled, by simp [disabled]⟩, rfl, rfl, rfl⟩
    · exact ⟨⟨p, parentReady, popup, wrapper, core, coreReady, direct, directSource,
        bcuSync, positive, latency, fits, finalSync, .reorder final enabled finalReady, fun _ => widths⟩, rfl, rfl, rfl⟩
  · rintro ⟨network, source, bcu, final⟩
    have ready := network_descendants_ready network
    simpa only [source, bcu, final] using ready

theorem descendants_ready_iff (p : Parameters) (bcuSync finalSync : Bool) :
    descendantsReady p bcuSync finalSync = true ↔
      descendantResolution p bcuSync finalSync = .ready := by
  cases result : descendantResolution p bcuSync finalSync <;>
    simp [descendantsReady, result]

theorem descendants_ready_iff_network (p : Parameters) (bcuSync finalSync : Bool)
    (parentReady : FreshReady p) :
    descendantsReady p bcuSync finalSync = true ↔
      ∃ network : Network, network.source = p ∧
        network.bcuSyncEnable = bcuSync ∧ network.finalSyncEnable = finalSync :=
  (descendants_ready_iff p bcuSync finalSync).trans
    (ready_iff_network p bcuSync finalSync parentReady)

/-- Exhaustive source boundary: root classification remains total, and every
positive root plan has either the exact inherited obstruction or a runtime
Network with the requested source parameters and primitive constant policies. -/
theorem descendant_partition (p : Parameters) (bcuSync finalSync : Bool)
    (parentReady : FreshReady p) :
    (∃ network : Network, network.source = p ∧
      network.bcuSyncEnable = bcuSync ∧ network.finalSyncEnable = finalSync) ∨
    (descendantResolution p bcuSync finalSync ≠ .ready ∧
      DescendantContract p bcuSync finalSync (descendantResolution p bcuSync finalSync)) := by
  by_cases ready : descendantResolution p bcuSync finalSync = .ready
  · exact Or.inl ((ready_iff_network p bcuSync finalSync parentReady).1 ready)
  · exact Or.inr ⟨ready, descendant_resolution_contract p bcuSync finalSync⟩

end Casper.FftFamily
