import CasperLean.Candidates

namespace FftBiplexReal2xPublicClient

example (c : Casper.FftBiplexReal2x.Config)
    (environment : Casper.Blocks.BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Casper.FftBiplexReal2x.Input)
    (legal : Casper.FftBiplexReal2x.LegalInput c.source x)
    (wire : Nat → Casper.HW.TV) (driver : Casper.FftBiplexReal2x.ShiftDriverFits c.source x wire)
    (ei oi : Nat → Casper.ReorderFamily.Word) :
    Casper.FftBiplexReal2x.FamilyContract c environment x wire ei oi
      (Casper.FftBiplexReal2x.execution c environment x ei oi) :=
  Casper.FftBiplexReal2x.family_contract c environment x legal wire driver ei oi

open Casper.FftBiplexReal2x in
example (x : Nat → Input) (code : Nat) :
    let p := smallParameters false false true true false
    (¬ ShiftDriverFits p x (fun _ => ⟨{ w := 1 }, code⟩)) ∧
      ShiftDriverFits p x (fun _ => ⟨{ w := 2 }, code⟩) := by
  constructor
  · intro driver
    exact (by decide : ¬ (2 : Nat) ≤ 1) (driver 0).1
  · intro t
    exact ⟨Nat.le_refl 2, fun dynamic => False.elim ((by decide : ¬ true = false) dynamic)⟩

open Casper.FftBiplexReal2x in
example (c : Config) (env : Casper.Blocks.BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Input) (ei oi : Nat → Casper.ReorderFamily.Word)
    (clock evenEvent oddEvent : Nat) (odd : Bool)
    (service : SourceService c env x ei oi clock odd evenEvent oddEvent) :
    ∃ pair, Casper.BiRealUnscr2x.pairSpec c.unscr
        (Casper.BiRealUnscr2x.evenOutput c.unscr (unscrInput c (coreTrace c env x)) ei)
        (Casper.BiRealUnscr2x.oddOutput c.unscr (unscrInput c (coreTrace c env x)) oi) clock = some pair ∧
      Casper.BiRealUnscr2x.originPair pair = (some (false, evenEvent), some (odd, oddEvent)) := by
  obtain ⟨pair, selected, events, _⟩ := source_service_public_production c env x ei oi
    clock evenEvent oddEvent odd service
  exact ⟨pair, selected, events⟩

example (p : Casper.FftBiplexReal2x.Parameters) :
    Casper.FftBiplexReal2x.resolve p = .unchanged ∨
    Casper.FftBiplexReal2x.resolve p = .maskError ∨
    Casper.FftBiplexReal2x.resolve p = .empty ∨
    (∃ n, Casper.FftBiplexReal2x.resolve p = .multiplierDimensionBoundary n) ∨
    (∃ i, Casper.FftBiplexReal2x.resolve p = .invalidMultiplier i) ∨
    Casper.FftBiplexReal2x.resolve p = .busCreateCountError ∨
    (∃ e, Casper.FftBiplexReal2x.resolve p = .busExpandError e) ∨
    (∃ e, Casper.FftBiplexReal2x.resolve p = .coreResult e) ∨
    (∃ e, Casper.FftBiplexReal2x.resolve p = .unscrResult e) ∨
    (∃ c, Casper.FftBiplexReal2x.resolve p = .ready c) :=
  Casper.FftBiplexReal2x.configuration_partition p

example (c : Casper.FftBiplexReal2x.Config)
    (environment : Casper.Blocks.BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Casper.FftBiplexReal2x.Input) (ei oi : Nat → Casper.ReorderFamily.Word)
    (t lane : Nat) (outside : c.source.nInputs.toNat ≤ lane) :
    (Casper.FftBiplexReal2x.execution c environment x ei oi t).origins lane = none := by
  simp only [Casper.FftBiplexReal2x.execution, Casper.FftBiplexReal2x.observe,
    if_neg (Nat.not_lt.mpr outside)]

open Casper.FftBiplexReal2x in
example (p : Parameters) : generatedGraph p = requiredGraph p := generated_graph_complete p

open Casper.FftBiplexReal2x in
example (c : Config) : StageOneFits c.source ∧
    Casper.ReorderFamily.outputDelay c.unscr.even = Casper.ReorderFamily.outputDelay c.unscr.odd :=
  ⟨c.stage_one_fits, wrapper_reorder_alignment c⟩

end FftBiplexReal2xPublicClient
