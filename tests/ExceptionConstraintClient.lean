import CasperLean.Candidates

namespace Casper.Blocks.ExceptionConstraint.Client

open Casper.Blocks.ExceptionConstraint

example {α : Type} (cfg : Config) (initial : Option α)
    (input : Nat → Option α) (children : List DelayChild) :
    (∀ t, run (generateCircuit (maskTargetName cfg.fullpath)) initial input t =
      traceSpecification initial input t) ∧
    (∀ t, stateAt (generateCircuit (maskTargetName cfg.fullpath)) initial input (t + 1) =
      input t) ∧
    ConstraintContract cfg (genConstraints cfg) ∧
    MaskContract cfg.fullpath children (renameChildren cfg.fullpath children) ∧
    (cyclesEditorEnabled cfg.constraintType = false ↔ cfg.constraintType = falsePathText) :=
  complete_contract cfg initial input children

example {α : Type} (name : String) (initial : Option α)
    (input : Nat → Option α) (t : Nat) :
    run (generateCircuit name) initial input (t + 1) = input t :=
  run_succ name initial input t

example (path name : String) (n : Int) :
    ConstraintContract ⟨path, name, multicycleText, .integer n⟩
      (genConstraints ⟨path, name, multicycleText, .integer n⟩) :=
  constraints_refine _

example (n : Int) : n - (n - 1) = 1 := multicycle_arithmetic n

example (path name message : String) :
    genConstraints ⟨path, name, multicycleText, .subtractionError message⟩ = .error invalidCycleMessage :=
  multicycle_subtraction_error path name message

example (blockPath : String) (children : List DelayChild) :
    MaskContract blockPath children (renameChildren blockPath children) :=
  rename_children_contract blockPath children

example (delayName : String) (value : Nat) :
    run (generateCircuit delayName) none (tagInput (fun _ => some value)) 1 =
      some (⟨0, value⟩ : Event Nat) ∧
    run (generateCircuit delayName) none (tagInput (fun _ => some value)) 2 =
      some (⟨1, value⟩ : Event Nat) ∧
    (⟨0, value⟩ : Event Nat) ≠ ⟨1, value⟩ :=
  equal_payload_distinct_events delayName value

example (cfg : Config) (ctx : GenerationContext) (scope : String) (observed : ResolverObservation) :
    PipelineContract cfg ctx scope observed (executeExceptionPipeline cfg ctx scope observed) :=
  pipeline_refines cfg ctx scope observed

example (prepared : PreparedException) (scope : String) (observed : ResolverObservation) :
    ResolverContract prepared scope observed (resolveException prepared scope observed) :=
  resolver_refines prepared scope observed

example (path name : String) (n : Int) (bad : n ≤ 0) :
    genConstraints ⟨path, name, multicycleText, .integer n⟩ = .error invalidCycleMessage :=
  nonpositive_counts_rejected path name n bad

end Casper.Blocks.ExceptionConstraint.Client
