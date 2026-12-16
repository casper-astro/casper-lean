import CasperLean.Program.QuarterTree

namespace Casper.Program
inductive Pin | ar | ai | br | bi

/-- Only the operators admitted by the retained phase-one cone. Widths are
indices; addition and subtraction cannot connect differently sized operands. -/
inductive CutExpr : Nat → Type where
  | input (p : Pin) : CutExpr 18
  | extend (n : Nat) (x : CutExpr w) : CutExpr n
  | neg (x : CutExpr w) : CutExpr w
  | add (x y : CutExpr w) : CutExpr w
  | sub (x y : CutExpr w) : CutExpr w
  | halfFloor (x : CutExpr 19) : CutExpr 19
  | halfCarry (x : CutExpr 19) : CutExpr 20
  | narrow (x : CutExpr w) : CutExpr 18

def CutExpr.eval (a b : C18) : CutExpr w → BitVec w
  | .input .ar => a.1 | .input .ai => a.2 | .input .br => b.1 | .input .bi => b.2
  | .extend n x => (x.eval a b).signExtend n
  | .neg x => -(x.eval a b)
  | .add x y => x.eval a b + y.eval a b
  | .sub x y => x.eval a b - y.eval a b
  | .halfFloor x => (x.eval a b).sshiftRight 1
  | .halfCarry x => let s := x.eval a b; if s.toNat%2=1 ∧ !s.msb then 1 else 0
  | .narrow x => cutClamp _ (x.eval a b)

def quarterExpr (add : Bool) : CutExpr 18 × CutExpr 18 :=
  let imag := CutExpr.narrow (.neg (.extend 19 (.input .br)))
  let join := fun (x y : CutExpr 18) =>
    let s := (if add then CutExpr.add else CutExpr.sub) (.extend 19 x) (.extend 19 y)
    CutExpr.narrow (.add (.extend 20 (.halfFloor s)) (.halfCarry s))
  (join (.input .ar) (.input .bi), join (.input .ai) imag)

theorem quarterExpr_pins (add : Bool) (a b : C18) :
    ((quarterExpr add).1.eval a b,(quarterExpr add).2.eval a b) = quarterPins add a b := by
  cases add <;> rfl

theorem quarterExpr_refines (add : Bool) (a b : C18)
    (h : ∀ x ∈ [a.1,a.2,b.1,b.2], -65536 ≤ x.toInt ∧ x.toInt ≤ 65535) :
    asIQ ((quarterExpr add).1.eval a b,(quarterExpr add).2.eval a b) =
      Casper.Generated.intButterfly 2 1 add (asIQ a) (asIQ b) := by
  rw [quarterExpr_pins]
  exact quarter_refines _ _ _ h
end Casper.Program
