import CasperLean.Generated.UniformArithmetic

namespace Casper.Generated
/-- The scalar operations consumed by the cut checker. All arithmetic is unbounded
signed integer arithmetic. Width/range obligations are checked during lowering. -/
inductive ArithExpr where
  | ar | ai | br | bi
  | scaled (coefficient : ℤ) (x : ArithExpr)
  | plus (x y : ArithExpr)
  | minus (x y : ArithExpr)
  | neg (x : ArithExpr)
  | nearest (denominator : ℤ) (x : ArithExpr)

def ArithExpr.eval (a b : IQ) : ArithExpr → ℤ
  | .ar => a.1 | .ai => a.2 | .br => b.1 | .bi => b.2
  | .scaled c x => c * x.eval a b
  | .plus x y => x.eval a b + y.eval a b
  | .minus x y => x.eval a b - y.eval a b
  | .neg x => -(x.eval a b)
  | .nearest d x => roundD d (x.eval a b)

def rotateProgram (level j : ℕ) : ArithExpr × ArithExpr :=
  if level ≤ 2 then (if j=0 then (.br,.bi) else (.bi,.neg .br)) else
    let c := certWeights.getD (((16/2^level)*j)%16) (0,0)
    (.nearest 131072 (.minus (.scaled c.1 .br) (.scaled c.2 .bi)),
     .nearest 131072 (.plus (.scaled c.1 .bi) (.scaled c.2 .br)))

def butterflyProgram (level j : ℕ) (add : Bool) : ArithExpr × ArithExpr :=
  let t := rotateProgram level j
  let join := if add then ArithExpr.plus else ArithExpr.minus
  (.nearest 2 (join .ar t.1), .nearest 2 (join .ai t.2))

theorem rotateProgram_eval (level j : ℕ) (a b : IQ) :
    let p := rotateProgram level j
    (p.1.eval a b,p.2.eval a b) = rotated level j b := by
  unfold rotateProgram rotated
  split_ifs <;> rfl

theorem butterflyProgram_eval (level j : ℕ) (add : Bool) (a b : IQ) :
    let p := butterflyProgram level j add
    (p.1.eval a b,p.2.eval a b) = intButterfly level j add a b := by
  have ht := rotateProgram_eval level j a b
  have hr := congrArg Prod.fst ht
  have hi := congrArg Prod.snd ht
  cases add <;> simp only [butterflyProgram,intButterfly,roundPair, ArithExpr.eval,
    Bool.false_eq_true, ↓reduceIte] at * <;> rw [hr,hi]

/-- The signed 34-bit guard used when cutting a matched HDL multiplier
follows from the actual ROM table and the stage input guard. -/
theorem emittedProduct_guard (k : ℕ) (imag : Bool) (x : ℤ)
    (hx : -65536 ≤ x ∧ x ≤ 65535) :
    let c := rootInt k
    let p := (if imag then c.2 else c.1)*x
    (-(2^33)) ≤ p ∧ p < 2^33 := by
  have table : ∀ i : Fin 16,
      |(certWeights.getD i (0,0)).1| ≤ 131071 ∧
      |(certWeights.getD i (0,0)).2| ≤ 131071 := by decide
  have coeff := table ⟨k%16,Nat.mod_lt _ (by decide)⟩
  rw [rootInt_table]
  dsimp only
  have hc : |(if imag then (certWeights.getD (k%16) (0,0)).2
      else (certWeights.getD (k%16) (0,0)).1)| ≤ 131071 := by
    cases imag
    · exact coeff.1
    · exact coeff.2
  have hx' : |x| ≤ 65536 := abs_le.mpr ⟨hx.1,by omega⟩
  have h := mul_le_mul hc hx' (abs_nonneg _) (by decide)
  rw [← abs_mul,abs_le] at h
  omega

end Casper.Generated
