/- Structural reasoning about the actual lists of blocks and wires in a drawing. -/
import CasperLean.Core.Netlist

namespace Casper.HW.Netlist

private theorem find_map_of_unique {α β : Type} (xs : List α) (p : α → Bool)
    (f : α → β) (a : α) (b : β) (hm : a ∈ xs) (hp : p a = true)
    (hu : ∀ x ∈ xs, p x = true → f x = b) :
    (xs.find? p).map f = some b := by
  cases he : xs.find? p with
  | none => exact False.elim ((List.find?_eq_none.mp he a hm) hp)
  | some x =>
    simp only [Option.map_some]
    exact congrArg some (hu x (List.mem_of_find?_eq_some he) (List.find?_some he))

variable {ι : Type} [DecidableEq ι]

/-- Find a primitive by membership and uniqueness of the block identity. -/
theorem prim_of_unique (nl : Netlist ι) (b : ι) (p : Prim)
    (hm : (b, p) ∈ nl.blocks)
    (hu : ∀ v ∈ nl.blocks, v.1 = b → v.2 = p) : nl.prim b = some p := by
  exact find_map_of_unique nl.blocks (fun v => decide (v.1 = b)) Prod.snd
    (b, p) p hm (by simp) (by simpa using hu)

/-- Find a driver by membership and uniqueness at the destination port. -/
theorem driver_of_unique (nl : Netlist ι) (b : ι) (j : ℕ) (s : ι) (q : ℕ)
    (hm : (⟨s, q, b, j⟩ : Wire ι) ∈ nl.wires)
    (hu : ∀ w ∈ nl.wires, w.dst = b → w.dp = j → (w.src, w.sp) = (s, q)) :
    nl.driver b j = some (s, q) := by
  apply find_map_of_unique nl.wires (fun w => decide (w.dst = b ∧ w.dp = j))
    (fun w => (w.src, w.sp)) ⟨s, q, b, j⟩ (s, q) hm (by simp)
  intro w hw hp
  exact hu w hw (of_decide_eq_true hp).1 (of_decide_eq_true hp).2

/-- `clean_blocks` leaves a drawing intact when every input is driven and every
block has a connected port. These are properties of the drawing, not semantic assumptions. -/
theorem clean_eq_self (nl : Netlist ι)
    (hd : ∀ b p, (b, p) ∈ nl.blocks → ∀ j < p.arity,
      (nl.driver b (j + 1)).isSome = true)
    (hc : ∀ b p, (b, p) ∈ nl.blocks →
      ∃ w ∈ nl.wires, w.src = b ∨ w.dst = b) : nl.clean = nl := by
  let step := fun (n : Netlist ι) (v : ι × Prim) =>
    let undriven := (List.range v.2.arity).any fun j => (n.driver v.1 (j + 1)).isNone
    let connected := n.wires.any fun w => w.src = v.1 ∨ w.dst = v.1
    if v.2.arity + v.2.outPorts = 0 then n
    else if undriven ∨ ¬ connected then n.remove v.1 else n
  have hs : ∀ v ∈ nl.blocks, step nl v = nl := by
    rintro ⟨b, p⟩ hv
    have hconn : (nl.wires.any fun w => w.src = b ∨ w.dst = b) = true := by
      simpa using hc b p hv
    have hdrive : ((List.range p.arity).any fun j =>
        (nl.driver b (j + 1)).isNone) = false := by
      simp only [List.any_eq_false, List.mem_range]
      intro j hj
      have := hd b p hv j hj
      cases he : nl.driver b (j + 1) <;> simp_all
    dsimp only [step]
    rw [hdrive, hconn]
    simp
  have aux : ∀ bs : List (ι × Prim), (∀ v ∈ bs, v ∈ nl.blocks) → bs.foldl step nl = nl := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons v vs ih =>
      intro h
      simp only [List.foldl_cons, hs v (h v (by simp))]
      exact ih (fun w hw => h w (by simp [hw]))
  exact aux nl.blocks (fun _ h => h)

end Casper.HW.Netlist
