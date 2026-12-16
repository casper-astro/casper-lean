import CasperLean.Contracts.FrameLength4

namespace Casper.Contracts.FrameLength4

/-- Frozen normalized gate network. External source/lowering provenance is separate. -/
def normalizedStep (q : BitVec 3) (i : Input) : BitVec 3 × Bool :=
  let g0 := (!(q.getLsbD 0))
  let g1 := (i.badFrame || i.eof)
  let g2 := (xor (q.getLsbD 1) (q.getLsbD 0))
  let g3 := ((q.getLsbD 1) && (q.getLsbD 0))
  let g4 := (!(q.getLsbD 1))
  let g5 := (if i.valid then g2 else (q.getLsbD 1))
  let g6 := (if i.valid then g0 else (q.getLsbD 0))
  let g7 := (g1 && i.valid)
  let g8 := (xor (q.getLsbD 2) g3)
  let g9 := (g0 || g4)
  let g10 := (g9 || (q.getLsbD 2))
  let g11 := (if i.valid then g8 else (q.getLsbD 2))
  let g12 := (if g7 then false else g5)
  let g13 := (if g7 then false else g6)
  let g14 := (if g7 then false else g11)
  let g15 := (g7 && g10)
  (BitVec.ofNat 3 (1 * (g13).toNat + 2 * (g12).toNat + 4 * (g14).toNat), g15)

/-- All states and all control inputs; checked by kernel reduction. -/
theorem normalized_step_refines : ∀ (q : BitVec 3) (i : Input),
    normalizedStep q i = (step q i, flag q i) := by
  decide +kernel

end Casper.Contracts.FrameLength4
