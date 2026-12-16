/- Decoding commutes with the pure source permutation. -/
import CasperLean.FFT.BiplexUnscramble

namespace Casper.FFT
open Casper.Blocks

/-- A value-only transformation commutes with the two source barrel switches
and the two source map lookups, regardless of its numeric interpretation. -/
theorem biplexUnscramblePure_map {α β : Type*} (s : ℕ) (f : α → β)
    (source : ℕ → ℕ → α) (bin : ℕ) (q : Bool) :
    biplexUnscramblePure s (fun index port => f (source index port)) bin q =
      f (biplexUnscramblePure s source bin q) := by
  simp only [biplexUnscramblePure,biplexUnscrambleFirst]
  split_ifs <;> rfl

/-- Stage-dependent decoding commutes with the final-stage pure frame
permutation; both sides decode the same physical stage format. -/
theorem biplexUnscrambleFrame_map {α β : Type*} (s : ℕ) (f : ℕ → α → β)
    (source : ℕ → ℕ → ℕ → α) (frame bin : ℕ) (q : Bool) :
    biplexUnscrambleFrame s (fun stage index port => f stage (source stage index port)) frame bin q =
      f (s+1) (biplexUnscrambleFrame s source frame bin q) := by
  exact biplexUnscramblePure_map s (f (s+1)) (fun index port =>
    source (s+1) (2^(s+1)*frame+index) port) bin q

/-- The actual complex fixed-point decode may be applied before or after the
pure source permutation. Physical child execution remains a separate premise. -/
theorem biplexUnscrambleFrame_decode (p : BiplexCoreP) (lane s frame bin : ℕ)
    (source : ℕ → ℕ → ℕ → ℕ) (q : Bool) :
    biplexUnscrambleFrame s (fun stage index port =>
      biplexDecodeComplex p lane stage (source stage index port)) frame bin q =
      biplexDecodeComplex p lane (s+1) (biplexUnscrambleFrame s source frame bin q) :=
  biplexUnscrambleFrame_map s (biplexDecodeComplex p lane) source frame bin q

end Casper.FFT
