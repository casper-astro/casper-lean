import CasperLean.Generated.CapturedPaths
import CasperLean.Generated.EmittedCoefficients

namespace Casper.Generated
open Casper.FFT Casper.Blocks Casper.HW Casper.HW.Netlist

/-- The extracted bit planes, interpreted at the two read ports under a continuously
enabled clock, agree with the project's executable RAM primitive on its legal inputs. -/
def MatchesRam (paths : ReadPath × ReadPath) (addrDepth : Nat) (image : Option (Array Nat)) : Prop :=
  ∀ words, image = some words → ∀ (ins : Array (Array (Option TV))) T a b,
    DpramReadOnlyPrefix addrDepth false ins T a b → ∀ (q : Bool) t, t ≤ T →
      ((dpramSem addrDepth 2 {w:=18,arith:=.signed,bp:=17} words false ins T)[
        if q then 1 else 0]?.bind (·[t]?)).getD none =
      some ⟨{w:=18,arith:=.signed,bp:=17}, (if q then paths.2 else paths.1).run words a b t⟩

private theorem twoRegisters (n : Nat) (image : Option (Array Nat)) :
    MatchesRam ⟨.fde (.srl0 (.read false)), .fde (.srl0 (.read true))⟩ n image := by
  intro words _ ins T a b h q t ht
  cases q <;> exact registeredRead n _ words ins T a b h _ t ht

theorem eight_s3_ram : MatchesRam fft8s3Paths 4 eightStage3 := twoRegisters _ _
theorem sixteen_s3_ram : MatchesRam fft16s3Paths 4 sixteenStage3 := twoRegisters _ _
theorem sixteen_s4_ram : MatchesRam fft16s4Paths 8 sixteenStage4 := twoRegisters _ _

/-- For the eight-point circuit, compose the elaborated read paths with the actual
model address streams and the byte-checked COE. Includes register startup. -/
theorem eight_cosin_ram (ins : Array (Array (Option TV))) (T : Nat) (theta : Nat → Nat)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some ⟨{w:=2},theta s⟩)
    (q : Bool) (t : Nat) (ht : t≤T) :
    let p := fftBiplexEightResolvedCosinP
    ((cosinRunSharedResolvedRam p true fftBiplexEightResolvedWords ins T)[
      if q then 1 else 0]?.bind (·[t]?)).getD none =
    some ⟨{w:=18,arith:=.signed,bp:=17}, (if q then fft8s3Paths.2 else fft8s3Paths.1).run
      (eightStage3.getD #[]) (cosinRunSharedAddressTrace p false theta)
      (cosinRunSharedAddressTrace p true theta) t⟩ := by
  dsimp only
  rw [eightStage3_eq, cosinRunSharedResolvedRam_value _ true _ (by decide) (by decide)
    (by decide) ins T theta hx q t ht]
  cases q <;> cases t with
    | zero => rfl
    | succ t => cases t <;> rfl

end Casper.Generated
