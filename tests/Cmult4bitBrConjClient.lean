import CasperLean.Candidates

/- Public API smoke client; the full verifier compiles this combined import. -/
namespace CasperLean.Cmult4bitBrConj.Client

example (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w) (t : Nat) :
    run cfg w input t =
      if totalLatency cfg ≤ t then
        some ⟨t - totalLatency cfg, rawSpec w (input (t - totalLatency cfg))⟩
      else none :=
  complete_contract cfg w input t

example (cfg : Config) (w : SplitWidth) (input : Nat → RawInputs w) (n : Nat) :
    run cfg w input (n + totalLatency cfg) = some ⟨n, rawSpec w (input n)⟩ :=
  delivery cfg w input n

example (cfg : Config) (input : Nat → NibbleInputs) (t : Nat) :
    run cfg ⟨3, by decide⟩ (fun n => asRawNibbles (input n)) t =
      if totalLatency cfg ≤ t then
        some ⟨t - totalLatency cfg, complexSpec (input (t - totalLatency cfg))⟩
      else none :=
  nibble_complete_contract cfg input t

example (address : Address) : romRead address = addressProduct address :=
  romRead_correct address

example (w : SplitWidth) (x : RawInputs w) :
    decodeSigned9 (encodeSigned9 (rawDatapath w x).real) = (rawDatapath w x).real ∧
    decodeSigned9 (encodeSigned9 (rawDatapath w x).imag) = (rawDatapath w x).imag :=
  output_storage_exact w x

example (cfg : Config) (w : SplitWidth) (n : Nat) :
    run cfg w (fun _ => zeroRawInputs w) (n + totalLatency cfg) = some ⟨n, ⟨0, 0⟩⟩ :=
  productive_every_configuration cfg w n

example : sourceNodes.length = 25 ∧ sourceWires.length = 26 :=
  ⟨source_structure.1, source_structure.2.1⟩

example : nibbleDatapath ⟨1, 2, 3, 4⟩ = ⟨11, 2⟩ := conjugation_witness

example : nibbleDatapath ⟨8, 8, 8, 8⟩ = ⟨128, 0⟩ := headroom_witness

end CasperLean.Cmult4bitBrConj.Client
