import CasperLean.Contracts.CmacNumerics

namespace Casper.Contracts.Cmac
open Casper.Generated
open scoped ComplexConjugate

/-- Independent contract bundle for the explicitly selected signed4/BP3,
8-product/12-bit-accumulator model. This is not a certificate for the whole
CASPER mask parameter family. Product pipeline initialization is arbitrary. -/
structure EpochContract (input : Nat → Input) (initial : ProductRegs) : Prop where
  startup : output input initial 0 = CmacWindow.coldOut ∧
    output input initial 1 = CmacWindow.coldOut
  exact_history : ∀ t,
    output input initial (t+2) =
      if reset input t then
        ⟨pack (BitVec.ofInt 12 (CmacWindow.sumSinceReset (reset input)
          (fun k => (delayedProduct input initial k).1) t))
          (BitVec.ofInt 12 (CmacWindow.sumSinceReset (reset input)
          (fun k => (delayedProduct input initial k).2) t)),true⟩
      else ⟨(input t).accIn,(input t).validIn⟩
  local_frames : ∀ f,
    (output input initial (23+8*f)).valid = true ∧
    decodeOutput (output input initial (23+8*f)) =
      (frameComponent input f false,frameComponent input f true) ∧
    iq (decodeOutput (output input initial (23+8*f)))/64 =
      ∑ j ∈ Finset.range 8,
        (iq (decode4 (input (10+8*f+j)).a)/8) *
          conj (iq (decode4 (input (10+8*f+j)).b)/8)
  forwarded_slots : ∀ t, 23≤t → (t-23)%8≠0 →
    output input initial t = ⟨(input (t-2)).accIn,(input (t-2)).validIn⟩
  no_wrap : ∀ f imag,
    (BitVec.ofInt 12 (frameComponent input f imag)).toInt = frameComponent input f imag

/-- All selected-model public clauses are discharged, rather than supplied as
pin/child/output hypotheses. Only the stated input cold-sync history is assumed. -/
theorem complete_contract (input : Nat → Input) (initial : ProductRegs)
    (sync : ∀ t, (input t).sync = coldSync t) : EpochContract input initial := by
  exact ⟨startup_contract input initial,arbitrary_history_contract input initial,
    fun f => complete_local_contract input initial f sync,
    fun t ht gap => cold_forwarding input initial t sync ht gap,
    fun f imag => frame_encoding_exact input f imag⟩

/-- Successful operation is exhibited with upstream valid constantly false and
for every arbitrary initial product-pipeline state. -/
theorem contract_nonvacuous (initial : ProductRegs) : EpochContract zeroEpoch initial :=
  complete_contract zeroEpoch initial (fun _ => rfl)

/-- The input clock/frame/slot map is injective; adjacent integrations cannot
silently duplicate an input identity or exchange its frame. -/
theorem frame_identity_unique (f g : Nat) (i j : Fin 8) :
    10+8*f+i.val = 10+8*g+j.val ↔ f=g ∧ i=j := by
  constructor
  · intro h
    have hf : f=g := by omega
    refine ⟨hf,?_⟩
    apply Fin.ext
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Every admitted clock after startup belongs to exactly one ordered frame slot. -/
theorem input_frame_total (t : Nat) (ht : 10≤t) :
    ∃ f : Nat, ∃ j : Fin 8, t=10+8*f+j.val := by
  refine ⟨(t-10)/8,⟨(t-10)%8,by omega⟩,?_⟩
  change t = 10+8*((t-10)/8)+(t-10)%8
  omega

/-- Successive local results retain frame order at distinct output clocks. -/
theorem frame_output_order (f g : Nat) : 23+8*f < 23+8*g ↔ f<g := by omega

/-- Arbitrarily late local output is guaranteed by the input cold-sync schedule,
without any assumption on output-valid or on upstream valid/data. -/
theorem local_progress_after (input : Nat → Input) (initial : ProductRegs)
    (sync : ∀ t, (input t).sync = coldSync t) (deadline : Nat) :
    ∃ f, deadline ≤ 23+8*f ∧ (output input initial (23+8*f)).valid = true := by
  exact ⟨deadline, by omega, (complete_local_contract input initial deadline sync).1⟩

end Casper.Contracts.Cmac
