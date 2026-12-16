import CasperLean.Blocks.CmultFamilyProperties

/-!
Useful operation for every represented fixed/single/custom and control mode.
Continuous input-side enable service gives exact data delivery at the sum of
the five represented stage depths.
-/

namespace Casper.CmultFamily

/-- A register bank delivers the input at `start` after a full enabled service
window. The only assumption concerns the input enable, not desired outputs. -/
theorem registers_window (enable : Enable) (input : Stream α) (start depth : Nat)
    (hservice : ∀ k, k < depth → enable (start + k) = true) :
    registers enable input depth (start + depth) = input start := by
  induction depth generalizing start with
  | zero => simp [registers]
  | succ depth ih =>
      have hlast : enable (start + depth) = true := hservice depth (by omega)
      have hprefix : ∀ k, k < depth → enable (start + k) = true := by
        intro k hk
        exact hservice k (by omega)
      have hprevious := ih start hprefix
      simpa [Nat.add_assoc, registers, hlast] using hprevious

theorem serviceIndex_window (enable : Enable) (start depth : Nat)
    (hservice : ∀ k, k < depth → enable (start + k) = true) :
    serviceIndex depth enable (start + depth) = some start := by
  have hhistory := registers_history enable (fun s => some s) depth (start + depth)
  have hbank := registers_window enable (fun s => some s) start depth hservice
  rw [hbank] at hhistory
  simpa using hhistory.symm

theorem multiplierEnable_always_after (p : Params) (t : Nat)
    (_h : p.inputDelay ≤ t) : multiplierEnable p always t = true := by
  simp [multiplierEnable, always]

theorem adderEnable_always_after (p : Params) (t : Nat)
    (_h : p.inputDelay + p.mulDelay ≤ t) : adderEnable p always t = true := by
  simp [adderEnable, always]

theorem converterEnable_always_after (p : Params) (t : Nat)
    (_h : p.inputDelay + p.mulDelay + p.addDelay ≤ t) :
    converterEnable p always t = true := by
  simp [converterEnable, always]

/-- Exact contributing input event under continuous input enable service. The
statement quantifies all parameters; source-facing use additionally dispatches
through `adapt`, so empty/error/boundary configurations stay separate. -/
theorem inputOrigin_continuous_delivery (p : Params) (n : Nat) :
    inputOrigin p always (n + p.dataClockDelay) = some n := by
  have h : multiplierEnable p always = always := by simp [multiplierEnable]
  have a : adderEnable p always = always := by simp [adderEnable]
  have c : converterEnable p always = always := by simp [converterEnable]
  simp only [inputOrigin, h, a, c]
  change (serviceIndex p.convertDelay always (n + p.dataClockDelay)).bind (fun cv =>
    (serviceIndex p.addDelay always cv).bind (fun ad =>
      (serviceIndex p.extraDelay always ad).bind (fun ex =>
        (serviceIndex p.mulDelay always ex).bind (fun mu =>
          serviceIndex p.inputDelay always mu)))) = some n
  simp only [serviceIndex_compose]
  rw [serviceIndex_clock]
  simp [Params.dataClockDelay]

/-- Every input event is delivered with its original identity and specified
numerical result under continuous service, for every represented mode. -/
theorem continuous_delivery (p : Params) (input : Stream InputWords) (n : Nat) :
    executeData (generate p) input always (n + p.dataClockDelay) =
      (input n).map (fun words => Packet.mk n (arithmeticSpec p words)) := by
  rw [executeData_contract]
  simp [dataSpec, inputOrigin_continuous_delivery, discardSum, always]

theorem continuous_delivery_present (p : Params) (input : Stream InputWords)
    (n : Nat) (words : InputWords) (hinput : input n = some words) :
    executeData (generate p) input always (n + p.dataClockDelay) =
      some ⟨n, arithmeticSpec p words⟩ := by
  rw [continuous_delivery, hinput]
  rfl

/-- Source-facing useful operation: only an operational adapter result reaches
the interpreter. The actual dvalid result is retained. -/
theorem operational_continuous_delivery (p : Params) (input : Stream InputWords)
    (n : Nat) (words : InputWords) (hconfig : adapt p = .operational)
    (hinput : input n = some words) :
    evaluateFamily p input always (n + p.dataClockDelay) =
      .running ⟨some ⟨n, arithmeticSpec p words⟩,
        validSpec p always (n + p.dataClockDelay)⟩ := by
  rw [family_contract]
  simp [hconfig, dataSpec, inputOrigin_continuous_delivery, hinput, discardSum, always]

/-- A present zero-word input stream gives a result at every delayed event
clock, including all single/custom/control classes. The theorem concerns
production; the numerical result is the already defined arithmetic contract. -/
theorem continuous_zero_stream_present (p : Params) (n : Nat) :
    executeData (generate p) (fun _ => some (0, 0)) always (n + p.dataClockDelay) =
      some ⟨n, arithmeticSpec p (0, 0)⟩ := by
  exact continuous_delivery_present p (fun _ => some (0, 0)) n (0, 0) rfl

end Casper.CmultFamily
