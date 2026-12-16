import CasperLean.Blocks.BaselineTapEvents

namespace CasperLean.BaselineTap
open Casper

def defaultConfig : Config := ofRaw libraryDefaults

def zeroInput (c : Config) : Input c := ⟨0, 0, 0, 0, false, false, none⟩
def zeroStartup (c : Config) : Startup c :=
  ⟨⟨0, 0, 0, 0, false⟩, DualPolCmac.zeroStartup (childConfig c)⟩

theorem default_legal : Legal defaultConfig := by decide

theorem default_resolves : resolve libraryDefaults = .resolved defaultConfig := by decide

/-- Productive physical trace for every supported configuration, all multiplier
resource selections and both delay implementations, at every finite deadline. -/
theorem productive_witness (c : Config) (h : Legal c) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      boundaryStream c (zeroStartup c) (fun _ => zeroInput c) t = true ∧
      (execute c (zeroStartup c) (fun _ => zeroInput c) (t + 2)).validOut = true :=
  local_progress c h (zeroStartup c) (fun _ => zeroInput c) deadline

def smallConfig : Config := ⟨3, 1, 4, 3, 0, 1, -7, 19, 0⟩
def allEndConfig : Config := {smallConfig with antSep := 4}

theorem nonpower_slr_legal : Legal smallConfig := by decide

theorem outside_conventional_separation_legal : Legal allEndConfig := by decide

theorem modes_and_boundaries :
    resolve {libraryDefaults with multType := -8, useBramDelay := -1} =
      .resolved (ofRaw {libraryDefaults with multType := -8, useBramDelay := -1}) ∧
    resolve {libraryDefaults with
      accLen := 2, nAnts := 2, antSep := 0, useBramDelay := 0,
      bramLatency := -99, addLatency := 0, multLatency := 1, nBits := 1} =
      .resolved (ofRaw {libraryDefaults with
        accLen := 2, nAnts := 2, antSep := 0, useBramDelay := 0,
        bramLatency := -99, addLatency := 0, multLatency := 1, nBits := 1}) ∧
    resolve {libraryDefaults with accLen := 0} = .nonpositiveLength ∧
    resolve {libraryDefaults with nAnts := -1} = .nonpositiveAntennas ∧
    resolve {libraryDefaults with nBits := 0} = .emptyChild ∧
    resolve {libraryDefaults with nBits := -1} = .negativeWidth ∧
    resolve {libraryDefaults with addLatency := -1} = .negativeLatency ∧
    resolve {libraryDefaults with addLatency := 0, multLatency := 0} = .zeroProductLatency ∧
    resolve {libraryDefaults with antSep := -1} = .negativeSeparation ∧
    resolve {libraryDefaults with accLen := 3, bramLatency := 2} = .bramSourceRejection ∧
    resolve {libraryDefaults with bramLatency := 0} = .bramSourceRejection ∧
    resolve {libraryDefaults with nAnts := 1, accLen := 1, antSep := 0, useBramDelay := 0} = .oneSampleAccumulation ∧
    resolve {libraryDefaults with antSep := 4} = .vendorDomainBoundary := by decide

def selectionTrace (t : Nat) : Input smallConfig :=
  {zeroInput smallConfig with
    aDel := BitVec.ofNat _ (t + 100),
    aNdel := BitVec.ofNat _ (t + 10), aEnd := BitVec.ofNat _ (t + 70),
    rst := decide (t = 4), sync1 := some ⟨{w := 1, bool := true}, if t = 2 then 1 else 0⟩}

/-- Detects < versus ≤, swapped mux inputs, reset priority and the fact that
reset does not combinationally replace the mux's old counter value. -/
theorem reset_selection_witness :
    (specifiedRegisters smallConfig (zeroStartup _) selectionTrace 3).selected.toNat = 72 ∧
    (specifiedRegisters smallConfig (zeroStartup _) selectionTrace 4).selected.toNat = 13 ∧
    (specifiedRegisters smallConfig (zeroStartup _) selectionTrace 5).selected.toNat = 14 ∧
    (specifiedRegisters smallConfig (zeroStartup _) selectionTrace 6).selected.toNat = 75 ∧
    (frontSpecification smallConfig (zeroStartup _) selectionTrace 5).count = 0 := by decide

/-- Counter wrap at nine clocks differs from binary wrap at sixteen. -/
theorem nonpower_wrap_witness :
    count 9 (fun _ => false) 8 = 8 ∧ count 9 (fun _ => false) 9 = 0 ∧
    count 9 (fun _ => false) 10 = 1 ∧ countStep 9 8 true = 0 := by decide

theorem distinct_sideband_latencies (initial : Startup smallConfig) (input : Nat → Input smallConfig) :
    (execute smallConfig initial input 2).syncOut = (input 2).sync1 ∧
    (execute smallConfig initial input 2).rstOut = (input 1).rst ∧
    (execute smallConfig initial input 2).aNdelOut = (input 1).aNdel ∧
    (execute smallConfig initial input 4).aDelOut = (input 0).aDel := by
  have f := forwarding_contract smallConfig nonpower_slr_legal initial input 1
  have d := delayed_delivery smallConfig nonpower_slr_legal initial input 0
  refine ⟨rfl, f.2.2.2.1, f.2.1, ?_⟩
  exact d.2

/-- A non-power-of-two antenna period and a two-word synchronous SLR delay.
The unused negative BRAM latency is retained rather than silently clamped. -/
def signedWitnessConfig : Config := ⟨3, 1, 4, 2, 0, 1, -7, 1, 0⟩

def signedWitnessA : Word signedWitnessConfig :=
  Cmac.pack (Cmac.pack (BitVec.ofInt 4 (-2)) (BitVec.ofInt 4 3))
    (Cmac.pack (BitVec.ofInt 4 1) (BitVec.ofInt 4 (-2)))

def signedWitnessTwiceA : Word signedWitnessConfig :=
  Cmac.pack (Cmac.pack (BitVec.ofInt 4 (-4)) (BitVec.ofInt 4 6))
    (Cmac.pack (BitVec.ofInt 4 2) (BitVec.ofInt 4 (-4)))

def signedWitnessB : Word signedWitnessConfig :=
  Cmac.pack (Cmac.pack (BitVec.ofInt 4 3) (BitVec.ofInt 4 (-1)))
    (Cmac.pack (BitVec.ofInt 4 (-1)) (BitVec.ofInt 4 2))

/-- Correct delay alignment combines different original a_del words at clocks
one and two. a_ndel is zero, so the witness also detects the wrong mux branch.
False validIn deliberately does not suppress the arithmetic contributions. -/
def signedWitnessTrace (t : Nat) : Input signedWitnessConfig :=
  {zeroInput signedWitnessConfig with
    aDel := if t = 1 then signedWitnessA else if t = 2 then signedWitnessTwiceA else 0,
    aEnd := signedWitnessB, rst := decide (t = 2)}

theorem signed_witness_legal : Legal signedWitnessConfig := by decide

/-- These are small independent-specification computations, not evaluations of
Netlist.run. Each original signed input is within the four-bit component range.
The two contributions sum to three times the four distinct complex products. -/
theorem signed_parent_window_witness :
    window signedWitnessConfig (zeroStartup _) signedWitnessTrace .hh 4 2 = (-27, 21) ∧
    window signedWitnessConfig (zeroStartup _) signedWitnessTrace .ll 4 2 = (-15, 0) ∧
    window signedWitnessConfig (zeroStartup _) signedWitnessTrace .hl 4 2 = (24, 3) ∧
    window signedWitnessConfig (zeroStartup _) signedWitnessTrace .lh 4 2 = (15, -15) := by
  decide

/-- The public executable output has the four independently calculated signed
visibility sums at exactly clock nine. Products at the wrong time, swapped
polarizations, missing conjugation, or selecting a_ndel fail this witness. -/
theorem signed_parent_output_witness :
    (∀ t, (signedWitnessTrace t).validIn = false) ∧
    (execute signedWitnessConfig (zeroStartup _) signedWitnessTrace 9).validOut = true ∧
    decodeOutput signedWitnessConfig
      (execute signedWitnessConfig (zeroStartup _) signedWitnessTrace 9) .hh = (-27, 21) ∧
    decodeOutput signedWitnessConfig
      (execute signedWitnessConfig (zeroStartup _) signedWitnessTrace 9) .ll = (-15, 0) ∧
    decodeOutput signedWitnessConfig
      (execute signedWitnessConfig (zeroStartup _) signedWitnessTrace 9) .hl = (24, 3) ∧
    decodeOutput signedWitnessConfig
      (execute signedWitnessConfig (zeroStartup _) signedWitnessTrace 9) .lh = (15, -15) := by
  have quiet : ∀ k, (signedWitnessTrace (2 + 1 + k)).rst = false := by
    intro k
    simp [signedWitnessTrace, show 2 + 1 + k ≠ 2 by omega]
  have result := after_reset_decoded_contract signedWitnessConfig signed_witness_legal
    (zeroStartup _) signedWitnessTrace 2 (by decide) quiet 0
  change
    (execute signedWitnessConfig (zeroStartup _) signedWitnessTrace 9).validOut = true ∧
    ∀ lane, decodeOutput signedWitnessConfig
      (execute signedWitnessConfig (zeroStartup _) signedWitnessTrace 9) lane =
      window signedWitnessConfig (zeroStartup _) signedWitnessTrace lane 4 2 at result
  exact ⟨(by intro t; rfl), result.1,
    (result.2 .hh).trans signed_parent_window_witness.1,
    (result.2 .ll).trans signed_parent_window_witness.2.1,
    (result.2 .hl).trans signed_parent_window_witness.2.2.1,
    (result.2 .lh).trans signed_parent_window_witness.2.2.2⟩

end CasperLean.BaselineTap

