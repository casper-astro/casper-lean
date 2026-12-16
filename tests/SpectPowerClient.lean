import CasperLean.Candidates

namespace Casper.SpectPower.Client

example (p : OutputProfile) (c : Config) (input : Inputs c.lanes) (t : Nat) :
    sourceRun p c input t = publicSpec p c input t := sourceRun_contract p c input t

example (raw : Parameters) :
    resolveConfig raw = .ok (generatedConfig raw) ↔ Supported raw := resolveConfig_complete raw

example (w n a m : Nat) (hw : 0 < w) :
    Supported ⟨w, a, m, "behavioral", n⟩ := parameterized_behavioral_supported w n a m hw

example {w : Nat} (hw : 0 < w) (hu : w ≤ 18) (signedOut : Bool) (packed : Int) :
    (dspPrimitive w signedOut packed).bits = magnitudeNumerator w packed :=
  dsp_exact_magnitude hw hu signedOut packed

example (p : OutputProfile) (c : Config) (x : Inputs c.lanes)
    (lane : Fin c.lanes) (s : Nat) (hm : c.mode ≠ .undriven) :
    ∃ t out, (sourceRun p c x t).2 lane = some out ∧
      laneOrigin c lane t = some (s, lane.val) := every_lane_productive p c x lane s hm

-- Actual carrier width determines the upper slice; no 2*w assumption is hidden.
example (w inputWidth : Nat) (signedOut : Bool) (raw : Int) :
    behavioralSpec w (normalizeInput w inputWidth raw) =
      physicalBehavioralSpec w inputWidth raw ∧
    dspSpec w signedOut (normalizeInput w inputWidth raw) =
      physicalDspSpec w inputWidth signedOut raw :=
  ⟨behavioralSpec_normalizeInput .., dspSpec_normalizeInput ..⟩

example (w : Nat) (raw : Int) (h0 : 0 ≤ raw) (h1 : raw < pow2 (2 * w)) :
    normalizeInput w (2 * w) raw = raw := normalizeInput_canonical w raw h0 h1

-- The sync path transports arbitrary payload types unchanged after its delay.
example {Sync : Type} (zero : Sync) (p : OutputProfile) (c : Config)
    (input : PhysicalInputs c.lanes Sync) (t : Nat) :
    physicalSourceRun zero p c input t = physicalPublicSpec zero p c input t :=
  physicalSourceRun_contract zero p c input t

example {Sync : Type} (zero : Sync) (p : OutputProfile) (c : Config)
    (input : PhysicalInputs c.lanes Sync) (s : Nat) :
    (physicalSourceRun zero p c input (s + c.syncLatency)).1 = input.sync s :=
  physical_sync_delivery zero p c input s

-- Public source-child execution is connected to the proved grouped pipeline.
example (w : Nat) (signedOut : Bool) (input : Nat → Int) (t : Nat) :
    sourceDspChild w signedOut input t =
      binaryPipeline (dspAdder w signedOut)
        (fun u => (dspProducts w (input u)).1)
        (fun u => (dspProducts w (input u)).2) 3 1 t :=
  sourceDspChild_eq_grouped w signedOut input t

example (w : Nat) (input : Nat → Int) (t : Nat) :
    sourceDsp0P w input (t + 1) = wrap 48 (sourceDspImagM w input t) ∧
    sourceDsp1P w input (t + 1) = wrap 48
      (sourceDspRealM w input t + sourceDsp0P w input t) := sourceDsp_P_step w input t

-- Event identity selects the exact source lane and clock used for the value.
example {Sync : Type} (zero : Sync) (p : OutputProfile) (c : Config)
    (input : PhysicalInputs c.lanes Sync) (lane : Fin c.lanes) (t s k : Nat)
    (origin : laneOrigin c lane t = some (s, k)) :
    k = lane.val ∧ (physicalSourceRun zero p c input t).2 lane =
      physicalDataValueSpec p c (input.width lane) (input.data lane s) :=
  physical_event_value zero p c input lane t s k origin

example {Sync : Type} (zero : Sync) (p : OutputProfile) (c : Config)
    (input : PhysicalInputs c.lanes Sync) (lane : Fin c.lanes) (s : Nat)
    (driven : c.mode ≠ .undriven) :
    ∃ out, (physicalSourceRun zero p c input (s + dataLatency c)).2 lane = some out ∧
      laneOrigin c lane (s + dataLatency c) = some (s, lane.val) :=
  physical_every_event_delivered zero p c input lane s driven

example {w inputWidth : Nat} (hw : 0 < w) (legal : InputWidthLegal w inputWidth)
    (ds : Bool) :
    ∃ raw : Int, 0 ≤ raw ∧ raw < pow2 inputWidth ∧
      (physicalBehavioralSpec w inputWidth raw).bits ≠ 0 ∧
      (physicalDspSpec w inputWidth ds raw).bits ≠ 0 :=
  physical_productive_partition hw legal ds

example (w : Nat) (hw : 0 < w) (packed : Int) :
    (behavioralPrimitive w packed).decodedInteger = magnitudeNumerator w packed :=
  (behavioral_exact_magnitude hw packed).2

example (a m n : Int) :
    resolveConfig ⟨19, a, m, "dsp48e", n⟩ = .error .dspComponentTooWide :=
  (dsp_width_guard 19 a m n).mpr (by decide)

example : evaluatedParent (.integer 19) .nonfinite .nonnumeric (.scalarCell "dsp48e") 0 =
    .error .dspLimit := by rfl

#check Casper.SpectPower.typed_parent_supported
#check Casper.SpectPower.generated_lane_delivery
#check Casper.SpectPower.resolved_behavioral_exact
#check Casper.SpectPower.resolved_dsp_exact
#check Casper.SpectPower.physical_one_bit_behavioral_full_scale
#check Casper.SpectPower.resolved_family_complete
#check Casper.SpectPower.resolved_physical_family_complete
#check Casper.SpectPower.sourceRun_prefix
#check Casper.SpectPower.physical_prefix
#check Casper.SpectPower.resolved_alignment
#check Casper.SpectPower.middle_bits_discarded
#check Casper.SpectPower.overlapping_slices_share_a_bit
#check Casper.SpectPower.behavioral_minimum_pair_exact
#check Casper.SpectPower.dsp_parent_and_child
#check Casper.SpectPower.dsp_startup_and_four_clock_delivery

end Casper.SpectPower.Client
