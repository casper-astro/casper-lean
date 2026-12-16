import CasperLean.Blocks.SquareTransposer

/-!
# Distinguishing execution witnesses

Every payload contains its original physical clock and lane, so equal numeric
payloads cannot conceal a routing mistake. These proofs reduce the executable
register/mux/counter interpreter in the Lean kernel (`decide`, never
`native_decide`). They supplement the quantified contracts; they are not a
replacement for the all-configuration or all-history proofs.

The expected traces were derived independently from the source graph: fixed
front/back register banks, one register per MSB-first mux stage, separately
delayed selector bits, counter update, and delayed sync/enable. They use the
same explicitly represented primitive convention (unknown payload startup and
reset before enable), not a claim about vendor execution.
-/

namespace Casper.Blocks.SquareTransposer.Witnesses

/-- A nonzero/distinct event identity, including its original physical clock. -/
def tagged (enable reset : Nat → Bool) : CircuitInput (Option (Nat × Nat)) :=
  { data := fun t q => some (t, q), sync := reset, enable := enable }

def observed (n : Nat) (async : Bool) (input : CircuitInput (Option (Nat × Nat)))
    (t : Nat) : List (Option (Nat × Nat)) :=
  List.ofFn (runAt n async none input t).data

def fullRate : CircuitInput (Option (Nat × Nat)) :=
  tagged (fun _ => true) (fun _ => false)

/-- n=1 is two lanes. The raw dvalid already arrives at t=1 even though neither
payload output is filled; it is not an all-lanes-present flag. -/
theorem startup_valid_is_not_filled :
    (runAt 1 true none fullRate 0).valid = some false ∧
    (runAt 1 true none fullRate 1).valid = some true ∧
    observed 1 true fullRate 1 = [none, none] := by
  decide

/-- Two physical clocks, not one or three, precede the first two-lane row.
The second row and next frame distinguish a transpose from a simple delay. -/
theorem two_lane_latency_and_order :
    observed 1 true fullRate 1 = [none, none] ∧
    observed 1 true fullRate 2 = [some (0, 0), some (1, 0)] ∧
    observed 1 true fullRate 3 = [some (0, 1), some (1, 1)] ∧
    observed 1 true fullRate 4 = [some (2, 0), some (3, 0)] := by
  decide

/-- All four distinct selector phases appear in a complete four-lane frame. -/
theorem four_lane_transpose :
    observed 2 true fullRate 4 = [none, none, none, none] ∧
    observed 2 true fullRate 5 = [some (0, 0), some (1, 0), some (2, 0), some (3, 0)] ∧
    observed 2 true fullRate 6 = [some (0, 1), some (1, 1), some (2, 1), some (3, 1)] ∧
    observed 2 true fullRate 7 = [some (0, 2), some (1, 2), some (2, 2), some (3, 2)] ∧
    observed 2 true fullRate 8 = [some (0, 3), some (1, 3), some (2, 3), some (3, 3)] := by
  decide

def disabledPin : CircuitInput (Option (Nat × Nat)) :=
  tagged (fun _ => false) (fun _ => false)

/-- In synchronous mode there is no en port: an unused false enable function
does not suppress payload production, and there is no public dvalid port. -/
theorem synchronous_mode_ignores_enable :
    observed 2 false disabledPin 5 = [some (0, 0), some (1, 0), some (2, 0), some (3, 0)] ∧
    observed 2 false disabledPin 6 = [some (0, 1), some (1, 1), some (2, 1), some (3, 1)] ∧
    (runAt 2 false none disabledPin 5).valid = none := by
  decide

/-- Ordinary back registers really clock during barrel startup. Async back
registers wait for delayed en. Their public startup payloads may be equal while
their represented internal histories differ, so this checks the state too. -/
theorem startup_back_register_modes_differ :
    registerState 3 (backEnable 2 false none fullRate)
      (fun t => (barrelTrace 2 false none fullRate t).data 0) 2 = [none, none] ∧
    registerState 3 (backEnable 2 true none fullRate)
      (fun t => (barrelTrace 2 true none fullRate t).data 0) 2 = [] := by
  decide

/-- Nonuniform accepted clocks; three later services drain the first frame. -/
def sparseEnable (t : Nat) : Bool :=
  decide (t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 12 ∨ t = 13)

def sparse : CircuitInput (Option (Nat × Nat)) := tagged sparseEnable (fun _ => false)

/-- A complete tagged transpose survives arbitrary unequal gaps between input
events; output-service clocks are 9,10,14,15, rather than a fixed cadence. -/
theorem stalled_four_lane_frame :
    observed 2 true sparse 9 = [some (0, 0), some (1, 0), some (4, 0), some (7, 0)] ∧
    observed 2 true sparse 10 = [some (0, 1), some (1, 1), some (4, 1), some (7, 1)] ∧
    observed 2 true sparse 14 = [some (0, 2), some (1, 2), some (4, 2), some (7, 2)] ∧
    observed 2 true sparse 15 = [some (0, 3), some (1, 3), some (4, 3), some (7, 3)] := by
  decide

/-- Current input enable and output service differ in both directions. This
catches gating output registers by current en instead of barrel-delayed en. -/
theorem input_enable_and_output_service_differ :
    sparse.enable 8 = true ∧ (runAt 2 true none sparse 8).valid = some false ∧
    sparse.enable 9 = false ∧ (runAt 2 true none sparse 9).valid = some true ∧
    sparse.enable 14 = false ∧ (runAt 2 true none sparse 14).valid = some true ∧
    sparse.enable 15 = false ∧ (runAt 2 true none sparse 15).valid = some true := by
  decide

/-- The last output lane has no back register. Invalid samples can therefore
change even when dvalid remains false; dvalid is not a global clock-enable. -/
theorem invalid_output_need_not_hold :
    (runAt 2 true none sparse 7).valid = some false ∧
    (runAt 2 true none sparse 8).valid = some false ∧
    observed 2 true sparse 7 = [some (0, 0), some (1, 0), some (4, 0), some (5, 0)] ∧
    observed 2 true sparse 8 = [some (0, 0), some (1, 0), some (4, 0), some (6, 0)] := by
  decide

def resetOnDisabled : CircuitInput (Option (Nat × Nat)) :=
  tagged (fun t => decide (t ≠ 1)) (fun t => decide (t = 1))

/-- Reset while disabled changes the represented counter phase before the next
accepted event. The result distinguishes reset-first from enable-first logic. -/
theorem reset_while_disabled_changes_routing :
    counterRun 2 resetOnDisabled.enable resetOnDisabled.sync 1 = 1 ∧
    counterRun 2 resetOnDisabled.enable resetOnDisabled.sync 2 = 0 ∧
    (runAt 1 true none resetOnDisabled 3).valid = some true ∧
    observed 1 true resetOnDisabled 3 = [some (0, 0), some (0, 1)] ∧
    observed 1 true resetOnDisabled 4 = [some (2, 0), some (3, 0)] := by
  decide

/-- A sync pulse on a disabled input tick is still seen by the counter, but its
barrel-delayed pulse is not admitted by the enabled sync delay. This witness
records actual loss of that *sync pulse*, not loss of accepted payload events. -/
theorem disabled_sync_pulse_not_forwarded :
    resetOnDisabled.sync 1 = true ∧ resetOnDisabled.enable 1 = false ∧
    (barrelTrace 1 true none resetOnDisabled 2).sync = true ∧
    (barrelTrace 1 true none resetOnDisabled 2).enable = false ∧
    ((List.range 10).map (fun t => (runAt 1 true none resetOnDisabled t).sync)) =
      [false, false, false, false, false, false, false, false, false, false] := by
  decide

def resyncAtFive : CircuitInput (Option (Nat × Nat)) :=
  tagged (fun _ => true) (fun t => decide (t = 5))

/-- A mid-frame resync changes the boundary rotation without flushing the
payload histories. The old (3,3) event appears later in another output lane;
the statement does not claim that accepted payloads are duplicated or lost. -/
theorem resync_reorders_boundary_without_flushing :
    observed 2 true resyncAtFive 8 =
      [some (0, 3), some (1, 3), some (2, 3), some (5, 1)] ∧
    observed 2 true resyncAtFive 9 =
      [some (4, 0), some (5, 0), some (4, 2), some (5, 2)] ∧
    observed 2 true resyncAtFive 10 =
      [some (4, 1), some (3, 3), some (4, 3), some (5, 3)] ∧
    (runAt 2 true none resyncAtFive 9).sync = false ∧
    (runAt 2 true none resyncAtFive 10).sync = true ∧
    (runAt 2 true none resyncAtFive 11).sync = false := by
  decide

/-- Following the resync output pulse, the next clock starts the newly aligned
frame. This also distinguishes the reset-marker cycle from the first data cycle. -/
theorem resync_next_frame_alignment :
    (runAt 2 true none resyncAtFive 10).sync = true ∧
    observed 2 true resyncAtFive 11 =
      [some (6, 0), some (7, 0), some (8, 0), some (9, 0)] ∧
    observed 2 true resyncAtFive 12 =
      [some (6, 1), some (7, 1), some (8, 1), some (9, 1)] ∧
    observed 2 true resyncAtFive 13 =
      [some (6, 2), some (7, 2), some (8, 2), some (9, 2)] ∧
    observed 2 true resyncAtFive 14 =
      [some (6, 3), some (7, 3), some (8, 3), some (9, 3)] := by
  decide

end Casper.Blocks.SquareTransposer.Witnesses
