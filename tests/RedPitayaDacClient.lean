import CasperLean.Candidates

namespace CasperLean.RedPitayaDacClient
open CasperLean.RedPitayaDac

example (m : Mode) (i : Inputs) : runGateway m i = some (gatewaySpec m i) :=
  runGateway_contract m i


example (blockName width : String) (gateways converters : List String) :
    callback blockName width gateways converters =
      callbackSpec blockName width gateways converters :=
  callback_contract blockName width gateways converters

example (m : Mode) (x : Sample) :
    signedDecode m (convert m x) = signedSpec m x :=
  signed_conversion_exact m x

example (w : Hardware.Width) (x : Hardware.Sample w) :
    ((Hardware.convert x).toNat : Int) = (w.half : Int) - 1 - Hardware.signedValue x :=
  Hardware.conversion_signed_exact x

example (w : Hardware.Width) (t : Nat) (s : Hardware.SystemState) (e : Hardware.Input w) :
    Hardware.SystemContract t s e (Hardware.systemStep t s e) :=
  Hardware.system_step_contract t s e

example (m : Mode) (t : Nat) (s : Hardware.SystemState)
    (c : HardwareControls) (i : Inputs) :
    ∃ next, runFamilyStep m t s c i = some next ∧ FamilyContract m t s c i next :=
  runFamilyStep_contract m t s c i

example (m : Mode) (controls : Nat → HardwareControls) (inputs : Nat → Inputs) (n : Nat) :
    runFamily m controls inputs n =
      some (Hardware.systemRun (adaptedHistory m controls inputs) n) :=
  runFamily_hardware_equivalence m controls inputs n

example : sourceGraphSnapshot = sourceGraphExpected := source_snapshot_matches

example (path width : String) :
    (callback path width canonicalGateways canonicalConverters).actions.filterMap
      resolvedRenameName =
      [jasperGatewayName path .dataI, jasperGatewayName path .dataQ,
       jasperGatewayName path .valid, jasperGatewayName path .reset] :=
  gateway_callback_agreement path width

example (path : String) (signal : Signal) :
    (jasperGatewayName path signal).toList.all nameCharAllowed = true :=
  gateway_names_safe path signal

example (s : Hardware.ResetSync) :
    Hardware.resetSyncStep (Hardware.resetSyncStep s false true) false true =
      Hardware.releasedSync :=
  Hardware.reset_sync_two_release_edges s

example (t : Nat) (board : Hardware.InfrastructureResetSync)
    (s : Hardware.SystemState) (a d : Bool) (clock : Hardware.PlatformClock)
    (e : Hardware.Input w) (h : a = false ∨ d = false) :
    Hardware.systemStep t s (Hardware.boardResetInput board a d clock e) =
      Hardware.initialSystem :=
  Hardware.board_lock_loss_resets_system t board s a d clock e h

end CasperLean.RedPitayaDacClient
