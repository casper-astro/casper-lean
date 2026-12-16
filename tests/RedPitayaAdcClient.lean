import CasperLean.Candidates

namespace Casper.RedPitayaAdc.PublicClient

example (w : Width) (x : Channels (Word w)) :
    signed w (convertChannels w x).i = numericalSpec w x.i :=
  (numerical_family_contract w x).1

example : resolveWidth 16 = none := hdl_extension_not_popup

example (w : Width) (events : List (Control.Event (Channels (Word w)))) :
    HardwareContract w events (hardwareRun w events) (hardwareHistory w events) :=
  complete_contract w events

example (w : Width) (events : List (InterfaceEvent w)) :
    HardwareContract w (events.map resolveInterfaceEvent) (interfaceRun w events)
      (hardwareHistory w (events.map resolveInterfaceEvent)) :=
  interface_contract w events

example (events : List (Control.Event Nat)) :
    ((Control.history events).read.map Control.Capture.event).Nodup :=
  (Control.run_no_duplicate_source events).2

example (w : Width) (events : List (Control.Event (Channels (Word w))))
    (e : Control.Event (Channels (Word w))) :
    ControlContract (hardwareRun w events) (Control.mapEvent (convertChannels w) e) :=
  hardware_control_contract w events e

example (s : Control.State Nat) (e : Control.Event Nat) (hd : e.dsp = true) :
    (Control.step s e).valid = true ↔
      Control.dspReset s e = false ∧ (Control.acceptedRead s e).isSome = true :=
  Control.valid_on_dsp_iff_successful_read s e hd

example (s : Control.ResetSync) :
    Control.resetSyncStep (Control.resetSyncStep s false true) false true =
      Control.releasedSync :=
  Control.reset_sync_two_release_edges s

example (w : Width) (x : Word w) :
    signed w (convert w x) = (half w : Int) - 1 - (x.val : Int) :=
  (offset_binary_polarity_contract w x).1

end Casper.RedPitayaAdc.PublicClient
