/- The order-one parent's single consumed child port is exactly the port of
the pinned static delay drawing, at the FFTSize=2 witness's DelayLen=4. -/
import CasperLean.Blocks.BiplexCplxUnscramblerSmallDelay

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- With the source masks and a single consumed output, the original runner's
library step is unchanged when the helper is executed as the transcribed
static subsystem. This is an optional-stream identity for all input types. -/
theorem bcuSmall_staticDelay_runBlockStreams (p : BiplexCplxUnscramblerP)
    (hsz : p.FFTSize=2) (fuel T : ℕ) (ins : Array BpeStream) (srcs : List BpeStream) :
    let N := (bcuMap p false).length
    let masks := [("DelayLen","length(map)"),("bram_latency",toString p.bramLatency)]
    runBlockStreams ins T (.lib "casper_library_delays/delay_bram_en_plus" masks 2 1
      (Netlist.sem fuel (.ok (delayBramEnPlusDrawing N p.bramLatency)))) srcs =
    runBlockStreams ins T (.lib "casper_library_delays/delay_bram_en_plus" masks 2 1
      (delayBramEnPlusSem N p.bramLatency)) srcs := by
  have h := bcuSmall_staticDelay_data p hsz fuel srcs.toArray T
  simp [runBlockStreams,h]

end Casper.Blocks
