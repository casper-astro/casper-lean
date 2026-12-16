/- Pinned reorder_init.m passes length(map) to the static
casper_library_delays/delay_bram_en_plus child. At FFTSize=2 that length is
four, and system_104 uses a two-bit address and four RAM words. -/
import CasperLean.Blocks.BiplexCplxUnscramblerSmallFrame
import CasperLean.Blocks.DelayBramEnPlusBridge

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The first order-one reorder's source map has four entries at FFTSize=2. -/
theorem bcuSmall_map_length (p : BiplexCplxUnscramblerP) (hsz : p.FFTSize=2) :
    (bcuMap p false).length=4 := by
  rw [bcuMap_length p false (by omega),hsz]
  decide

/-- At this size, the pinned static mask's counter width and RAM depth are
exactly the helper's widths, so the source-child data projection agrees for
all optional and varying-type streams and all BRAM latencies. -/
theorem bcuSmall_staticDelay_data (p : BiplexCplxUnscramblerP) (hsz : p.FFTSize=2)
    (fuel : ℕ) (ins : Array BpeStream) (T : ℕ) :
    (Netlist.sem fuel (.ok (delayBramEnPlusDrawing (bcuMap p false).length p.bramLatency)) ins T)[0]? =
      (delayBramEnPlusSem (bcuMap p false).length p.bramLatency ins T)[0]? := by
  rw [bcuSmall_map_length p hsz]
  exact delayBramEnPlus_helper_data 4 p.bramLatency fuel ins T (by decide) (by decide)

end Casper.Blocks
