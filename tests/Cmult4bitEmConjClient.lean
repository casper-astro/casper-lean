import CasperLean.Candidates

namespace Casper.Cmult4bitEmConj.Client

open Casper.Cmult4bitEmConj

example (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample) (t : Nat) :
    run fmt cfg x t = referenceTrace fmt cfg x t :=
  run_eq_referenceTrace fmt cfg x t

example (cfg : LatencyConfig) (n : Nat) :
    run zeroConfig cfg (fun _ => some ⟨1, 2, 3, 4⟩) (n + totalLatency cfg) =
      some (n, ⟨11, 2⟩) := nonzero_productive_all_latencies cfg n

example (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace (RawSample fmt))
    (n : Nat) (v : RawSample fmt) (h : x n = some v) :
    (runPacked fmt cfg x (n + totalLatency cfg)).map (mapTagged (decodeResult fmt)) =
      some (n, referenceValue fmt (decodeSample fmt v)) :=
  raw_delivery_decoded fmt cfg x n v h

example :
    circuitValue zeroConfig ⟨-8, -8, -8, -8⟩ = ⟨128, 0⟩ :=
  signed4_headroom_witness.2

example (cfg : LatencyConfig) (v : RawSample zeroConfig) :
    evalEmbedded zeroConfig cfg (decodeSample zeroConfig v) 219 =
      some ⟨4, 4, v.b.toInt * v.c.toInt, 0, cfg.mult⟩ :=
  (four_bit_embedded_products zeroConfig cfg v rfl rfl rfl rfl).2.2.1

example (fmt : FormatConfig) (cfg : LatencyConfig) (v : Sample) :
    evalNetlist fmt cfg v =
      (some (cfg.mult + cfg.add, (referenceValue fmt v).re),
       some (cfg.mult + cfg.add, (referenceValue fmt v).im)) :=
  (netlist_delivery fmt cfg (fun _ => some v) 0 v rfl).1

example : resolveLatency (-1) 0 = none := by decide

example : realFormat zeroConfig = ⟨9, true, 0⟩ := signed4_output_formats.1

end Casper.Cmult4bitEmConj.Client
