import CasperLean.Candidates

namespace Casper.GbeMux.Client

example {f0 f1 : Format} (input : Nat → Input f0 f1) (t : Nat) :
    run input t = specification input t := run_eq_specification input t

example (input : Nat → Input packetFormat packetFormat) (t : Nat) :
    run input t = packetSpec (selected input t) (input t) := packet_run_history input t

example (input : Nat → Input packetFormat packetFormat) (n : Nat) :
    transferTrace input n = admissionTrace input n := transferTrace_eq_admissionTrace input n

example {f0 f1 : Format} (input : Nat → Input f0 f1) (t u : Nat)
    (event : Nat × Bool) (h1 : transfer input t = some event)
    (h2 : transfer input u = some event) : t = u := transfer_no_duplicate input t u event h1 h2

example (input : Nat → Input packetFormat packetFormat) (u wait : Nat)
    (hr : request0 input u = false) (hs : request1 input u = true)
    (hn : ∀ k, k < wait → request0 input (u + 1 + k) = false)
    (hv : (input (u + 1 + wait)).lane1.valid = true)
    (ha : (input (u + 1 + wait)).rdAck = true) :
    transfer input (u + 1 + wait) = some (u + 1 + wait, true) :=
  lane1_progress input u wait hr hs hn hv ha

example {f0 f1 : Format} (input : Nat → Input f0 f1)
    (h0 : busWidth f0 ≤ 98) (h1 : busWidth f1 ≤ 98) (n : Nat) :
    transferTrace input n = [] := short_buses_empty_trace input h0 h1 n

example {f0 f1 : Format} (input : Nat → Input f0 f1) (u wait : Nat)
    (hr : request0 input u = false) (hs : request1 input u = true)
    (hn : ∀ k, k < wait → request0 input (u + 1 + k) = false)
    (hb : fieldBit (input (u + 1 + wait)).lane1 98 = true)
    (ha : (input (u + 1 + wait)).rdAck = true) :
    transfer input (u + 1 + wait) = some (u + 1 + wait, true) :=
  generic_lane1_progress input u wait hr hs hn hb ha

example (f0 f1 : Format) (hw : 98 < busWidth f1) (n : Nat) :
    transfer (genericLane1Witness f0 f1) (n + 2) = some (n + 2, true) :=
  (generic_lane1_productive_forever f0 f1 hw n).2.2.2

end Casper.GbeMux.Client
