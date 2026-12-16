import CasperLean.Candidates

/-! External use through the shared public import. -/
open Casper.ParallelToSerial

#check (fun (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) =>
  (generated_contract o inputs t :
    graphRun (generatedGraph o n w) inputs t = wordSpec o inputs t))

#check (fun (o : ChunkOrder) {n w : Nat} {inputs : Nat → Input n w} {clock : Nat}
    (service : ServiceSchedule inputs clock) (lane : Nat) (hl : lane < n) =>
  (service_no_loss o service lane hl :
    trackedOutput o inputs (clock + 1 + service.elapsed (serialLane o n lane)) =
      some ⟨slice (inputs clock).pin lane, some ⟨clock, lane⟩⟩))

#check (fun {n w : Nat} {inputs : Nat → Input n w} {clock : Nat}
    (service : ServiceSchedule inputs clock) (j : Nat) (hj : j < n) =>
  (lsb_first_delivery service j hj :
    graphOutput (generatedGraph .lsb n w) inputs (clock + 1 + service.elapsed j) =
      some (slice (inputs clock).pin j)))

#check (fun (o : ChunkOrder) {p n w : Nat} (hp : n * w ≤ p) (hn : 0 < n)
    (inputs : Nat → RawInput p) (t : Nat) => checked_raw_contract o hp hn inputs t)

#check (fun (o : ChunkOrder) {n w : Nat} {inputs : Nat → Input n w} {clock : Nat}
    (service : ServiceSchedule inputs clock) =>
  (generated_service_reconstruction o service :
    reassemble o n w (fun j =>
      (graphOutput (generatedGraph o n w) inputs
        (clock + 1 + service.elapsed j)).getD 0) = (inputs clock).pin))

#check (fun (o : ChunkOrder) {p n w : Nat} {inputs : Nat → RawInput p} {clock : Nat}
    (service : ServiceSchedule (fun k => normalizeRaw n w (inputs k)) clock) =>
  (raw_service_reconstruction o service :
    reassemble o n w (fun j =>
      (rawGraphOutput (generatedGraph o n w) inputs
        (clock + 1 + service.elapsed j)).getD 0) = (inputs clock).pin.setWidth (n * w)))

#check (fun (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (clock window : Nat)
    (hl : (inputs clock).ld = true) (hno : NoLoad inputs (clock + 1) window)
    (hs : n - 1 ≤ shiftCount inputs (clock + 1) window) (lane : Nat) (hlane : lane < n) =>
  (fair_window_delivery o inputs clock window hl hno hs lane hlane :
    ∃ e, e ≤ window ∧ trackedOutput o inputs (clock + 1 + e) =
      some ⟨slice (inputs clock).pin lane, some ⟨clock, lane⟩⟩))

#guard (List.range 4).map (fun t =>
    (graphOutput (generatedGraph .msb 2 4) (burst (BitVec.ofNat 8 163)) t).map BitVec.toNat) =
  [some 0, some 10, some 3, some 0]
#guard (List.range 4).map (fun t =>
    (graphOutput (generatedGraph .lsb 2 4) (burst (BitVec.ofNat 8 163)) t).map BitVec.toNat) =
  [some 0, some 3, some 10, some 0]

-- Even a saved exact key for a bad request cannot bypass validation.
example (hash : HashKey) :
    let args := widthArgs (.number .double 17) (.number .int8 16)
    initializeResolved true args hash (saveState hash false args) =
      .rejected .nonMultiple := rfl
example : validate true (widthArgs (.logical true) (.logical true)) = .ok ⟨.msb, 1, 1⟩ := rfl
example : validate true (("chunk_order", .chars "lsb-first") :: maskDefaults) =
    .error .badOrder := rfl
example : validate true (("chunk_order", .chars "LSB-first") :: maskDefaults) =
    .ok ⟨.lsb, 8, 16⟩ := rfl

-- A trailing order still applies. Later duplicates cannot repair an invalid first value.
example : validate true (maskDefaults ++ [("chunk_order", .chars "LSB-first"),
    ("chunk_order", .chars "MSB-first")]) = .ok ⟨.lsb, 8, 16⟩ := rfl
example (hash : HashKey) (cache : Cache) :
    initializeResolved true (maskDefaults ++ [("chunk_order", .chars "invalid")]) hash cache =
      .rejected .badOrder := rfl
example (hash : HashKey) (cache : Cache) :
    initializeResolved true [("pin_width", .number .double 17), ("pin_width", .number .double 32),
      ("sout_width", .number .double 16)] hash cache = .rejected .nonMultiple := rfl
example : validate true (widthArgs initializerDefaults (.logical true)) = .error .badPin := rfl
example : validate true (widthArgs (.logical true) initializerDefaults) = .error .badSerial := rfl

example (before after : Arguments) (v : MaskValue)
    (h : ∀ pair ∈ before, "chunk_order" ≠ pair.1) :
    requestedOrder (before ++ ("chunk_order", v) :: after) = v :=
  (requested_order_iff _ _).mpr (.inl ⟨before, after, rfl, h⟩)

#check validate_first
#check initialize_first
#guard sameStateExact (fun _ => 0) (saveState (fun _ => 0) false maskDefaults)
    (widthArgs (.number .single 128) (.number .double 16)) = false
#guard sameStateExact (fun _ => 0) (saveState (fun _ => 0) false maskDefaults) maskDefaults
#check initialize_partition
#check invalid_widths_preserve
#check validation_before_rebuild
#check generated_complete
#check rebuild_contract
#check interrupted_miss
#check generated_public_contract
#check trackedRun_erases
#check service_no_duplication
#check service_time_order
#check productive_witness
#check reload_loss_counterexample

#check invalid_order_preserves
#check rebuilt_frame
