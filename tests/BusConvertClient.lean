import CasperLean.Candidates

namespace Casper.BusConvertFamily.PublicClient

-- Equal width, narrowed all-ones, one-bit signed, and a rounding carry.
#guard laneOverflowFlag true .unsigned .truncate 8 8 0 0 200
#guard laneOverflowFlag true .unsigned .truncate 8 4 0 0 255
#guard !(laneOverflowFlag true .unsigned .truncate 8 8 0 0 127)
#guard laneOverflowFlag true .unsigned .truncate 1 1 0 0 1
#guard laneOverflowFlag true .unsigned .roundEven 8 4 1 0 15
#guard !(laneOverflowFlag true .unsigned .truncate 8 4 1 0 15)

private def unsignedToSigned (w : Nat) (x : Fin 256) : Option Nat × Option Nat :=
  let c : Configuration := ⟨[⟨8,w,0,0,.unsigned,true,.truncate,.saturate⟩],2,false,true,false⟩
  let ty : BusType := { width := 8, miscWidth := 0 }
  let y := publicOutput c ty (outputAt (sourceCircuit c ty) (fun _ => ⟨x, zeroBusWord 0⟩) 2)
  (y.data, y.overflow)

#guard unsignedToSigned 8 200 = (some 127, some 1)
#guard unsignedToSigned 4 255 = (some 7, some 1)
#guard unsignedToSigned 4 7 = (some 7, some 0)

example (outputSigned : Bool) (q : Quant) (o : OverflowMode) (n : Nat) (hn : 0 < n) (bi bo x : Int) :
    LaneConversionContract outputSigned q o n bi bo x (laneConversion outputSigned q o n bi bo x) :=
  laneConversion_contract outputSigned q o n hn bi bo x

example (q : Quant) (o : OverflowMode) (n : Nat) (hn : 0 < n) (bi bo x : Int) :
    ConversionContract q o n bi bo x (conversion q o n bi bo x) :=
  conversion_contract q o n hn bi bo x

example (c : Configuration) (ty : BusType) (hc : Valid c)
    (input : Nat → Input ty) (time : Nat) :
    SampleContract c ty input time (outputAt (sourceCircuit c ty) input time) :=
  complete_contract c ty hc input time

example (c : Configuration) (ty : BusType) (input : Nat → Input ty)
    (time event : Nat) (i : LaneIndex c) :
    ((outputAt (sourceCircuit c ty) input time).data i).origin = some event ↔
      time = event + c.latency := event_iff_delivery_time c ty input time event i

example (words : List (Nat × Nat)) (h : WordsValid words) :
    unpackWords (words.map Prod.fst) (packWords words) = words.map Prod.snd :=
  unpackWords_packWords words h

example : maskDefault.resolve = .ok .empty := mask_default_empty

example : signedOverflowFlag .roundAway 4 3 2 1 7 = true ∧
    signedOverflowFlag .truncate 4 3 2 1 7 = false :=
  ⟨rounding_overflow_now_flagged.1, rounding_overflow_now_flagged.2.1⟩

example (q : Quant) (o : OverflowMode) :
    convertOfSentQuantizationLabel q ∈ convertOfQuantizationOptions ∧
    convertOfSentOverflowLabel o ∈ convertOfOverflowOptions :=
  convertOf_sent_labels_in_popups q o

example (q : Quant) (o : OverflowMode) (outputSigned misc of complex : Bool) :
    (rawModeWitness q o outputSigned misc of complex).resolve =
      .ok (.circuit ⟨List.replicate (if complex then 2 else 1) (modeWitnessLane q o outputSigned),
        0, misc, of, complex⟩) :=
  all_modes_and_interfaces_resolve q o outputSigned misc of complex

example (isLib : Bool) (ud : SavedUserData) (args : List MatlabValue) (h : Nat) :
    invalidateStateRecord (some ud) = some { ud with stateHash := none } ∧
    (invalidateStateRecord (some ud)).map (·.snapshot) = some ud.snapshot ∧
    (invalidateStateRecord (some ud)).map (·.parameters) = some ud.parameters ∧
    sameStateCheck isLib (invalidateStateRecord (some ud)) args h = false ∧
    sameStateExactCheck isLib (invalidateStateRecord (some ud)) args h = false :=
  invalidateStateRecord_preserves_snapshot_and_misses isLib ud args h

example (c : Configuration) (ty : BusType) (fields : List (Nat × Nat))
    (hv : WordsValid fields) (hf : fields.map Prod.fst = c.lanes.map (·.nIn))
    (hw : inputWidth c ≤ ty.width) (low : Nat) (hl : low < 2 ^ (ty.width - inputWidth c))
    (input : BusWord ty.width)
    (hi : input.val = packWords fields * 2 ^ (ty.width - inputWidth c) + low)
    (i : LaneIndex c) :
    sliceLane c ty i input = (fields.map Prod.snd).getD i.val 0 :=
  sliceLane_packWords c ty fields hv hf hw low hl input hi i

example (latency event : Nat) :
    (publicOutput (flagConfiguration latency) flagType
      (outputAt (sourceCircuit (flagConfiguration latency) flagType) (flagInput event)
        (event + latency))).overflow = some 1 := by
  rw [nonzero_public_overflow_exact]
  simp

example (latency event : Nat) :
    (publicOutput (roundingFlagConfiguration latency) flagType
      (outputAt (sourceCircuit (roundingFlagConfiguration latency) flagType)
        (roundingFlagInput event) (event + latency))).overflow = some 1 := by
  rw [nonzero_rounding_overflow_flag_exact]
  simp

example (latency event : Nat) :
    (publicOutput (unsignedOutConfiguration latency) flagType
      (outputAt (sourceCircuit (unsignedOutConfiguration latency) flagType)
        (unsignedOutInput event) (event + latency))).overflow = some 1 := by
  rw [(nonzero_unsigned_overflow_exact latency event (event + latency)).2]
  simp

end Casper.BusConvertFamily.PublicClient
