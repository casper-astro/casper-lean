/- Zero-initialized bus_single_port_ram drawing from bus_single_port_ram_init.m
at 0b8150e7eac330f9a32a30974579a92c6bc01218.

This transcription takes already expanded, matched width/BP vectors and the zero
translated initialization matrix. It preserves the source drawing and nested block
semantics. Scalar-mask expansion, arbitrary initial values, and numerical equivalence
of doubles2unsigned are separate obligations. Unsupported-domain errors below are
explicitly distinguished from errors raised by the MATLAB source.
-/
import CasperLean.Blocks.BusSinglePortRamPlan

namespace Casper.Blocks
open Casper.HW

structure BusSinglePortRamZeroP where
  /-- Expanded n_bits and bin_pts, one pair per initialization-matrix column. -/
  lanes : List (ℕ × ℤ) := [(36,0)]
  depth : ℕ := 8192
  maxFanout : ℕ := 1
  memType : String := "Distributed memory"
  optimization : String := "Speed"
  async : Bool := false
  misc : Bool := false
  bramLatency : ℕ := 1
  fanLatency : ℕ := 0
  addrRegister : Bool := true
  addrImplementation : String := "behavioral"
  dinRegister : Bool := true
  dinImplementation : String := "behavioral"
  weRegister : Bool := true
  weImplementation : String := "behavioral"
  enRegister : Bool := true
  enImplementation : String := "behavioral"
  deriving Repr

inductive BSR
  | addr | din | we | en | misci
  | repAddr | ddin | repWe | repEn
  | debusAddr | debusDin | debusWe | debusEn | dmisc0
  | bram (i : ℕ) | den | dmisc1 | bussify | dout | dvalid | misco
  deriving DecidableEq, Repr

def busSpramZeroName : BSR → String
  | .addr => "addr" | .din => "din" | .we => "we" | .en => "en" | .misci => "misci"
  | .repAddr => "rep_addr" | .ddin => "ddin" | .repWe => "rep_we" | .repEn => "rep_en"
  | .debusAddr => "debus_addr" | .debusDin => "debus_din" | .debusWe => "debus_we"
  | .debusEn => "debus_en" | .dmisc0 => "dmisc0" | .bram i => s!"bram{i}"
  | .den => "den" | .dmisc1 => "dmisc1" | .bussify => "din_bussify"
  | .dout => "dout" | .dvalid => "dvalid" | .misco => "misco"

def busSpramZeroBits (p : BusSinglePortRamZeroP) : ℕ := (p.lanes.map Prod.fst).sum
def busSpramZeroCount (p : BusSinglePortRamZeroP) (word : ℕ) : ℕ :=
  busSpramBankCount (busSpramZeroBits p) word
def busSpramZeroReplications (p : BusSinglePortRamZeroP) (word : ℕ) : ℕ :=
  busSpramBankCount (busSpramZeroCount p word) p.maxFanout
def busSpramZeroAddrWidth (p : BusSinglePortRamZeroP) : ℕ :=
  if p.depth≤1 then 0 else Nat.log2 (p.depth-1)+1

/-- Original replica choice for bank i, using one-based physical ports. -/
def busSpramZeroControlPort (p : BusSinglePortRamZeroP) (word i : ℕ) : ℕ :=
  i % busSpramZeroReplications p word + 1

/-- Source UserData.initVector for each bank in this zero-initialized domain.
The structured UserData itself is not representable in Prim's string-only parameters. -/
def busSpramZeroUserData (p : BusSinglePortRamZeroP) : Array ℕ := Array.replicate p.depth 0

def busSpramZeroRep (p : BusSinglePortRamZeroP) (word : ℕ)
    (register : Bool) (implementation : String) : Prim :=
  let r := busSpramZeroReplications p word
  let latency := if register then p.fanLatency else 0
  .lib "casper_library_bus/bus_replicate"
    [("replication",toString r),("csp_latency",toString latency),("misc","off"),
      ("implementation",implementation)] 1 1
    (Netlist.sem 64 (busReplicate ⟨r,latency,false,implementation="behavioral"⟩))

def busSpramZeroFormatParams : List (String × String) :=
  [("show_format","on"),("outputToWorkspace","off"),("variablePrefix",""),
    ("outputToModelAsWell","on")]

def busSpramZeroEqual (count width : ℕ) (arith : ℤ) : Prim :=
  let ws : List ℤ := List.replicate count width
  let zs : List ℤ := List.replicate count 0
  let ats := List.replicate count arith
  .lib "casper_library_flow_control/bus_expand"
    ([("mode","divisions of equal size"),("outputNum",toString count),
      ("outputWidth",mat2str ws),("outputBinaryPt",mat2str zs),
      ("outputArithmeticType",mat2str ats)] ++ busSpramZeroFormatParams) 1 count
    (Netlist.sem 64 (busExpand ⟨true,count,ws,zs,ats⟩))

def busSpramZeroDataExpand (p : BusSinglePortRamZeroP) (word : ℕ) : Prim :=
  let ws := (busSpramBankWidths (busSpramZeroBits p) word).map Int.ofNat
  let count := busSpramZeroCount p word
  let zs : List ℤ := List.replicate count 0
  .lib "casper_library_flow_control/bus_expand"
    ([("mode","divisions of arbitrary size"),("outputWidth",mat2str ws),
      ("outputBinaryPt",mat2str zs),("outputArithmeticType",mat2str zs)] ++
      busSpramZeroFormatParams) 1 count
    (Netlist.sem 64 (busExpand ⟨false,0,ws,zs,zs⟩))

/-- Actual scalar RAM primitive semantics, with the original UserData reference string.
Read-before-write memory starts with busSpramZeroUserData's all-zero words. -/
def busSpramZeroRam (p : BusSinglePortRamZeroP) : Prim :=
  .lib "xbsIndex_r4/Single Port RAM"
    [("UserDataPersistent","on"),("depth",toString p.depth),
      ("write_mode","Read Before Write"),("en",Prim.onOff p.async),
      ("optimize",p.optimization),("distributed_mem",p.memType),
      ("latency",toString p.bramLatency),
      ("initVector","getfield(get_param(gcb, 'UserData'), 'initVector')")]
    (if p.async then 4 else 3) 1 (spramSem p.depth p.bramLatency p.async)

/-- Primitive associated with each source block identity. -/
def busSpramZeroPrim (p : BusSinglePortRamZeroP) (word : ℕ) : BSR → Prim
  | .addr => .inport 1 | .din => .inport 2 | .we => .inport 3 | .en => .inport 4
  | .misci => .inport (if p.async then 5 else 4)
  | .repAddr => busSpramZeroRep p word p.addrRegister p.addrImplementation
  | .ddin => .delay (if p.dinRegister then p.fanLatency else 0) (p.dinImplementation != "core")
  | .repWe => busSpramZeroRep p word p.weRegister p.weImplementation
  | .repEn => busSpramZeroRep p word p.enRegister p.enImplementation
  | .debusAddr => busSpramZeroEqual (busSpramZeroReplications p word) (busSpramZeroAddrWidth p) 0
  | .debusDin => busSpramZeroDataExpand p word
  | .debusWe | .debusEn => busSpramZeroEqual (busSpramZeroReplications p word) 1 2
  | .dmisc0 => .delay p.fanLatency true
  | .bram _ => busSpramZeroRam p
  | .den | .dmisc1 => .delay p.bramLatency true
  | .bussify => bussifyPrim (busSpramZeroCount p word)
  | .dout => .outport 1 | .dvalid => .outport 2
  | .misco => .outport (if p.async then 3 else 2)

/-- Source creation order, including every conditional input and output. -/
def busSpramZeroNodes (p : BusSinglePortRamZeroP) (word : ℕ) : List BSR :=
  [.addr,.din,.we] ++ (if p.async then [.en] else []) ++
  (if p.misc then [.misci] else []) ++ [.repAddr,.ddin,.repWe] ++
  (if p.async then [.repEn] else []) ++ [.debusAddr,.debusDin,.debusWe] ++
  (if p.async then [.debusEn] else []) ++ (if p.misc then [.dmisc0] else []) ++
  (List.range (busSpramZeroCount p word)).map BSR.bram ++
  (if p.async then [.den] else []) ++ (if p.misc then [.dmisc1] else []) ++
  [.bussify,.dout] ++ (if p.async then [.dvalid] else []) ++
  (if p.misc then [.misco] else [])

/-- Source wire order. Enable-valid is driven from the last replicated enable port. -/
def busSpramZeroWires (p : BusSinglePortRamZeroP) (word : ℕ) : List (Wire BSR) :=
  [⟨.addr,1,.repAddr,1⟩,⟨.din,1,.ddin,1⟩,⟨.we,1,.repWe,1⟩] ++
  (if p.async then [⟨.en,1,.repEn,1⟩] else []) ++
  [⟨.repAddr,1,.debusAddr,1⟩,⟨.ddin,1,.debusDin,1⟩,⟨.repWe,1,.debusWe,1⟩] ++
  (if p.async then [⟨.repEn,1,.debusEn,1⟩] else []) ++
  (if p.misc then [⟨.misci,1,.dmisc0,1⟩] else []) ++
  (List.range (busSpramZeroCount p word)).flatMap (fun i =>
    [⟨.debusAddr,busSpramZeroControlPort p word i,.bram i,1⟩,
     ⟨.debusDin,i+1,.bram i,2⟩,⟨.debusWe,busSpramZeroControlPort p word i,.bram i,3⟩] ++
    if p.async then [⟨.debusEn,busSpramZeroControlPort p word i,.bram i,4⟩] else []) ++
  (if p.async then [⟨.debusEn,busSpramZeroReplications p word,.den,1⟩] else []) ++
  (if p.misc then [⟨.dmisc0,1,.dmisc1,1⟩] else []) ++
  (List.range (busSpramZeroCount p word)).map (fun i => ⟨.bram i,1,.bussify,i+1⟩) ++
  [⟨.bussify,1,.dout,1⟩] ++
  (if p.async then [⟨.den,1,.dvalid,1⟩] else []) ++
  (if p.misc then [⟨.dmisc1,1,.misco,1⟩] else [])

def busSpramZeroRaw (p : BusSinglePortRamZeroP) (word : ℕ) : Netlist BSR :=
  ⟨(busSpramZeroNodes p word).map (fun k => (k,busSpramZeroPrim p word k)),
    busSpramZeroWires p word,busSpramZeroName⟩

/-- Matched-vector, translated-zero domain of the original initializer.
Domain-error strings describe unsupported source cases, not invented MATLAB exceptions. -/
def busSinglePortRamZero (p : BusSinglePortRamZeroP) : Except String (Netlist BSR) := do
  if p.lanes=[] then throw "bus_single_port_ram: empty width vector outside transcription domain"
  if (p.lanes.headD (0,0)).1=0 then return Netlist.mk [] [] busSpramZeroName
  if p.depth<2 ∨ p.maxFanout=0 ∨ p.lanes.any (fun x => x.1=0) then
    throw "bus_single_port_ram: unsupported depth, fanout, or nonpositive width"
  let some word := busSpramWordSize? p.depth (busSpramZeroBits p) p.optimization |
    throw "bus_single_port_ram: source layout loop does not terminate"
  return (busSpramZeroRaw p word).clean

end Casper.Blocks
