/-
  bus_register, CASPER m2025a 6989d899ee09873333fdad1b6c182869bcfa027f.
  The source-resolved mask and its actual hierarchical Netlist.run entry point.
  -/
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Blocks.BusExpandEqualBoolRunProofs
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.IndexedRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Resolved integer row-vector mask. The initializer fallback is [8]; the
library mask has [] instead. No signedness, binary-point, or latency parameter
exists: the packed data is split into unsigned integer fields. -/
structure BusRegisterP where
  nBits : List ℤ := [8]
  reset : Bool := true
  enable : Bool := true
  cmplx : Bool := true
  misc : Bool := true
  deriving DecidableEq, Repr

def busRegisterMaskDefault : BusRegisterP := { nBits := [] }
def busRegisterFallbackDefault : BusRegisterP := {}

namespace BusRegister

inductive Node
  | din | rst | en | misci | dinExpand | rstExpand | enExpand
  | reg (q : ℕ) | dmisc | doutCompress | dout | misco
  deriving DecidableEq, Repr, Inhabited

def widths (p : BusRegisterP) : List ℤ :=
  p.nBits.map fun w => if p.cmplx then 2*w else w

def resolvedWidths (p : BusRegisterP) : List ℕ := (widths p).map Int.toNat

def dataLanes (ws : List ℕ) : List BusExpandLane := ws.map fun w => ⟨w,0,false⟩

def nodes (ws : List ℕ) (r e m : Bool) : List Node :=
  [.din] ++ (if r then [.rst] else []) ++ (if e then [.en] else []) ++
  (if m then [.misci] else []) ++ [.dinExpand] ++
  (if r then [.rstExpand] else []) ++ (if e then [.enExpand] else []) ++
  (List.range ws.length).map Node.reg ++ (if m then [.dmisc] else []) ++
  [.doutCompress,.dout] ++ (if m then [.misco] else [])

def resetPort : ℕ := 2
def enablePort (r : Bool) : ℕ := 2 + if r then 1 else 0
def miscPort (r e : Bool) : ℕ := 2 + (if r then 1 else 0) + if e then 1 else 0

/-- Parameters explicitly supplied to the two bus_expand children. Display and
workspace switches are retained, although they do not change these child values. -/
def expandUI : List (String × String) :=
  [("show_format","on"),("outputToWorkspace","off"),("variablePrefix",""),
   ("outputToModelAsWell","on")]

def bracket (xs : List ℤ) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

def dataPrim (ws : List ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    ([("mode","divisions of arbitrary size"),
      ("outputWidth",bracket (ws.map Int.ofNat)),
      ("outputBinaryPt",bracket (List.replicate ws.length 0)),
      ("outputArithmeticType",bracket (List.replicate ws.length 0))] ++ expandUI)
    1 ws.length (Netlist.sem 64 (busExpand (busExpandParams (dataLanes ws))))

def controlPrim (N : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    ([("mode","divisions of equal size"),("outputNum",toString N),
      ("outputWidth","1"),("outputBinaryPt","0"),("outputArithmeticType","2")] ++ expandUI)
    1 N (Netlist.sem 64 (busExpand ⟨true,N,[1],[0],[2]⟩))

def prim (ws : List ℕ) (r e : Bool) : Node → Prim
  | .din => .inport 1 | .rst => .inport resetPort
  | .en => .inport (enablePort r) | .misci => .inport (miscPort r e)
  | .dinExpand => dataPrim ws | .rstExpand | .enExpand => controlPrim ws.length
  | .reg _ => .regRE r e 0
  | .dmisc => .delay 1 true
  | .doutCompress => .lib "casper_library_flow_control/bus_create"
      [("inputNum",toString ws.length)] ws.length 1 (Netlist.sem 64 (busCreate ws.length))
  | .dout => .outport 1 | .misco => .outport 2

def deps (ws : List ℕ) (r e : Bool) : Node → List (Node × ℕ)
  | .dinExpand => [(.din,1)] | .rstExpand => [(.rst,1)] | .enExpand => [(.en,1)]
  | .reg q => [(.dinExpand,q+1)] ++ (if r then [(.rstExpand,q+1)] else []) ++
      (if e then [(.enExpand,q+1)] else [])
  | .dmisc => [(.misci,1)]
  | .doutCompress => (List.range ws.length).map fun q => (.reg q,1)
  | .dout => [(.doutCompress,1)] | .misco => [(.dmisc,1)]
  | _ => []

def name : Node → String
  | .din => "din" | .rst => "rst" | .en => "en" | .misci => "misci"
  | .dinExpand => "din_expand" | .rstExpand => "rst_expand" | .enExpand => "en_expand"
  | .reg q => "reg" ++ toString (q+1) | .dmisc => "dmisc"
  | .doutCompress => "dout_compress" | .dout => "dout" | .misco => "misco"

/-- The source's ordered nodes and wiring. Edges are enumerated by destination
port, so every declared input is connected exactly once. -/
def drawing (ws : List ℕ) (r e m : Bool) : Netlist Node where
  blocks := (nodes ws r e m).map fun k => (k,prim ws r e k)
  wires := (nodes ws r e m).flatMap fun k =>
    (List.range (deps ws r e k).length).map fun j =>
      let d := (deps ws r e k).getD j (.din,1)
      ⟨d.1,d.2,k,j+1⟩
  name := name

def empty : Netlist Node := ⟨[],[],name⟩

def index (ws : List ℕ) (r e m : Bool) : Node → ℕ :=
  let R := if r then 1 else 0
  let E := if e then 1 else 0
  let M := if m then 1 else 0
  let B := 2+2*R+2*E+M
  fun k => match k with
  | .din => 0 | .rst => 1 | .en => 1+R | .misci => 1+R+E
  | .dinExpand => 1+R+E+M | .rstExpand => 2+R+E+M
  | .enExpand => 2+2*R+E+M | .reg q => B+q
  | .dmisc => B+ws.length | .doutCompress => B+ws.length+M
  | .dout => B+ws.length+M+1 | .misco => B+ws.length+M+2

/-- Check before adding, as in the uint64 Slice-offset accumulator. -/
def fitsOffsets (used : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws => decide (w ≤ 9007199254740992 - used) && fitsOffsets (used + w) ws

theorem fitsOffsets_iff (used : ℕ) (ws : List ℕ) (h : used ≤ 2^53) :
    fitsOffsets used ws = true ↔ used + ws.sum ≤ 2^53 := by
  induction ws generalizing used with
  | nil => simp only [fitsOffsets,List.sum_nil,add_zero,true_iff]; exact h
  | cons w ws ih =>
    simp only [fitsOffsets,Bool.and_eq_true,decide_eq_true_eq,List.sum_cons]
    by_cases hw : used + w ≤ 2^53
    · rw [ih _ hw]
      omega
    · omega

theorem fits_zero (ws : List ℕ) :
    fitsOffsets 0 ws = true ↔ ws.sum ≤ 2^53 := by
  simpa using fitsOffsets_iff 0 ws (by decide)

end BusRegister

/-- Parent validation precedes redraw. The first error label identifies
validateattributes independently of localized MATLAB diagnostics. -/
def busRegisterResolved (ws : List ℤ) (reset enable misc : Bool) :
    Except String (Netlist BusRegister.Node) :=
  if ws=[] then .ok BusRegister.empty
  else if ∀ w∈ws, 0<w then
    if BusRegister.fitsOffsets 0 (ws.map Int.toNat) then
      .ok (BusRegister.drawing (ws.map Int.toNat) reset enable misc)
    else .error "Total bus width exceeds the exact integer range for Slice offsets"
  else .error "bus_register_init: invalid n_bits"

/-- Integer mask adapter. Positivity is invariant under complex scaling. -/
def busRegister (p : BusRegisterP) : Except String (Netlist BusRegister.Node) :=
  busRegisterResolved (BusRegister.widths p) p.reset p.enable p.misc

/-- Rewriting under `Netlist.sem`. Proving this here realizes Lean's generated
congruence lemma once in the root family module, so the importing family modules
reuse it instead of each serializing a duplicate. -/
theorem BusRegister.sem_congr_arg (fuel : ℕ) (a b : Except String (Netlist BusRegister.Node))
    (h : a=b) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel a ins T=Netlist.sem fuel b ins T := by
  simp [h]

/-- Unfolding the generated primitive table here realizes its equation lemmas
once in the defining module; importing family modules reuse them. -/
theorem BusRegister.prim_reg (ws : List ℕ) (r e : Bool) (q : ℕ) :
    BusRegister.prim ws r e (.reg q)=.regRE r e 0 := by
  simp [BusRegister.prim]

theorem BusRegister.dataPrim_arity (ws : List ℕ) : (BusRegister.dataPrim ws).arity=1 := by
  simp [BusRegister.dataPrim,Prim.arity]

theorem BusRegister.controlPrim_arity (N : ℕ) : (BusRegister.controlPrim N).arity=1 := by
  simp [BusRegister.controlPrim,Prim.arity]

theorem busRegisterResolved_empty (r e m : Bool) :
    busRegisterResolved [] r e m=.ok BusRegister.empty := by
  simp [busRegisterResolved]

end Casper.Blocks

namespace Casper.Blocks.BusRegister
open Casper.HW

/- A second, closed description of the entire public drawing. Each lib
value includes the parameters, arities and actual semantic callback. -/
def inventory (n : ℕ) (r e m : Bool) : List Node :=
  [.din] ++ (if r then [.rst] else []) ++ (if e then [.en] else []) ++
    (if m then [.misci] else []) ++ [.dinExpand] ++
    (if r then [.rstExpand] else []) ++ (if e then [.enExpand] else []) ++
    (List.range n).map Node.reg ++ (if m then [.dmisc] else []) ++
    [.doutCompress,.dout] ++ (if m then [.misco] else [])

def sourcePrim (ws : List ℕ) (r e : Bool) : Node → Prim
  | .din => .inport 1
  | .rst => .inport 2
  | .en => .inport (2 + if r then 1 else 0)
  | .misci => .inport (2 + (if r then 1 else 0) + if e then 1 else 0)
  | .dinExpand => .lib "casper_library_flow_control/bus_expand"
      [("mode","divisions of arbitrary size"),
       ("outputWidth","[" ++ " ".intercalate ((ws.map Int.ofNat).map toString) ++ "]"),
       ("outputBinaryPt","[" ++ " ".intercalate ((List.replicate ws.length (0:ℤ)).map toString) ++ "]"),
       ("outputArithmeticType","[" ++ " ".intercalate ((List.replicate ws.length (0:ℤ)).map toString) ++ "]"),
       ("show_format","on"),("outputToWorkspace","off"),("variablePrefix",""),
       ("outputToModelAsWell","on")] 1 ws.length
      (Netlist.sem 64 (busExpand (busExpandParams (ws.map fun w => ⟨w,0,false⟩))))
  | .rstExpand | .enExpand => .lib "casper_library_flow_control/bus_expand"
      [("mode","divisions of equal size"),("outputNum",toString ws.length),("outputWidth","1"),
       ("outputBinaryPt","0"),("outputArithmeticType","2"),("show_format","on"),
       ("outputToWorkspace","off"),("variablePrefix",""),("outputToModelAsWell","on")]
      1 ws.length (Netlist.sem 64 (busExpand ⟨true,ws.length,[1],[0],[2]⟩))
  | .reg _ => .regRE r e 0
  | .dmisc => .delay 1 true
  | .doutCompress => .lib "casper_library_flow_control/bus_create"
      [("inputNum",toString ws.length)] ws.length 1 (Netlist.sem 64 (busCreate ws.length))
  | .dout => .outport 1
  | .misco => .outport 2

def sources (n : ℕ) (r e : Bool) : Node → List (Node × ℕ)
  | .dinExpand => [(.din,1)]
  | .rstExpand => [(.rst,1)]
  | .enExpand => [(.en,1)]
  | .reg q => [(.dinExpand,q+1)] ++ (if r then [(.rstExpand,q+1)] else []) ++
      (if e then [(.enExpand,q+1)] else [])
  | .dmisc => [(.misci,1)]
  | .doutCompress => (List.range n).map fun i => (.reg i,1)
  | .dout => [(.doutCompress,1)]
  | .misco => [(.dmisc,1)]
  | _ => []

def label : Node → String
  | .din => "din" | .rst => "rst" | .en => "en" | .misci => "misci"
  | .dinExpand => "din_expand" | .rstExpand => "rst_expand" | .enExpand => "en_expand"
  | .reg i => s!"reg{i+1}" | .dmisc => "dmisc" | .doutCompress => "dout_compress"
  | .dout => "dout" | .misco => "misco"

theorem graph_contract (ws : List ℕ) (r e m : Bool) :
    (drawing ws r e m).blocks =
      (inventory ws.length r e m).map (fun k => (k,sourcePrim ws r e k)) ∧
    (drawing ws r e m).wires =
      (inventory ws.length r e m).flatMap (fun dst =>
        (List.range (sources ws.length r e dst).length).map (fun j =>
          let src := (sources ws.length r e dst).getD j (.din,1)
          ⟨src.1,src.2,dst,j+1⟩)) ∧
    (drawing ws r e m).name = label ∧ empty.blocks = [] ∧ empty.wires = [] := by
  have hp : prim ws r e = sourcePrim ws r e := by funext k; cases k <;> rfl
  have hd : deps ws r e = sources ws.length r e := by funext k; cases k <;> rfl
  unfold drawing
  rw [hp,hd]
  exact ⟨rfl,rfl,by funext k; cases k <;> rfl,rfl,rfl⟩

theorem exact_defaults :
    busRegisterMaskDefault = ⟨[],true,true,true,true⟩ ∧
    busRegisterFallbackDefault = ⟨[8],true,true,true,true⟩ := ⟨rfl,rfl⟩

end Casper.Blocks.BusRegister
