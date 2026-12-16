/- Resolved drawing at xzackli/mlib_devel 6989d899ee09873333fdad1b6c182869bcfa027f. -/
import CasperLean.Blocks.RcmultArithmetic

namespace Casper.Rcmult
open Casper.HW

inductive Node | d | sin | cos | mult0 | mult1 | real | imag
  deriving DecidableEq, Repr

def nodeName : Node → String
  | .d => "d" | .sin => "sin" | .cos => "cos"
  | .mult0 => "Mult0" | .mult1 => "Mult1"
  | .real => "real" | .imag => "imag"

def installed (L : ℕ) (c : ChildConfig) : ChildConfig :=
  if L = 0 then { c with behavioral := true, embedded := false } else c

def installedName (L : ℕ) : Node → String
  | .mult0 => if L = 0 then "Mult0_comb" else "Mult0"
  | .mult1 => if L = 0 then "Mult1_comb" else "Mult1"
  | n => nodeName n

/-- The active path is shared. Different child names avoid reusing combinational
implementation settings on a subsequent positive retune. -/
def drawing (L : ℕ) (realConfig imagConfig : ChildConfig) : Netlist Node :=
  Netlist.mk
    [(.d, .inport 1), (.sin, .inport 2), (.cos, .inport 3),
     (.mult0, primitive (installed L realConfig) L), (.mult1, primitive (installed L imagConfig) L),
     (.real, .outport 1), (.imag, .outport 2)]
    [⟨.cos, 1, .mult0, 2⟩, ⟨.sin, 1, .mult1, 2⟩,
     ⟨.d, 1, .mult1, 1⟩, ⟨.d, 1, .mult0, 1⟩,
     ⟨.mult0, 1, .real, 1⟩, ⟨.mult1, 1, .imag, 1⟩]
    (installedName L)

/-- Standalone interface retained for callers of the positive pipeline. -/
def machine (L : ℕ) (rc ic : ChildConfig) : Netlist Node :=
  if L = 0 then Netlist.mk [] [] (fun _ => "") else drawing L rc ic

def generate (owned : Bool) (L : ℕ) (rc ic : ChildConfig) : Netlist Node :=
  if owned && L == 0 then drawing 0 rc ic else machine L rc ic

/-- Ownership is derived from the immediate parent, outside the public mask. -/
def mixerOwned (parentType parentMask : String) : Bool :=
  parentType == "block" && parentMask == "mixer"

structure Config where
  multLatency : ℤ := 0
  owned : Bool := false
  realConfig : ChildConfig := {}
  imagConfig : ChildConfig := {}

/-- This diagnostic belongs to the Lean integer adapter. The source itself
passes a nonzero negative value through to vendor block configuration. -/
def checked (p : Config) : Except String (Netlist Node) :=
  if p.multLatency < 0 then .error "rcmult: negative resolved latency (Lean adapter)"
  else .ok (generate p.owned p.multLatency.toNat p.realConfig p.imagConfig)

/-- Explicit resolution boundary: absence does not silently acquire the mask
default. This adapter does not implement MATLAB get_var or expression evaluation. -/
def resolveLatency : Option ℤ → Except String ℤ
  | none => .error "rcmult: missing resolved mult_latency (Lean adapter)"
  | some z => .ok z

/-- Assignment order from params{:}. Positions of multiplier children are
numeric vectors while port positions are character vectors. -/
def assigned (comb : Bool) : List (String × String) :=
  [("n_bits", "8"), ("bin_pt", "2")] ++
  (if comb then [("use_behavioral_HDL", "on"), ("use_embedded", "off")] else []) ++
  [("latency", "double(mult_latency)"), ("use_rpm", "off"),
   ("placement_style", "Rectangular shape")]

def sourceAssignedParams := assigned false

/-- Source graphical metadata, kept separate from arithmetic semantics. -/
def sourcePosition : Node → String
  | .d => "[15 33 45 47]"
  | .sin => "[75 138 105 152]"
  | .cos => "[75 58 105 72]"
  | .mult0 => "[160 27 210 78]"
  | .mult1 => "[160 107 210 158]"
  | .real => "[235 48 265 62]"
  | .imag => "[235 128 265 142]"

inductive Placement
  | text (s : String)
  | vector (coords : List ℕ)
  deriving DecidableEq

def placement : Node → Placement
  | .mult0 => .vector [160,27,210,78]
  | .mult1 => .vector [160,107,210,158]
  | n => .text (sourcePosition n)

def settings (comb : Bool) : Node → List (String × String)
  | .d | .real => [("Port", "1")]
  | .sin | .imag => [("Port", "2")]
  | .cos => [("Port", "3")]
  | .mult0 | .mult1 => assigned comb

def inventory (owned : Bool) (L : ℕ) (rc ic : ChildConfig) :=
  let nl := generate owned L rc ic
  nl.blocks.map fun (n,p) =>
    (nl.name n, (match p with
      | .inport _ => "built-in/Inport"
      | .outport _ => "built-in/Outport"
      | _ => p.kind), settings (L == 0) n, placement n)

def routes (owned : Bool) (L : ℕ) (rc ic : ChildConfig) :=
  (generate owned L rc ic).wires.map fun w => (w, "autorouting", "on")

end Casper.Rcmult
