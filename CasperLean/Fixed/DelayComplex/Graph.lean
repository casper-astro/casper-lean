import CasperLean.Fixed.DelayComplex.Cache

namespace Casper.Fixed.DelayComplex

/-- Local endpoints use one-based output and input port numbers. -/
abbrev Wire := String × Nat × String × Nat

inductive Device
  | din
  | constant (high : Bool)
  | counter (bits terminal : Nat) (dsp rpm hdl : Bool)
  | readBeforeWrite (capacity latency : Nat)
  | delay (latency : Nat) (enabled retiming : Bool)
  | dout
  deriving DecidableEq

structure Core where
  nodes : List Device
  wires : List Wire
  deriving DecidableEq

def core (p : Config) (dsp : Bool) : Core :=
  if p.bram then
    let w := width p.depth
    ⟨[.din, .constant true, .counter w (p.depth-p.latency-1) dsp dsp (!dsp),
      .readBeforeWrite (2^w) p.latency, .dout],
     [("counter",1,"ram",1), ("din",1,"ram",2), ("constant",1,"ram",3), ("ram",1,"dout",1)]⟩
  else
    ⟨[.din, .delay p.depth false true, .dout],
     [("din",1,"dly",1), ("dly",1,"dout",1)]⟩

theorem bram_core (p : Config) (h : p.bram = true) (dsp : Bool) :
    core p dsp =
    ⟨[.din, .constant true,
      .counter (width p.depth) (p.depth-p.latency-1) dsp dsp (!dsp),
      .readBeforeWrite (2 ^ width p.depth) p.latency, .dout],
     [("counter",1,"ram",1), ("din",1,"ram",2), ("constant",1,"ram",3), ("ram",1,"dout",1)]⟩ := by
  simp [core, h]

theorem slr_core (p : Config) (h : p.bram = false) (dsp : Bool) :
    core p dsp = ⟨[.din, .delay p.depth false true, .dout],
      [("din",1,"dly",1), ("dly",1,"dout",1)]⟩ := by simp [core, h]

/-- Normalized synchronous primitive networks. Reject incomplete or disconnected networks. -/
def evaluate (c : Core) (x : Stream) : Option Stream :=
  match c.nodes with
  | [.din, .delay d false true, .dout] =>
    if c.wires = [("din",1,"dly",1), ("dly",1,"dout",1)] then some (shift d x) else none
  | [.din, .constant true, .counter w last _ _ _, .readBeforeWrite cap l, .dout] =>
    if c.wires = [("counter",1,"ram",1), ("din",1,"ram",2), ("constant",1,"ram",3),
       ("ram",1,"dout",1)] ∧ cap = 2^w then some (ram last cap l x) else none
  | _ => none

theorem core_delay (p : Config) (hp : Legal p) (hd : p.depth ≠ 0) (dsp : Bool) (x : Stream) :
    evaluate (core p dsp) x = some (fun t => if t < p.depth then 0 else x (t-p.depth)) := by
  cases hb : p.bram
  · rw [slr_core p hb]
    change some (shift p.depth x) = _
    apply congrArg some
    funext t
    unfold shift
    split <;> split <;> first | rfl | omega
  · have hl := (hp hb).resolve_left hd
    rw [bram_core p hb]
    have hw := width_bounds p.depth
    simp only [evaluate, and_self, ↓reduceIte, Option.some.injEq]
    funext t
    rw [ram_delay _ _ _ (by omega) (by omega), Nat.sub_add_cancel (by omega)]

inductive Node
  | input (name : String)
  | split (bits : Nat) (point : Int)
  | realDelay (c : Core)
  | imagDelay (c : Core)
  | join
  | output (name : String)
  deriving DecidableEq

structure Diagram where
  nodes : List Node
  wires : List Wire
  label : String
  deriving DecidableEq

structure Ports where
  input : String
  output : String

def mode (p : Config) : String :=
  if p.depth = 0 then "bypass" else if p.bram then "delay_bram" else "delay_slr"

def generatedNodes (p : Config) (io : Ports) (r i : Core) : List Node :=
  [.input io.input, .split p.bits p.point] ++
  (if p.depth = 0 then [] else [.realDelay r, .imagDelay i]) ++ [.join, .output io.output]

def generatedWires (p : Config) (io : Ports) : List Wire :=
  [(io.input,1,"c_to_ri",1), ("ri_to_c",1,io.output,1)] ++
  if p.depth = 0 then [("c_to_ri",1,"ri_to_c",1), ("c_to_ri",2,"ri_to_c",2)]
  else [("c_to_ri",1,"delay1",1), ("delay1",1,"ri_to_c",1),
        ("c_to_ri",2,"delay2",1), ("delay2",1,"ri_to_c",2)]

def drawing (p : Config) (io : Ports) (r i : Core) : Diagram :=
  ⟨generatedNodes p io r i, generatedWires p io, "depth = " ++ toString p.depth ++ "\n" ++ mode p⟩

theorem bypass_graph (p : Config) (io : Ports) (r i : Core) (hz : p.depth = 0) :
    drawing p io r i =
      ⟨[.input io.input, .split p.bits p.point, .join, .output io.output],
       [(io.input,1,"c_to_ri",1), ("ri_to_c",1,io.output,1),
        ("c_to_ri",1,"ri_to_c",1), ("c_to_ri",2,"ri_to_c",2)], "depth = 0\nbypass"⟩ := by
  simp only [drawing, generatedNodes, generatedWires, mode, hz, ↓reduceIte]
  rfl

theorem positive_graph (p : Config) (io : Ports) (r i : Core) (hd : p.depth ≠ 0) :
    drawing p io r i =
      ⟨[.input io.input, .split p.bits p.point, .realDelay r, .imagDelay i, .join, .output io.output],
       [(io.input,1,"c_to_ri",1), ("ri_to_c",1,io.output,1),
        ("c_to_ri",1,"delay1",1), ("delay1",1,"ri_to_c",1),
        ("c_to_ri",2,"delay2",1), ("delay2",1,"ri_to_c",2)],
       "depth = " ++ toString p.depth ++ (if p.bram then "\ndelay_bram" else "\ndelay_slr")⟩ := by
  cases hb : p.bram <;> simp [drawing, generatedNodes, generatedWires, mode, hd, hb, String.append_assoc]

structure Word where
  bits : Nat
  payload : Nat
  deriving DecidableEq

structure Lane where
  bits : Nat
  point : Int
  signed : Bool
  payload : Nat
  deriving DecidableEq

def splitWord (n : Nat) (bp : Int) (x : Word) : Lane × Lane :=
  (⟨n,bp,true,x.payload / 2^(x.bits-n) % 2^n⟩, ⟨n,bp,true,x.payload % 2^n⟩)

def joinWord (n r i : Nat) : Word := ⟨n+n,r * 2^n + i⟩

theorem converters (n : Nat) (bp : Int) (x : Word) (r i : Nat) :
    splitWord n bp x = (⟨n,bp,true,x.payload / 2^(x.bits-n) % 2^n⟩,
                        ⟨n,bp,true,x.payload % 2^n⟩) ∧
    joinWord n r i = ⟨n+n,r * 2^n + i⟩ := ⟨rfl,rfl⟩

abbrev Input := Nat → Word

def run (g : Diagram) (x : Input) (t : Nat) : Option Word :=
  match g.nodes with
  | [.input a, .split n bp, .join, .output b] =>
    if g.wires = [(a,1,"c_to_ri",1), ("ri_to_c",1,b,1),
       ("c_to_ri",1,"ri_to_c",1), ("c_to_ri",2,"ri_to_c",2)] then
      let z := splitWord n bp (x t)
      some (joinWord n z.1.payload z.2.payload)
    else none
  | [.input a, .split n bp, .realDelay r, .imagDelay i, .join, .output b] =>
    if g.wires = [(a,1,"c_to_ri",1), ("ri_to_c",1,b,1),
       ("c_to_ri",1,"delay1",1), ("delay1",1,"ri_to_c",1),
       ("c_to_ri",2,"delay2",1), ("delay2",1,"ri_to_c",2)] then do
      let re ← evaluate r (fun s => (splitWord n bp (x s)).1.payload)
      let im ← evaluate i (fun s => (splitWord n bp (x s)).2.payload)
      some (joinWord n (re t) (im t))
    else none
  | _ => none

theorem independent_paths (p : Config) (hd : p.depth ≠ 0) (io : Ports) (r i : Core)
    (x : Input) (t : Nat) :
    run (drawing p io r i) x t =
      (do
        let re ← evaluate r (fun s => (x s).payload / 2^((x s).bits-p.bits) % 2^p.bits)
        let im ← evaluate i (fun s => (x s).payload % 2^p.bits)
        some ⟨p.bits+p.bits,re t * 2^p.bits + im t⟩) := by
  rw [positive_graph p io r i hd]
  simp [run, splitWord, joinWord]

theorem disconnected (g : Diagram) (x : Input) (t : Nat) :
    run { g with wires := [] } x t = none ∧ run { g with nodes := [] } x t = none := by
  refine ⟨?_, rfl⟩
  unfold run
  split <;> simp

theorem cycle (p : Config) (hp : Legal p) (io : Ports) (dr di : Bool) (x : Input) (t : Nat) :
    run (drawing p io (core p dr) (core p di)) x t =
      some ⟨p.bits+p.bits, if t < p.depth then 0 else
        (x (t-p.depth)).payload / 2^((x (t-p.depth)).bits-p.bits) % 2^p.bits * 2^p.bits +
        (x (t-p.depth)).payload % 2^p.bits⟩ := by
  by_cases hz : p.depth = 0
  · rw [bypass_graph _ _ _ _ hz]
    simp [run, joinWord, splitWord, hz]
  · rw [positive_graph _ _ _ _ hz]
    simp only [run, ↓reduceIte, core_delay p hp hz]
    by_cases hs : t < p.depth <;> simp [hs, joinWord, splitWord]

end Casper.Fixed.DelayComplex
