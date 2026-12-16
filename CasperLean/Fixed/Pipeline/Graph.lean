import Std

namespace Casper.Fixed.Pipeline

/-- Register i denotes the child named Register followed by decimal i. -/
inductive Id where
  | d | q | reg (i : Nat)
  deriving DecidableEq

structure Node where
  id : Id
  source : String
  position : List Nat
  settings : List (String × String)
  deriving DecidableEq

structure Wire where
  src : Id
  outPort : Nat
  dst : Id
  inPort : Nat
  deriving DecidableEq

structure Graph where
  nodes : List Node
  wires : List Wire

def child (i : Nat) : Node :=
  ⟨.reg i, "xbsIndex_r4/Register", [100*i+115,27,100*i+175,83], [("en","off")]⟩

def connect (a b : Id) : Wire := ⟨a,1,b,1⟩

/-- Ordered requests after clearing lines, with the two boundary wires added last. -/
def generate (n : Nat) : Graph :=
  let d : Node := ⟨.d,"built-in/inport",[15,48,45,62],[("Port","1")]⟩
  let q : Node := ⟨.q,"built-in/outport",[n*100+115,48,n*100+145,62],[("Port","1")]⟩
  let body := (List.range (n-1)).map fun i => connect (.reg i) (.reg (i+1))
  ⟨d :: q :: (List.range n).map child,
    if n = 0 then [connect .d .q]
    else body ++ [connect .d (.reg 0), connect (.reg (n-1)) .q]⟩

theorem bypass_graph : generate 0 =
    ⟨[⟨.d,"built-in/inport",[15,48,45,62],[("Port","1")]⟩,
      ⟨.q,"built-in/outport",[115,48,145,62],[("Port","1")]⟩], [⟨.d,1,.q,1⟩]⟩ := rfl

theorem chain_graph (k : Nat) : generate (k+1) =
    ⟨⟨.d,"built-in/inport",[15,48,45,62],[("Port","1")]⟩ ::
     ⟨.q,"built-in/outport",[100*k+215,48,100*k+245,62],[("Port","1")]⟩ ::
     (List.range (k+1)).map (fun i =>
       ⟨.reg i,"xbsIndex_r4/Register",[100*i+115,27,100*i+175,83],[("en","off")]⟩),
     (List.range k).map (fun i => ⟨.reg i,1,.reg (i+1),1⟩) ++
       [⟨.d,1,.reg 0,1⟩, ⟨.reg k,1,.q,1⟩]⟩ := by
  simp [generate, Nat.add_mul, Nat.mul_comm, Nat.add_assoc, child, connect]

theorem dimensions (n : Nat) :
    (generate n).nodes.length = n+2 ∧ (generate n).wires.length = n+1 := by
  cases n <;> simp [generate]

/-- A missing driver, wrong pin, or missing endpoint yields no sample. -/
def route (g : Graph) (dst : Id) : Option Id := do
  let w ← g.wires.find? (fun e => decide (e.dst = dst ∧ e.inPort = 1))
  if w.outPort = 1 ∧ w.src ∈ g.nodes.map Node.id ∧ dst ∈ g.nodes.map Node.id
    then some w.src else none

private theorem search (l : List Wire) (a b : Id)
    (mem : ⟨a,1,b,1⟩ ∈ l)
    (unique : ∀ e ∈ l, e.dst = b → e = ⟨a,1,b,1⟩) :
    l.find? (fun e => decide (e.dst = b ∧ e.inPort = 1)) = some ⟨a,1,b,1⟩ := by
  induction l with
  | nil => contradiction
  | cons w ws ih =>
    by_cases h : w.dst = b
    · rw [unique w (by simp) h]
      simp
    · simp only [List.find?_cons, h, false_and, decide_false]
      apply ih
      · rcases List.mem_cons.mp mem with e|e
        · exact False.elim (h (by rw [← e]))
        · exact e
      · exact fun e he => unique e (by simp [he])

private theorem routed (k : Nat) (a b : Id)
    (mem : ⟨a,1,b,1⟩ ∈ (generate (k+1)).wires)
    (src : a ∈ (generate (k+1)).nodes.map Node.id)
    (dst : b ∈ (generate (k+1)).nodes.map Node.id) :
    route (generate (k+1)) b = some a := by
  have unique : ∀ e ∈ (generate (k+1)).wires, e.dst = b → e = ⟨a,1,b,1⟩ := by
    simp only [chain_graph, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false, Wire.mk.injEq] at mem ⊢
    rintro e (⟨i,_,rfl⟩ | rfl | rfl) h <;>
      rcases mem with ⟨j,_,h⟩ | h | h <;> simp_all <;> grind
  unfold route
  rw [search _ _ _ mem unique]
  exact ite_eq_left ⟨rfl,src,dst⟩

theorem first_driver (k : Nat) : route (generate (k+1)) (.reg 0) = some .d := by
  apply routed <;> simp [generate, child, connect, Function.comp_def]

theorem internal_driver (k i : Nat) (hi : i < k) :
    route (generate (k+1)) (.reg (i+1)) = some (.reg i) := by
  apply routed <;> simp [generate, child, connect, Function.comp_def] <;> omega

theorem last_driver (k : Nat) : route (generate (k+1)) .q = some (.reg k) := by
  apply routed <;> simp [generate, child, connect, Function.comp_def]

end Casper.Fixed.Pipeline
