import Std

namespace Casper.Fixed.Pipeline

/-- A class tag distinguishes e.g. int8 from uint8 even for equal values.
    Floating values are already represented, before conversion to double. -/
inductive Storage where
  | integer (name : String)
  | single | double
  deriving DecidableEq

inductive Value where
  | number (kind : Storage) (z : Int)
  | logical (v : Bool)
  | fractional | complex | nonfinite | nonscalar | nonnumeric
  deriving DecidableEq

abbrev Args := List (String × Value)

def defaults : Args := [("block_version", .number .double 2)]

/-- get_var on name/value pairs, including the recursive defaults lookup.
    Absence in both lists produces NaN. -/
def getVar (name : String) (args : Args) : Value :=
  match args.lookup name with
  | some v => v
  | none => (defaults.lookup name).getD .nonfinite

def callback (v : Value) : Args := [("latency",v)]

theorem fallback_values :
    defaults = [("block_version",.number .double 2)] ∧
    getVar "block_version" [] = .number .double 2 ∧
    getVar "latency" [] = .nonfinite ∧
    getVar "latency" [("csp_latency",.number .double 3)] = .nonfinite := by decide

theorem first_name (key : String) (v : Value) (tail : Args) :
    getVar key ((key,v)::tail) = v := by simp [getVar]

theorem skip_other (key other : String) (v : Value) (tail : Args) (h : key ≠ other) :
    getVar key ((other,v)::tail) = getVar key tail := by simp [getVar, List.lookup, beq_eq_false_iff_ne.mpr h]

theorem callback_order (v : Value) :
    callback v = [("latency",v)] ∧ getVar "latency" (callback v) = v := ⟨rfl,rfl⟩

/-- Natural value of integer-to-binary64 rounding, nearest with ties to even.
    The unbounded graph model uses this precision rule without exponent overflow. -/
def toDouble (n : Nat) : Nat :=
  if n ≤ 2^53 then n else
    let unit := 2^(n.log2-52)
    let q := n / unit
    let r := n % unit
    if 2*r < unit ∨ (2*r = unit ∧ q%2 = 0) then q*unit else (q+1)*unit

def latency (k : Storage) (n : Nat) : Nat :=
  match k with
  | .integer _ => toDouble n
  | .single | .double => n

def resolve : Value → Option Nat
  | .number k (.ofNat n) => some (latency k n)
  | .logical b => some (if b then 1 else 0)
  | _ => none

theorem config_coverage (v : Value) (n : Nat) :
    resolve v = some n ↔
      (∃ k m, v = .number k (.ofNat m) ∧ n = latency k m) ∨
      (v = .logical false ∧ n = 0) ∨ (v = .logical true ∧ n = 1) := by
  cases v with
  | number k z => cases z <;> simp [resolve,eq_comm, and_assoc, Int.ofNat_inj]
  | logical b => cases b <;> simp [resolve,eq_comm]
  | _ => simp [resolve]

theorem integer_rounding (s : String) (n : Nat) :
    resolve (.number (.integer s) (.ofNat n)) =
      some (if n ≤ 9007199254740992 then n else
        let u := 2^(n.log2-52)
        let a := n / u
        if u < 2*(n%u) ∨ (u = 2*(n%u) ∧ a%2 = 1) then (a+1)*u else a*u) := by
  unfold resolve latency toDouble
  simp only [show (2:Nat)^53 = 9007199254740992 by decide]
  split
  · rfl
  · split <;> split <;> first | rfl | exfalso; omega

theorem scalar_exact (k : Storage) (n : Nat) (h : n ≤ 2^53) :
    resolve (.number k (.ofNat n)) = some n := by
  cases k <;> simp [resolve,latency,toDouble,h]

theorem floating_exact (n : Nat) :
    resolve (.number .single (.ofNat n)) = some n ∧
    resolve (.number .double (.ofNat n)) = some n := ⟨rfl,rfl⟩

theorem logical_exact :
    resolve (.logical false) = some 0 ∧ resolve (.logical true) = some 1 := ⟨rfl,rfl⟩

theorem invalid_values (k : Storage) (n : Nat) :
    resolve (.number k (.negSucc n)) = none ∧ resolve .fractional = none ∧
    resolve .complex = none ∧ resolve .nonfinite = none ∧ resolve .nonscalar = none ∧
    resolve .nonnumeric = none := by simp [resolve]

/-- isequal on the admitted scalar domain, prior to double conversion. -/
def amount : Value → Option Int
  | .number _ z => some z
  | .logical b => some (if b then 1 else 0)
  | _ => none

theorem amount_exact (k : Storage) (z : Int) :
    amount (.number k z) = some z ∧ amount (.logical false) = some 0 ∧
    amount (.logical true) = some 1 ∧ amount .fractional = none ∧
    amount .complex = none ∧ amount .nonfinite = none ∧ amount .nonscalar = none ∧
    amount .nonnumeric = none := by simp [amount]

end Casper.Fixed.Pipeline
