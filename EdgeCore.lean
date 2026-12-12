import Std

/-! Executable operations shared by the Lean proofs and the native test driver. -/

namespace CutUpdate

abbrev Edges (V : Type) := List (V × V)
abbrev Side (V : Type) := V → Bool

variable {V : Type}

def crosses (S : Side V) (e : V × V) : Bool := S e.1 != S e.2

def cost (E : Edges V) (S : Side V) : Nat := E.countP (crosses S)

structure Profile (V : Type) where
  value : Nat
  lo : Side V
  hi : Side V

/-- Each query is independent. The edge must be absent in the original simple graph. -/
def improves (a : Profile V) (x y : V) : Bool :=
  (a.lo x && !a.hi y) || (a.lo y && !a.hi x)

def query (a : Profile V) (x y : V) : Nat :=
  a.value + (improves a x y).toNat

/-- Combine two optimizers, retaining the extreme source sides on ties. -/
def combine (a b : Profile V) : Profile V :=
  if a.value < b.value then a
  else if b.value < a.value then b
  else ⟨a.value, fun v ↦ a.lo v && b.lo v, fun v ↦ a.hi v || b.hi v⟩

variable [DecidableEq V]

def put (A : Side V) (x : V) : Side V := fun v ↦ decide (v = x) || A v

/-- Exhaustive fallback. Each free vertex is assigned to either side. -/
def sweep (E : Edges V) : List V → Side V → Profile V
  | [], A => ⟨cost E A, A, A⟩
  | v :: vs, A => combine (sweep E vs A) (sweep E vs (put A v))

def exhaustive (vs : List V) (E : Edges V) (s t : V) : Profile V :=
  sweep E (vs.filter fun v ↦ decide (v ≠ s ∧ v ≠ t)) (fun v ↦ decide (v = s))

end CutUpdate
