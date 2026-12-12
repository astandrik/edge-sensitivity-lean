import EdgeCore

/-! A small certificate interface. The search code is not trusted by the proof. -/
namespace CutUpdate

inductive Mark where
  | idle
  | forward
  | backward
  deriving DecidableEq, Repr

/-- A unit flow, two candidate extreme minimum cuts, and ranked residual parents. -/
structure Witness (V : Type) where
  profile : Profile V
  mark : V × V → Mark
  parent : V → V
  rank : V → Nat

variable {V : Type} [DecidableEq V]

def unitAt (v x : V) : Int := if v = x then 1 else 0

def contribution (v : V) (e : V × V) (m : Mark) : Int :=
  match m with
  | .idle => 0
  | .forward => unitAt v e.1 - unitAt v e.2
  | .backward => unitAt v e.2 - unitAt v e.1

def balance (E : Edges V) (f : V × V → Mark) (v : V) : Int :=
  (E.map fun e ↦ contribution v e (f e)).sum

def checkBalance (vs : List V) (E : Edges V) (s t : V) (w : Witness V) : Bool :=
  vs.all fun v ↦ decide (balance E w.mark v =
    (if v = s then (w.profile.value : Int) else 0) -
    (if v = t then (w.profile.value : Int) else 0))

/-- A marked edge can be traversed backwards to cancel one unit of flow. -/
def residual (e : V × V) (m : Mark) (a b : V) : Bool :=
  decide ((e.1 = a ∧ e.2 = b ∧ m ≠ .forward) ∨ (e.2 = a ∧ e.1 = b ∧ m ≠ .backward))

def checkTree (vs : List V) (E : Edges V) (w : Witness V)
    (root : V) (X : Side V) (rev : Bool) : Bool :=
  vs.all fun v ↦
    if X v = true ∧ v ≠ root then
      X (w.parent v) && decide (w.rank (w.parent v) < w.rank v) &&
        E.any fun e ↦
          if rev then residual e (w.mark e) v (w.parent v)
          else residual e (w.mark e) (w.parent v) v
    else true

def checkEnds (E : Edges V) (s t : V) (a : Profile V) : Bool :=
  decide (a.lo s = true ∧ a.lo t = false ∧ a.hi s = true ∧ a.hi t = false ∧
          cost E a.lo = a.value ∧ cost E a.hi = a.value)

/-- Accept only if both cuts, all divergences and both residual forests check out. -/
def accept (vs : List V) (E : Edges V) (s t : V) (w : Witness V) : Bool :=
  checkEnds E s t w.profile &&
  checkBalance vs E s t w &&
  checkTree vs E w s w.profile.lo false &&
  checkTree vs E w t (fun v ↦ !w.profile.hi v) true

/-- Total interface even if the caller supplies an invalid certificate. -/
def prepare (vs : List V) (E : Edges V) (s t : V) (w : Witness V) : Profile V :=
  if accept vs E s t w then w.profile else exhaustive vs E s t

/-- A cheaper checker for recomputing just the value: one cut and a unit flow. -/
def acceptValue (vs : List V) (E : Edges V) (s t : V) (w : Witness V) : Bool :=
  decide (w.profile.lo s = true ∧ w.profile.lo t = false ∧
          cost E w.profile.lo = w.profile.value) && checkBalance vs E s t w

def checkedValue (vs : List V) (E : Edges V) (s t : V) (w : Witness V) : Nat :=
  if acceptValue vs E s t w then w.profile.value else (exhaustive vs E s t).value

/-- For an unrestricted request, loops and already-present edges leave the answer unchanged. -/
def safeQuery (E : Edges V) (a : Profile V) (x y : V) : Nat :=
  if x = y then a.value
  else if E.any (fun e ↦ decide ((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))) then
    a.value
  else query a x y

end CutUpdate
