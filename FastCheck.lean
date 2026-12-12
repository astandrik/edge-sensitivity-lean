import Check

/-!
Native array-based refinements. Each balance/parent pass visits each input edge
once and then scans the vertices. FastProof.lean proves equality for all witnesses.
-/
namespace CutUpdate

variable {n : Nat}

def bump (b : Vector Int n) (v : Fin n) (delta : Int) : Vector Int n :=
  b.set v.val (b[v.val] + delta)

def balanceStep (f : Fin n × Fin n → Mark) (b : Vector Int n) (e : Fin n × Fin n) :
    Vector Int n :=
  match f e with
  | .idle => b
  | .forward => bump (bump b e.1 1) e.2 (-1)
  | .backward => bump (bump b e.2 1) e.1 (-1)

def fastBalance (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) : Bool :=
  let b := E.foldl (balanceStep w.mark) (Vector.replicate n 0)
  (List.finRange n).all fun v ↦ decide (b[v.val] =
    (if v = s then (w.profile.value : Int) else 0) -
    (if v = t then (w.profile.value : Int) else 0))

def hop (w : Witness (Fin n)) (rev : Bool) (v : Fin n) (e : Fin n × Fin n) : Bool :=
  if rev then residual e (w.mark e) v (w.parent v)
  else residual e (w.mark e) (w.parent v) v

def flag (b : Vector Bool n) (v : Fin n) (hit : Bool) : Vector Bool n :=
  if hit then b.set v.val true else b

def linkStep (w : Witness (Fin n)) (rev : Bool) (b : Vector Bool n) (e : Fin n × Fin n) :
    Vector Bool n :=
  let a := flag b e.1 (hop w rev e.1 e)
  flag a e.2 (hop w rev e.2 e)

def fastTree (E : Edges (Fin n)) (w : Witness (Fin n))
    (root : Fin n) (X : Side (Fin n)) (rev : Bool) : Bool :=
  let found := E.foldl (linkStep w rev) (Vector.replicate n false)
  (List.finRange n).all fun v ↦
    if X v = true ∧ v ≠ root then
      X (w.parent v) && decide (w.rank (w.parent v) < w.rank v) && found[v.val]
    else true

def fastAccept (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) : Bool :=
  checkEnds E s t w.profile &&
  fastBalance E s t w &&
  fastTree E w s w.profile.lo false &&
  fastTree E w t (fun v ↦ !w.profile.hi v) true

def fastValueOK (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) : Bool :=
  decide (w.profile.lo s = true ∧ w.profile.lo t = false ∧
          cost E w.profile.lo = w.profile.value) && fastBalance E s t w

def fastValue (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) : Nat :=
  if fastValueOK E s t w then w.profile.value
  else (exhaustive (List.finRange n) E s t).value

/-- Two arrays and one natural, independent of any flow or graph reference. -/
structure Index (n : Nat) where
  value : Nat
  lower : Vector Bool n
  upper : Vector Bool n

@[noinline] def pack (a : Profile (Fin n)) : Index n :=
  ⟨a.value, Vector.ofFn a.lo, Vector.ofFn a.hi⟩

def Index.view (a : Index n) : Profile (Fin n) :=
  ⟨a.value, fun v ↦ a.lower[v.val], fun v ↦ a.upper[v.val]⟩

def Index.ask (a : Index n) (x y : Fin n) : Nat :=
  let hit := (a.lower[x.val] && !a.upper[y.val]) || (a.lower[y.val] && !a.upper[x.val])
  a.value + hit.toNat

def checkedIndex (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) : Index n :=
  pack (if fastAccept E s t w then w.profile else exhaustive (List.finRange n) E s t)

end CutUpdate
