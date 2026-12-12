import FastCheck

/-!
A native search procedure for unit-capacity undirected graphs on Fin n.
Each undirected edge starts with residual capacity 1 in each direction.
The checker treats every result of the search as untrusted.
-/

namespace CutUpdate

variable {n : Nat}

structure Network where
  adj : Array (List Nat)
  cap : Array Nat

def Network.add (g : Network) (n i j : Nat) : Network :=
  let adj := (g.adj.modify i (j :: ·)).modify j (i :: ·)
  let cap := (g.cap.setIfInBounds (n*i+j) 1).setIfInBounds (n*j+i) 1
  ⟨adj, cap⟩

def network (E : Edges (Fin n)) : Network :=
  let init : Network := ⟨Array.replicate n [], Array.replicate (n*n) 0⟩
  E.foldl (fun g e ↦ g.add n e.1.val e.2.val) init

structure Search where
  seen : Array Bool
  parent : Array Nat
  dist : Array Nat

/-- A stop value of n requests a complete search. -/
def explore (n : Nat) (g : Network) (root stop : Nat) (rev : Bool) : Search := Id.run do
  let mut seen := (Array.replicate n false).setIfInBounds root true
  let mut parent := Array.replicate n root
  let mut dist := Array.replicate n 0
  let mut queue := #[root]
  for i in [:n] do
    if i ≥ queue.size || seen.getD stop false then break
    let u := queue.getD i root
    for v in g.adj.getD u [] do
      if seen.getD v false then continue
      let k := if rev then n*v+u else n*u+v
      if g.cap.getD k 0 == 0 then continue
      seen := seen.setIfInBounds v true
      parent := parent.setIfInBounds v u
      dist := dist.setIfInBounds v (dist.getD u 0 + 1)
      queue := queue.push v
  return ⟨seen, parent, dist⟩

def augment (n s t : Nat) (cap : Array Nat) (parent : Array Nat) : Array Nat := Id.run do
  let mut v := t
  let mut residual := cap
  for _ in [:n] do
    if v == s then break
    let u := parent.getD v s
    residual := residual.modify (n*u+v) (· - 1)
    residual := residual.modify (n*v+u) (· + 1)
    v := u
  return residual

structure FlowState where
  net : Network
  value : Nat
  src : Search

/-- Breadth-first augmentations. A simple graph needs at most n-1 unit augmentations. -/
def route (s t : Fin n) (initial : Network) (start : Nat) : FlowState := Id.run do
  let mut g := initial
  let mut k := start
  for _ in [:n] do
    let r := explore n g s.val t.val false
    if !(r.seen.getD t.val false) then return ⟨g, k, r⟩
    g := ⟨g.adj, augment n s.val t.val g.cap r.parent⟩
    k := k + 1
  return ⟨g, k, explore n g s.val n false⟩

def freshFlow (E : Edges (Fin n)) (s t : Fin n) : FlowState :=
  route s t (network E) 0

def extendFlow (state : FlowState) (s t x y : Fin n) : FlowState :=
  route s t (state.net.add n x.val y.val) state.value

def readMark (g : Network) (e : Fin n × Fin n) : Mark :=
  match g.cap.getD (n*e.1.val+e.2.val) 1 with
  | 0 => .forward
  | 2 => .backward
  | _ => .idle

def asFin (fallback : Fin n) (v : Nat) : Fin n := if hv : v < n then ⟨v,hv⟩ else fallback

def propose (state : FlowState) (s t : Fin n) : Witness (Fin n) :=
  let src := state.src
  let dst := explore n state.net t.val n true
  let lo (v : Fin n) := src.seen.getD v.val false
  let hi (v : Fin n) := !(dst.seen.getD v.val false)
  let side (v : Fin n) := if lo v then src else dst
  ⟨⟨state.value, lo, hi⟩, readMark state.net,
   fun v ↦ asFin s ((side v).parent.getD v.val s.val),
   fun v ↦ (side v).dist.getD v.val 0⟩

/-- Value-only recomputation uses no reverse search or ranked-parent check. -/
def proposeValue (n : Nat) (state : FlowState) : Witness (Fin n) :=
  let X (v : Fin n) := state.src.seen.getD v.val false
  ⟨⟨state.value, X, X⟩, readMark state.net, id, fun _ ↦ 0⟩

def build (E : Edges (Fin n)) (s t : Fin n) : Index n :=
  checkedIndex E s t (propose (freshFlow E s t) s t)

def fromScratch (E : Edges (Fin n)) (s t : Fin n) : Nat :=
  fastValue E s t (proposeValue n (freshFlow E s t))

def fromFlow (state : FlowState) (E : Edges (Fin n)) (s t x y : Fin n) : Nat :=
  fastValue ((x,y)::E) s t (proposeValue n (extendFlow state s t x y))

end CutUpdate
