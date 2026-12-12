import Solver

/-! Native validation and benchmarking. This driver is outside the proof boundary. -/
open CutUpdate

namespace Experiment

variable {n : Nat}

structure Job (n : Nat) where
  name : String
  s : Fin n
  t : Fin n
  edges : Edges (Fin n)
  queries : Edges (Fin n)

def pairs (n : Nat) : Edges (Fin n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ i < j).map fun j ↦ (i,j)

def mask (side : Side (Fin n)) : Nat :=
  (List.finRange n).foldl (fun w i ↦ if side i then w + (1 <<< i.val) else w) 0

def compareOne (j : Job n) (small : Bool) : IO Unit := do
  let vs := List.finRange n
  let E := j.edges
  let s := j.s
  let t := j.t
  let f := freshFlow E s t
  let w := propose f s t
  unless fastAccept E s t w do
    throw (IO.userError s!"{j.name}: failed profile certificate")
  let a := build E s t
  let lo := mask a.view.lo
  let hi := mask a.view.hi
  if small then
    let opt := exhaustive vs E s t
    unless opt.value == a.value && mask opt.lo == lo && mask opt.hi == hi do
      throw (IO.userError s!"{j.name}: exhaustive profile disagreement")
    for v in vs do
      unless safeQuery E a.view v v == a.value do throw (IO.userError "loop changed value")
    for (x,y) in E do
      unless safeQuery E a.view x y == a.value && safeQuery E a.view y x == a.value do
        throw (IO.userError "existing edge changed value")
  let mut answers := #[]
  for (x,y) in j.queries do
    let newE := (x,y) :: E
    let cold := freshFlow newE s t
    let warm := extendFlow f s t x y
    unless fastValueOK newE s t (proposeValue n cold) &&
        fastValueOK newE s t (proposeValue n warm) do
      throw (IO.userError s!"{j.name}: value certificate failure for {x.val}, {y.val}")
    let v := a.ask x y
    unless v == cold.value && v == warm.value && v == safeQuery E a.view y x do
      throw (IO.userError s!"{j.name}: updated values disagree")
    if small then
      unless v == (exhaustive vs newE s t).value && v == fromScratch newE s t &&
          v == fromFlow f E s t x y do
        throw (IO.userError s!"{j.name}: reference disagreement")
    answers := answers.push (toString v)
  IO.println s!"{j.name} {a.value} {lo} {hi} {String.intercalate " " answers.toList}"

def allGraphs (n : Nat) : IO Unit := do
  let es := (pairs n).zipIdx
  for m in [:(1 <<< es.length)] do
    let E := es.filterMap fun (e,i) ↦ if m.testBit i then some e else none
    let Q := es.filterMap fun (e,i) ↦ if m.testBit i then none else some e
    for ((s,t),j) in es do
      compareOne ⟨s!"{n}.{m}.{j}",s,t,E,Q⟩ true

def num (s : String) : IO Nat := do
  let some a := s.toNat? | throw (IO.userError "expected a natural number")
  return a

def vertex (n : Nat) (s : String) : IO (Fin n) := do
  let k ← num s
  if h : k < n then return ⟨k,h⟩
  throw (IO.userError "vertex out of range")

def readPairs (n : Nat) : List String → IO (Edges (Fin n))
  | [] => pure []
  | a :: b :: more => do
    let u ← vertex n a
    let v ← vertex n b
    unless u < v do throw (IO.userError "expected increasing edge endpoints")
    return (u,v) :: (← readPairs n more)
  | _ => throw (IO.userError "odd number of edge endpoints")

def readJob (n : Nat) (name a b m : String) (payload : List String) : IO (Job n) := do
  let s ← vertex n a
  let t ← vertex n b
  if s == t then throw (IO.userError "terminals must be distinct")
  let k ← num m
  let data ← readPairs n payload
  if k > data.length then throw (IO.userError "not enough edges")
  let mut used := Array.replicate (n*n) false
  for (u,v) in data do
    let j := n*u.val+v.val
    if used.getD j true then throw (IO.userError "duplicate edge or non-fresh query")
    used := used.setIfInBounds j true
  return ⟨name,s,t,data.take k,data.drop k⟩

inductive Method where
  | raw
  | reused
  | cold
  | warm
  | profile
  | lookup
  deriving BEq

def parseMethod : String → IO Method
  | "raw" => pure .raw
  | "reused" => pure .reused
  | "cold" => pure .cold
  | "warm" => pure .warm
  | "profile" => pure .profile
  | "lookup" => pure .lookup
  | _ => throw (IO.userError "unknown method")

def digest (Q : Edges (Fin n)) (answer : Fin n → Fin n → Nat) : UInt64 :=
  Q.foldl (fun z e ↦ z * 16777619 + (answer e.1 e.2).toUInt64 + 1) 2166136261

/-- Each call starts over with the same base graph. Neither flow nor profile changes across
queries in the batch. The indexed workload is supplied at runtime to avoid loop hoisting. -/
@[noinline] def oneBatch (method : Method) (jobs : Array (Job n)) (fallback : Job n)
    (i : Nat) (a : Index n) : UInt64 :=
  let j := jobs.getD (i % jobs.size) fallback
  let E := j.edges
  let s := j.s
  let t := j.t
  match method with
  | .raw => digest j.queries fun u v ↦ (freshFlow ((u,v)::E) s t).value
  | .reused =>
    let f := freshFlow E s t
    digest j.queries fun u v ↦ (extendFlow f s t u v).value
  | .cold => digest j.queries fun u v ↦ fromScratch ((u,v)::E) s t
  | .warm =>
    let f := freshFlow E s t
    digest j.queries fun u v ↦ fromFlow f E s t u v
  | .profile =>
    let profile := build E s t
    digest j.queries profile.ask
  | .lookup => digest j.queries a.ask

@[noinline] def timed (j : Job n) (mode : String) (reps : Nat) : IO Unit := do
  if reps == 0 || j.queries.isEmpty then throw (IO.userError "empty batch")
  let method ← parseMethod mode
  let vs := #[j,j]
  let a := if method == .lookup then build j.edges j.s j.t else
    (⟨0, Vector.replicate n false, Vector.replicate n false⟩ : Index n)
  let mut z : UInt64 := 0
  let start ← IO.monoNanosNow
  for i in [:reps] do
    z := z + oneBatch method vs j i a
  let stop ← IO.monoNanosNow
  IO.println s!"{j.name} {mode} {reps} {stop-start} {z}"

def process (mode : String) (parts : List String) : IO Unit := do
  match parts with
  | name :: order :: a :: b :: m :: more =>
    let n ← num order
    if n > 1024 then throw (IO.userError "driver limit is 1024 vertices")
    let job ← readJob n name a b m more
    if mode == "verify" then compareOne job false
    else if mode == "small" then
      if n > 12 then throw (IO.userError "small mode is limited to 12 vertices")
      compareOne job true
    else
      let method :: reps :: [] := mode.splitOn ":" | throw (IO.userError "method:reps")
      timed job method (← num reps)
  | _ => throw (IO.userError "expected: name n s t m then original edges then queries")

def runLines (timing : Bool) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parts := line.trimAscii.toString.splitOn " "
    if timing then
      let mode :: rest := parts | throw (IO.userError "expected mode")
      process mode rest
    else
      process "verify" parts

end Experiment

def main (args : List String) : IO Unit := do
  match args with
  | ["--all", m] =>
    let maxN ← Experiment.num m
    unless 2 ≤ maxN && maxN ≤ 6 do throw (IO.userError "choose a bound in 2..6")
    for n in [2:maxN+1] do Experiment.allGraphs n
  | ["--verify"] => Experiment.runLines false
  | ["--time"] => Experiment.runLines true
  | "--case" :: rest => Experiment.process "small" rest
  | _ => throw (IO.userError "use --all n, --verify, --time, or --case name n s t m ...")
