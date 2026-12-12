import Hierarchy

/-! Emit the actual Lean examples used in the theorem for independent checks. -/
open CutUpdate CutUpdate.Hu

private def send {V : Type} [DecidableEq V] (C : Data V) (vs : List V) (val : V → ℕ) :
    IO Unit := do
  let D := C.D
  IO.println s!"case {D.k} {vs.length} {val D.s} {val D.t} {val C.x} {val C.y}"
  for (a,b) in C.E do IO.println s!"G {val a} {val b}"
  for (a,b) in C.F do IO.println s!"H {val a} {val b}"
  for v in vs do
    if v ≠ D.s then
      let mask := vs.foldl (fun (m : ℕ) w ↦ if D.branch v w then m + (1 <<< val w) else m) 0
      IO.println s!"T {val v} {val (D.parent v)} {D.w v} {mask}"

def main : IO Unit := do
  send two (List.finRange 6) Fin.val
  send three (List.finRange 6) Fin.val
  for n in [:9] do
    let vs : List (Fin 7 ⊕ Fin n) :=
      (List.finRange 7).map Sum.inl ++ (List.finRange n).map Sum.inr
    send (four.grow n) vs (Sum.elim Fin.val (fun i ↦ i.val + 7))
