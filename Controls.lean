import Sensitivity
import EdgeLimit

/-! Small kernel controls for false generalizations and malformed certificates. -/

namespace CutUpdate.Controls

open SimpleGraph

abbrev Node := Fin 4

def path : Edges Node := [(0,1), (1,2), (2,3)]

def naive (G : SimpleGraph Node) (s t x y : Node) : Prop :=
  endpointRule G 2 s t x y

private theorem path_unique : Unique path := by
  simp [Unique, path, und]

private theorem path_test {s t : Node} (hst : s ≠ t) :
    (graph path).IsEdgeReachable 2 s t ↔
      2 ≤ (exhaustive (List.finRange 4) path s t).value :=
  (exhaustive_spec List.mem_finRange _ hst).value_iff path_unique 2

/-- Adding the closing edge protects the two internal vertices of a path. -/
theorem false_negative :
    ¬ naive (graph path) 1 2 0 3 ∧
      (graph path ⊔ edge 0 3).IsEdgeReachable 2 1 2 := by
  constructor
  · have h12 : ¬(graph path).IsEdgeReachable 2 1 2 := by
      rw [path_test (by decide)]; decide +kernel
    have h10 : ¬(graph path).IsEdgeReachable 2 1 0 := by
      rw [path_test (by decide)]; decide +kernel
    have h13 : ¬(graph path).IsEdgeReachable 2 1 3 := by
      rw [path_test (by decide)]; decide +kernel
    simp [naive, endpointRule, h12, h10, h13]
  · have hf : ¬(graph path).Adj 0 3 := by simp [graph_adj, path, und]
    rw [(exhaustive_spec List.mem_finRange path (by decide : (1 : Node) ≠ 2)).query_iff
      path_unique (by decide : (0 : Node) ≠ 3) hf 2]
    decide +kernel

/-- A new edge alone cannot provide resilience against its own deletion. -/
theorem false_positive :
    naive (graph ([] : Edges Node)) 0 1 0 1 ∧
      ¬(graph ([] : Edges Node) ⊔ edge 0 1).IsEdgeReachable 2 0 1 := by
  constructor
  · exact Or.inr (Or.inl ⟨.rfl, .rfl⟩)
  · have hf : ¬(graph ([] : Edges Node)).Adj 0 1 := by simp [graph_adj]
    rw [(exhaustive_spec List.mem_finRange ([] : Edges Node)
      (by decide : (0 : Node) ≠ 1)).query_iff (by simp [Unique]) (by decide) hf 2]
    decide +kernel

/-- A valid unit flow sends one unit from vertex 0 to vertex 3 along the path. -/
def good : Witness Node :=
  ⟨⟨1, fun v ↦ v == 0, fun v ↦ v != 3⟩, fun _ ↦ .forward, id, fun _ ↦ 0⟩

/-- Reusing the middle minimum cut in both slots gives the correct old value only. -/
def middle : Witness Node :=
  let X : Side Node := fun v ↦ v.val < 2
  { good with profile := ⟨1, X, X⟩ }

example : fastAccept path 0 3 good = true := by decide +kernel
example : fastValueOK path 0 3 middle = true := by decide +kernel
example : checkEnds path 0 3 middle.profile = true := by decide +kernel
example : fastAccept path 0 3 middle = false := by decide +kernel
example : (pack middle.profile).ask 0 2 = 2 := by decide +kernel
example : (checkedIndex path 0 3 middle).ask 0 2 = 1 := by decide +kernel
example : (checkedIndex path 0 3 good).ask 0 3 = 2 := by decide +kernel
example : fastAccept path 0 3 {good with mark := fun _ ↦ .idle} = false := by decide +kernel
example : safeQuery path (checkedIndex path 0 3 good).view 1 0 = 1 := by decide +kernel
example : safeQuery path (checkedIndex path 0 3 good).view 3 3 = 1 := by decide +kernel

/-- With the two inner terminals the unique minimum cut needs both parent directions. -/
def internal : Witness Node :=
  let X : Side Node := fun v ↦ v.val < 2
  ⟨⟨1, X, X⟩, fun e ↦ if e.1 = 1 then .forward else .idle,
    fun v ↦ if v.val < 2 then 1 else 2, fun v ↦ if v = 1 ∨ v = 2 then 0 else 1⟩

example : fastAccept path 1 2 internal = true := by decide +kernel
example : fastAccept path 1 2 {internal with rank := fun _ ↦ 0} = false := by decide +kernel
example : fastAccept path 1 2 {internal with parent := id} = false := by decide +kernel
example : (checkedIndex path 1 2 internal).ask 0 3 = 2 := by decide +kernel

/-- An isolated undirected edge lets two counterfeit parents point to each other.
Each asserted parent arc is residual. Strictly descending ranks rule out the cycle. -/
def isolatedEdge : Edges (Fin 4) := [(0,1),(2,3)]

def cycleParents : Witness (Fin 4) :=
  let X : Side (Fin 4) := fun v ↦ v != 1
  ⟨⟨1, X, X⟩, fun e ↦ if e.1 = 0 then .forward else .idle,
    fun v ↦ if v = 2 then 3 else 2, fun _ ↦ 0⟩

example : fastValueOK isolatedEdge 0 1 cycleParents = true := by decide +kernel
example : checkEnds isolatedEdge 0 1 cycleParents.profile = true := by decide +kernel
example : hop cycleParents false 2 (2,3) = true := by decide +kernel
example : hop cycleParents false 3 (2,3) = true := by decide +kernel
example : fastAccept isolatedEdge 0 1 cycleParents = false := by decide +kernel
example : (pack cycleParents.profile).ask 2 1 = 2 := by decide +kernel
example : (checkedIndex isolatedEdge 0 1 cycleParents).ask 2 1 = 1 := by decide +kernel

end CutUpdate.Controls
