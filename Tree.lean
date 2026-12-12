import Rooted
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Interpretation in mathlib: an actual tree and the actual components
obtained by removing each of its edges, in either orientation. -/
namespace CutUpdate.Hu.Star
open SimpleGraph

variable {V : Type} [DecidableEq V] (D : Star V)

def tree : SimpleGraph V where
  Adj u v := u ≠ v ∧ (D.parent u = v ∨ D.parent v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def component (u v : V) : Set V :=
  {z | (D.tree.deleteEdges {Sym2.mk u v}).Reachable u z}

private theorem step (v : V) : D.tree.Reachable v (D.parent v) := by
  by_cases h : v = D.parent v
  · rw [← h]
  exact (show D.tree.Adj v (D.parent v) from ⟨h,.inl rfl⟩).reachable

private theorem to_root (h : D.Shape) (v : V) : D.tree.Reachable v D.s := by
  have hr := (D.step v).trans (D.step (D.parent v))
  rwa [(D.shape_paths h v).2.1] at hr

private theorem branch_step (h : D.Shape) {z : V} (hz : z ≠ D.s)
    {w : V} (hw : w ≠ z) : D.branch z w = D.branch z (D.parent w) := by
  rw [Bool.eq_iff_iff,(D.shape_paths h w).2.2 z hz,
    (D.shape_paths h (D.parent w)).2.2 z hz,(D.shape_paths h w).2.1]
  simp [hw,hz.symm]

private theorem keeps {z : V} (h : D.Shape) (hz : z ≠ D.s)
    {a b : V} (p : (D.tree.deleteEdges {Sym2.mk z (D.parent z)}).Reachable a b) :
    D.branch z a = D.branch z b := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => rfl
  | @cons u v _ e _ ih =>
    obtain ⟨adj,ne⟩ := deleteEdges_adj.mp e
    rw [Set.mem_singleton_iff,Sym2.eq_iff] at ne
    apply Eq.trans _ ih
    rcases adj.2 with he | he
    · have h₁ : u ≠ z := by grind
      rw [← he]; exact D.branch_step h hz h₁
    · have h₁ : v ≠ z := by grind
      rw [← he]; exact (D.branch_step h hz h₁).symm

private theorem kept_step {z : V} (h : D.Shape) (hz : z ≠ D.s)
    {v : V} (hv : v ≠ z) :
    (D.tree.deleteEdges {Sym2.mk z (D.parent z)}).Reachable v (D.parent v) := by
  by_cases eq : v = D.parent v
  · rw [← eq]
  apply Adj.reachable
  rw [deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
  have no := (D.shape_paths h z).2.1
  exact ⟨⟨eq,.inl rfl⟩,by grind⟩

theorem fundamental (h : D.Shape) {z : V} (hz : z ≠ D.s) :
    D.component z (D.parent z) = asSet (D.branch z) ∧
    D.component (D.parent z) z = (asSet (D.branch z))ᶜ := by
  have inside := (D.shape_paths h z).2.2 z hz
  have nz : D.parent z ≠ z := by have q := (D.shape_paths h z).2.1; grind
  have outside : D.branch z (D.parent z) ≠ true := by
    rw [ne_eq,(D.shape_paths h (D.parent z)).2.2 z hz,(D.shape_paths h z).2.1]
    simp [nz,hz.symm]
  constructor
  · ext v
    constructor
    · intro hv
      exact (D.keeps h hz hv).symm.trans (inside.mpr (.inl rfl))
    · intro hv
      rcases ((D.shape_paths h v).2.2 z hz).mp hv with rfl | eq
      · exact .rfl
      by_cases vv : v = z
      · subst v; exact .rfl
      have reach := (D.kept_step h hz vv).symm
      rwa [eq] at reach
  · ext v
    simp only [component,Set.mem_ofPred_eq,Set.mem_compl_iff,asSet,
      show Sym2.mk (D.parent z) z = Sym2.mk z (D.parent z) from Sym2.eq_swap]
    constructor
    · exact fun reach isin ↦ outside ((D.keeps h hz reach).trans isin)
    · intro notin
      rw [(D.shape_paths h v).2.2 z hz,not_or] at notin
      have r₁ := (D.kept_step h hz notin.1).trans (D.kept_step h hz notin.2)
      have r₂ := D.kept_step h hz nz
      rw [(D.shape_paths h v).2.1] at r₁
      rw [(D.shape_paths h z).2.1] at r₂
      exact r₂.trans r₁.symm

private theorem bridge (h : D.Shape) {z : V} (hz : z ≠ D.s) :
    D.tree.IsBridge (Sym2.mk z (D.parent z)) := by
  rw [isBridge_iff]
  intro p
  have f := (D.shape_paths h z).2.2 z hz
  have eq := D.keeps h hz p
  have hb : D.branch z (D.parent z) = true := eq.symm.trans (f.mpr (.inl rfl))
  rw [(D.shape_paths h (D.parent z)).2.2 z hz,(D.shape_paths h z).2.1] at hb
  have hh := (D.shape_paths h z).2.1
  grind

theorem isTree (h : D.Shape) : D.tree.IsTree := by
  let : Nonempty V := ⟨D.s⟩
  refine ⟨⟨fun a b ↦ (D.to_root h a).trans (D.to_root h b).symm⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro u v adj
  have root := (D.shape_paths h u).1
  obtain ⟨ne,he | he⟩ := adj
  · rw [← he]
    exact D.bridge h (by grind)
  · rw [← he,Sym2.eq_swap]
    exact D.bridge h (by grind)


/-- The deletion component on either end of any tree edge is a minimum
cut of the graph between those two vertices, of the indicated weight. -/
def EdgeProperty (G : SimpleGraph V) : Prop :=
  ∀ u v, D.tree.Adj u v → u ∈ D.component u v ∧ v ∉ D.component u v ∧
    (cutSet G (D.component u v)).encard = min (D.w u) (D.w v) ∧
    ∀ r, G.IsEdgeReachable r u v ↔ r ≤ min (D.w u) (D.w v)

private theorem child_weight (h : D.Shape) (z : V) :
    min (D.w z) (D.w (D.parent z)) = D.w z := by
  apply min_eq_left
  unfold parent
  split <;> simp [h.ws,h.wt,(h.bounds z).2]

theorem edge_property {G : SimpleGraph V} (rep : D.Represents G) : D.EdgeProperty G := by
  intro u v edge
  have hn := edge.ne
  have root := (D.shape_paths rep.shape u).1
  have value : ∀ r, G.IsEdgeReachable r u v ↔ r ≤ min (D.w u) (D.w v) := by
    intro r
    simp [rep.table,hn]
  refine ⟨?_,?_,?_,value⟩
  · exact .rfl
  · exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (D.isTree rep.shape).isAcyclic edge)
  · rcases edge.2 with he | he
    · have h := (rep.edges u (by grind)).2.2
      rw [← he,(D.fundamental rep.shape (z := u) (by grind)).1,D.child_weight rep.shape]
      exact h
    · have hv : v ≠ D.s := by grind
      rw [← he,(D.fundamental rep.shape hv).2,min_comm,D.child_weight rep.shape]
      have comp : cutSet G (asSet (D.branch v))ᶜ = cutSet G (asSet (D.branch v)) := by
        ext e
        induction e using Sym2.inductionOn with
        | _ a b => simp [mem_cutSet,splitBy]; tauto
      rw [comp]
      exact (rep.edges v hv).2.2

/-- The actual component facing the child is also the least source
side of a minimum cut from that child to the root. -/
theorem nearest_root {G : SimpleGraph V} (rep : D.Represents G) (z : V) (hz : z ≠ D.s) :
    let A := D.component z (D.parent z)
    z ∈ A ∧ D.s ∉ A ∧ (cutSet G A).encard = D.w z ∧
    G.IsEdgeReachable (D.w z) z D.s ∧
    ∀ B : Set V, z ∈ B → D.s ∉ B → (cutSet G B).encard = D.w z → A ⊆ B := by
  dsimp only
  rw [(D.fundamental rep.shape hz).1]
  obtain ⟨_,⟨hs,ht⟩,val⟩ := rep.edges z hz
  refine ⟨hs,by simp [asSet,ht],val,?_,rep.nearest z hz⟩
  rw [rep.table,rep.shape.ws]
  exact Or.inr (le_min le_rfl (rep.shape.bounds z).2)

end CutUpdate.Hu.Star
