import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-! The edge-insertion rule for arbitrary simple graphs and natural thresholds. -/

namespace CutUpdate
open SimpleGraph

variable {V : Type*}

def splitBy (A : Set V) (x y : V) : Prop := ¬ (x ∈ A ↔ y ∈ A)

/-- Set of unordered edges that cross the bipartition. -/
def cutSet (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {z | ∃ x y, z = Sym2.mk x y ∧ G.Adj x y ∧ splitBy A x y}

theorem mem_cutSet (G : SimpleGraph V) (A : Set V) (x y : V) :
    Sym2.mk x y ∈ cutSet G A ↔ G.Adj x y ∧ splitBy A x y := by
  constructor
  · rintro ⟨u, v, heq, hadj, hc⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, hc⟩
    · exact ⟨hadj.symm, fun h ↦ hc h.symm⟩
  · exact fun h ↦ ⟨x, y, rfl, h⟩

/-- Deletion resilience equals a lower bound on every separating edge cut.
The vertex type and the set of old edges may both be infinite. -/
theorem cut_characterization (G : SimpleGraph V) (s t : V) (k : ℕ) :
    G.IsEdgeReachable k s t ↔
      ∀ A : Set V, s ∈ A → t ∉ A → (k : ℕ∞) ≤ (cutSet G A).encard := by
  constructor
  · intro hn A hs ht
    by_contra! h
    obtain ⟨w⟩ := hn h
    obtain ⟨d, _, hu, hv⟩ := w.exists_boundary_dart A hs ht
    obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp d.adj
    exact hnot ((mem_cutSet G A _ _).mpr ⟨hadj, fun he ↦ hv (he.mp hu)⟩)
  · intro h X hx
    by_contra ht
    let A : Set V := {v | (G.deleteEdges X).Reachable s v}
    have hsub : cutSet G A ⊆ X := by
      rintro _ ⟨x, y, rfl, hadj, hsep⟩
      by_contra hn
      have hxy : (G.deleteEdges X).Reachable x y := (deleteEdges_adj.mpr ⟨hadj, hn⟩).reachable
      exact hsep ⟨fun h ↦ Reachable.trans h hxy, fun h ↦ Reachable.trans h hxy.symm⟩
    exact hx.not_ge ((h A Reachable.rfl ht).trans (Set.encard_mono hsub))

theorem cut_insert (G : SimpleGraph V) (A : Set V) {x y : V} (hne : x ≠ y)
    (hs : splitBy A x y) :
    cutSet (G ⊔ edge x y) A = insert (Sym2.mk x y) (cutSet G A) := by
  ext z
  induction z using Sym2.inductionOn with
  | _ u v =>
    simp only [mem_cutSet, Set.mem_insert_iff, sup_adj, edge_adj, Sym2.eq_iff]
    unfold splitBy at *
    grind

theorem cut_same (G : SimpleGraph V) (A : Set V) {x y : V} (hs : ¬splitBy A x y) :
    cutSet (G ⊔ edge x y) A = cutSet G A := by
  ext z
  induction z using Sym2.inductionOn with
  | _ u v =>
    simp only [mem_cutSet, sup_adj, edge_adj]
    unfold splitBy at *
    grind

/-- For a fresh edge, reaching level k+1 requires the old level k and separation of
the new endpoints by every old s-t cut of size k. -/
theorem insert_threshold (G : SimpleGraph V) (s t x y : V) (hne : x ≠ y)
    (hf : ¬G.Adj x y) (k : ℕ) :
    (G ⊔ edge x y).IsEdgeReachable (k+1) s t ↔
      G.IsEdgeReachable k s t ∧
        ∀ A : Set V, s ∈ A → t ∉ A → (cutSet G A).encard = k → splitBy A x y := by
  have hn (A : Set V) : Sym2.mk x y ∉ cutSet G A :=
    fun h ↦ hf ((mem_cutSet _ _ _ _).mp h).1
  rw [cut_characterization, cut_characterization, ENat.natCast_add, ENat.natCast_one]
  constructor
  · intro h
    constructor
    · intro A hs ht
      have ha := h A hs ht
      by_cases hc : splitBy A x y
      · rw [cut_insert G A hne hc, Set.encard_insert_of_notMem (hn A),
          ENat.add_le_add_iff_right ENat.one_ne_top] at ha
        exact ha
      · rw [cut_same G A hc] at ha
        exact (le_self_add : (k : ℕ∞) ≤ k + 1).trans ha
    · intro A hs ht he hc
      have ha := h A hs ht
      rw [cut_same (x := x) (y := y) G A (fun hsep ↦ hsep hc), he] at ha
      exact (ENat.lt_natCast_add_one_iff.mpr le_rfl).not_ge ha
  · rintro ⟨h, hall⟩ A hs ht
    have low := h A hs ht
    by_cases hc : splitBy A x y
    · rw [cut_insert G A hne hc, Set.encard_insert_of_notMem (hn A),
        ENat.add_le_add_iff_right ENat.one_ne_top]
      exact low
    · rw [cut_same G A hc]
      apply le_of_not_gt
      intro hlt
      exact hc (hall A hs ht (le_antisymm (ENat.lt_natCast_add_one_iff.mp hlt) low))

end CutUpdate
