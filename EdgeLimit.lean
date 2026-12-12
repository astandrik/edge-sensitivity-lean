import Cuts

/-! What can and cannot be inferred from old threshold answers. -/

namespace CutUpdate
open SimpleGraph

variable {V : Type*}

/-- The ordinary three-case rule with level r put in place of reachability. -/
def endpointRule (G : SimpleGraph V) (r : ℕ) (s t x y : V) : Prop :=
  G.IsEdgeReachable r s t ∨
    (G.IsEdgeReachable r s x ∧ G.IsEdgeReachable r y t) ∨
    (G.IsEdgeReachable r s y ∧ G.IsEdgeReachable r x t)

/-- Conditional on a positive endpoint test, the lower threshold is exact. -/
theorem positive_iff (G : SimpleGraph V) (s t x y : V) (hne : x ≠ y) (hf : ¬G.Adj x y)
    (k : ℕ) (h : endpointRule G (k+1) s t x y) :
    (G ⊔ edge x y).IsEdgeReachable (k+1) s t ↔ G.IsEdgeReachable k s t := by
  rw [insert_threshold G s t x y hne hf]
  refine ⟨And.left, fun hk ↦ ⟨hk, ?_⟩⟩
  intro A hs ht hc
  have small {a b : V} (ha : a ∈ A) (hb : b ∉ A) : ¬G.IsEdgeReachable (k+1) a b := by
    intro reach
    have q := (cut_characterization G a b (k+1)).mp reach A ha hb
    rw [hc, ENat.natCast_add, ENat.natCast_one] at q
    exact (ENat.lt_natCast_add_one_iff.mpr le_rfl).not_ge q
  intro eq
  rcases h with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact small hs ht h
  · exact small (eq.mp (by by_contra hx; exact small hs hx h₁)) ht h₂
  · exact small (eq.mpr (by by_contra hy; exact small hs hy h₁)) ht h₂

/-- At the smallest possible order, both terminals must already be universal. -/
private theorem universal_of_resilience [Fintype V] {G : SimpleGraph V} {s t : V} {k : ℕ}
    (hne : s ≠ t) (h : G.IsEdgeReachable (k+1) s t) (low : Fintype.card V ≤ k+2) :
    ∀ v, v ≠ s → G.Adj s v := by
  classical
  have bound := h.le_degree hne
  have incl : G.neighborFinset s ⊆ Finset.univ.erase s := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset s v).mp hv).ne.symm, Finset.mem_univ _⟩
  have eq := Finset.eq_of_subset_of_card_le incl (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_neighborFinset_eq_degree]
    omega)
  intro v hv
  rw [← G.mem_neighborFinset, eq]
  exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩

/-- Every vertex other than s supplies a distinct edge of a separating cut. -/
private theorem all_neighbors [Fintype V] {G : SimpleGraph V} {s t : V} {k : ℕ}
    (left : ∀ v, v ≠ s → G.Adj s v) (right : ∀ v, v ≠ t → G.Adj t v)
    (enough : k+1 < Fintype.card V) : G.IsEdgeReachable (k+1) s t := by
  classical
  rw [cut_characterization]
  intro A hs ht
  let D := (Finset.univ.erase s : Finset V)
  let f (z : V) := if z ∈ A then Sym2.mk z t else Sym2.mk s z
  have map : Set.MapsTo f (D : Set V) (cutSet G A) := by
    intro z hz
    have hzs := (Finset.mem_erase.mp hz).1
    dsimp [f]
    split
    · next hzA =>
      rw [mem_cutSet]
      exact ⟨(right z (fun he ↦ ht (he ▸ hzA))).symm, fun h ↦ ht (h.mp hzA)⟩
    · next hzA =>
      rw [mem_cutSet]
      exact ⟨left z hzs, fun h ↦ hzA (h.mp hs)⟩
  have inj : Set.InjOn f (D : Set V) := by
    intro a ha b hb eq
    have haa := (Finset.mem_erase.mp ha).1
    have hbb := (Finset.mem_erase.mp hb).1
    dsimp [f] at eq
    split at eq <;> split at eq <;> rw [Sym2.eq_iff] at eq <;> grind
  have q := Set.encard_le_encard_of_injOn map inj
  rw [Set.encard_coe_eq_coe_finsetCard] at q
  unfold D at q
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at q
  exact le_trans (ENat.natCast_le_natCast.mpr (by omega)) q

/-- A gain from k to k+1 by an insertion away from both terminals needs k+3 vertices. -/
theorem order_bound [Fintype V] {G : SimpleGraph V} {s t x y : V} {k : ℕ}
    (hst : s ≠ t) (hsx : s ≠ x) (hsy : s ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (old : ¬G.IsEdgeReachable (k+1) s t)
    (gain : (G ⊔ edge x y).IsEdgeReachable (k+1) s t) : k+3 ≤ Fintype.card V := by
  classical
  by_contra! h
  have low : Fintype.card V ≤ k+2 := by omega
  have l := universal_of_resilience hst gain low
  have r := universal_of_resilience hst.symm gain.symm low
  have enough := lt_of_le_of_lt (gain.le_degree hst) (degree_lt_card_verts s)
  apply old
  apply all_neighbors _ _ enough
  · intro v hv
    have h' := l v hv
    rw [sup_adj, edge_adj] at h'
    grind
  · intro v hv
    have h' := r v hv
    rw [sup_adj, edge_adj] at h'
    grind

end CutUpdate
