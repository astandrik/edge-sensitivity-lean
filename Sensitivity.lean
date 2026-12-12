import FastProof
import CutRule
import Solver

/-! End-to-end statements for the actual executable functions on `Fin n`. -/

namespace CutUpdate

open SimpleGraph

variable {V : Type} [DecidableEq V]

private theorem already {E : Edges V} {x y : V} (hne : x ≠ y) :
    E.any (fun e ↦ decide ((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))) = true ↔
      (graph E).Adj x y := by
  simp [List.any_eq_true, graph_adj, hne, und]

theorem Spec.safe_iff {E : Edges V} {a : Profile V} {s t : V} (hs : Spec E (Cut s t) a)
    (hu : Unique E) (x y : V) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ safeQuery E a x y := by
  rw [safeQuery]
  by_cases he : x = y
  · rw [if_pos he, sup_eq_left.mpr ((edge_le_iff _).mpr (.inl he))]
    exact hs.value_iff hu k
  rw [if_neg he]
  by_cases h : (graph E).Adj x y
  · rw [if_pos ((already he).mpr h), sup_eq_left.mpr ((edge_le_iff _).mpr (.inr h))]
    exact hs.value_iff hu k
  · rw [if_neg (mt (already he).mp h)]
    exact hs.query_iff hu he h k

variable {n : ℕ} {E : Edges (Fin n)} {s t x y : Fin n}

theorem build_spec (E : Edges (Fin n)) (hst : s ≠ t) :
    Spec E (Cut s t) (build E s t).view :=
  checkedIndex_spec E hst _

theorem build_value_iff (hu : Unique E) (hst : s ≠ t) (k : ℕ) :
    (graph E).IsEdgeReachable k s t ↔ k ≤ (build E s t).value :=
  (build_spec E hst).value_iff hu k

theorem build_improves_iff (hu : Unique E) (hst : s ≠ t)
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) :
    improves (build E s t).view x y = true ↔
      (graph E ⊔ edge x y).IsEdgeReachable ((build E s t).value + 1) s t :=
  ((build_spec E hst).gain_iff hu hne hf).symm

/-- Fast query under the fresh non-loop contract. -/
theorem query_correct (hu : Unique E) (hst : s ≠ t)
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ (build E s t).ask x y :=
  (build_spec E hst).query_iff hu hne hf k

/-- Safe query, also covering loops, duplicate edges and reversed duplicates. -/
theorem safeQuery_correct (hu : Unique E) (hst : s ≠ t) (x y : Fin n) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ safeQuery E (build E s t).view x y :=
  (build_spec E hst).safe_iff hu x y k

theorem fromScratch_correct (hu : Unique E) (hst : s ≠ t) (k : ℕ) :
    (graph E).IsEdgeReachable k s t ↔ k ≤ fromScratch E s t := by
  rw [fromScratch, fastValue_eq]
  exact checkedValue_iff List.mem_finRange hst hu _ k

theorem fromFlow_correct (hu : Unique E) (hst : s ≠ t) (state : FlowState)
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ fromFlow state E s t x y := by
  rw [← graph_cons, fromFlow, fastValue_eq]
  exact checkedValue_iff List.mem_finRange hst (fresh_unique hu hne hf) _ k

private theorem eq_of_thresholds {a b : ℕ} (h : ∀ k, k ≤ a ↔ k ≤ b) : a = b :=
  le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl)

/-- The three implementations agree for every valid input, even with a bad warm start. -/
theorem methods_agree (hu : Unique E) (hst : s ≠ t) (state : FlowState)
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) :
    (build E s t).ask x y = fromScratch ((x,y)::E) s t ∧
    (build E s t).ask x y = fromFlow state E s t x y := by
  constructor
  · apply eq_of_thresholds
    intro k
    rw [← query_correct hu hst hne hf, ← fromScratch_correct (fresh_unique hu hne hf) hst,
      graph_cons]
  · exact eq_of_thresholds fun k ↦ (query_correct hu hst hne hf k).symm.trans
      (fromFlow_correct hu hst state hne hf k)

/-- Strict mode for callers who prefer a rejection over an exponential fallback. -/
def verifyOnly (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) : Option (Index n) :=
  if fastAccept E s t w then some (pack w.profile) else none

theorem verifyOnly_spec {w : Witness (Fin n)} {a : Index n}
    (h : verifyOnly E s t w = some a) : Spec E (Cut s t) a.view := by
  rw [verifyOnly] at h
  split at h
  · rename_i ok
    have e := Option.some.inj h
    rw [← e, view_pack]
    apply accept_sound List.mem_finRange
    rwa [← fastAccept_eq]
  · contradiction

/-- Answers depend only on the accepted certificate and the graph contract. -/
theorem verifyOnly_correct (hu : Unique E) {w : Witness (Fin n)} {a : Index n}
    (h : verifyOnly E s t w = some a)
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ a.ask x y :=
  (verifyOnly_spec h).query_iff hu hne hf k

theorem arbitrary_query (hu : Unique E) (hst : s ≠ t) (w : Witness (Fin n))
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ (checkedIndex E s t w).ask x y :=
  (checkedIndex_spec E hst w).query_iff hu hne hf k

end CutUpdate
