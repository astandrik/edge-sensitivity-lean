import EdgeLimit

/-!
Sharp failure of the endpoint rule and even of the complete table of old
pairwise threshold answers. Index n means old value k=n+1, on k+3 vertices.
-/

namespace CutUpdate.Twins
open SimpleGraph

inductive Vertex (n : ℕ)
  | s | t | x | y | u (i : Fin n)
  deriving DecidableEq

open Vertex
variable {n : ℕ}

private def vertices (n : ℕ) : List (Vertex n) := s :: t :: x :: y :: (List.finRange n).map u

instance (n : ℕ) : Fintype (Vertex n) :=
  Fintype.ofList (vertices n) (by intro a; cases a <;> simp [vertices])

theorem order (n : ℕ) : Fintype.card (Vertex n) = n + 4 := by
  have hu : Function.Injective (@u n) := fun _ _ h ↦ by simpa using h
  have hd : (vertices n).Nodup := by
    have hh := (List.nodup_finRange n).map hu
    simp [vertices, hh]
  change (vertices n).toFinset.card = _
  rw [List.toFinset_card_of_nodup hd]
  simp [vertices]

private def arms (ids : List (Fin n)) : Edges (Vertex n) :=
  ids.flatMap fun i ↦ [(s, u i), (u i, t)]

private def core (n : ℕ) : Edges (Vertex n) := (s,t) :: arms (List.finRange n)

/-- An edge st, n two-edge paths, and two leaves. Only the neighbor of y varies. -/
def edges (n : ℕ) (b : Bool) : Edges (Vertex n) :=
  (s,x) :: ((if b then t else s),y) :: core n

def network (n : ℕ) (b : Bool) := graph (edges n b)

private theorem arm_mem (ids : List (Fin n)) (a b : Vertex n) :
    Sym2.mk a b ∈ (arms ids).map und ↔
      ∃ i ∈ ids, (s = a ∧ u i = b) ∨ (s = b ∧ u i = a) ∨
        (u i = a ∧ t = b) ∨ (u i = b ∧ t = a) := by
  simp only [arms, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    und, Sym2.eq_iff]
  constructor
  · rintro ⟨e, ⟨i, hi, rfl | rfl⟩, h⟩
    · exact ⟨i, hi, by simp only at h; tauto⟩
    · exact ⟨i, hi, by simp only at h; tauto⟩
  · rintro ⟨i, hi, h⟩
    rcases h with h | h | h | h
    · exact ⟨(s,u i), ⟨i, hi, Or.inl rfl⟩, Or.inl h⟩
    · exact ⟨(s,u i), ⟨i, hi, Or.inl rfl⟩, Or.inr h⟩
    · exact ⟨(u i,t), ⟨i, hi, Or.inr rfl⟩, Or.inl h⟩
    · exact ⟨(u i,t), ⟨i, hi, Or.inr rfl⟩, Or.inr h⟩

private theorem arms_unique (ids : List (Fin n)) (h : ids.Nodup) : Unique (arms ids) := by
  induction ids with
  | nil => simp [arms, Unique]
  | cons i ids ih =>
    rw [List.nodup_cons] at h
    change Unique ((s,u i) :: (u i,t) :: arms ids)
    have hh := ih h.2
    rw [Unique, List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hh⟩
    · change Sym2.mk s (u i) ∉ Sym2.mk (u i) t :: (arms ids).map und
      simp [arm_mem, h.1]
    · change Sym2.mk (u i) t ∉ (arms ids).map und
      simp [arm_mem, h.1]

private theorem unique (n : ℕ) (b : Bool) : Unique (edges n b) := by
  have h := arms_unique _ (List.nodup_finRange n)
  change (List.map und (arms (List.finRange n))).Nodup at h
  change (Sym2.mk s x :: Sym2.mk (if b then t else s) y :: Sym2.mk s t ::
    (arms (List.finRange n)).map und).Nodup
  cases b <;> simp [List.nodup_cons, arm_mem, h]

theorem fresh (n : ℕ) (b : Bool) : ¬ (network n b).Adj x y := by
  rw [network, graph_adj]
  change ¬ (Sym2.mk x y ∈ (Sym2.mk s x :: Sym2.mk (if b then t else s) y ::
    Sym2.mk s t :: (arms (List.finRange n)).map und) ∧ _)
  cases b <;> simp [arm_mem]

private theorem arms_split (ids : List (Fin n)) (A : Side (Vertex n)) (h : A s ≠ A t) :
    cost (arms ids) A = ids.length := by
  induction ids with
  | nil => simp [cost, arms]
  | cons i ids ih =>
    change cost ((s,u i) :: (u i,t) :: arms ids) A = _
    rw [cost_cons, cost_cons, ih, List.length_cons]
    simp only [crosses]
    cases hs : A s <;> cases ht : A t <;> cases A (u i) <;> simp_all

private theorem core_cut (A : Side (Vertex n)) (h : Cut s t A) : cost (core n) A = n+1 := by
  rw [core, cost_cons, arms_split _ A (by simp [h.1,h.2])]
  simp [crosses, h.1, h.2]

private theorem arms_agree (ids : List (Fin n)) (A B : Side (Vertex n)) (hs : A s = B s)
    (ht : A t = B t) (hu : ∀ i, A (u i) = B (u i)) : cost (arms ids) A = cost (arms ids) B := by
  induction ids with
  | nil => simp [cost, arms]
  | cons i ids ih =>
    change cost ((s,u i) :: (u i,t) :: arms ids) _ = cost ((s,u i) :: (u i,t) :: arms ids) _
    simp only [cost_cons, ih, crosses, hs, ht, hu]

private def align (b : Bool) (A : Side (Vertex n)) : Side (Vertex n)
  | x => A s
  | y => A (if b then t else s)
  | v => A v

private theorem aligned (b : Bool) (A : Side (Vertex n)) :
    cost (edges n b) (align b A) = cost (core n) A := by
  have hh := arms_agree (List.finRange n) (align b A) A rfl rfl (fun _ ↦ rfl)
  cases b <;> simp [edges, core, cost_cons, crosses, hh, align]

private def tip (v : Vertex n) (c : Bool) : Side (Vertex n) :=
  fun z ↦ if z = v then c else !c

private theorem tip_cost (b c : Bool) {v : Vertex n} (hv : v = x ∨ v = y) :
    cost (edges n b) (tip v c) = 1 := by
  have ha : cost (arms (List.finRange n)) (tip v c) = 0 := by
    rw [cost, List.countP_eq_zero]
    intro e he
    simp only [arms, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨i, _, rfl | rfl⟩ <;> rcases hv with rfl | rfl <;> simp [crosses, tip]
  rcases hv with rfl | rfl <;> cases b <;> cases c <;>
    simp [edges, core, cost_cons, ha, crosses, tip]

private theorem positive (b : Bool) {v w : Vertex n} {A : Side (Vertex n)}
    (cut : Cut v w A) : 1 ≤ cost (edges n b) A := by
  by_contra! h
  have zero : cost (edges n b) A = 0 := by omega
  rw [cost, List.countP_eq_zero] at zero
  have agree {a d} (he : (a,d) ∈ edges n b) : A a = A d := by
    simpa [crosses] using zero (a,d) he
  have hs : A s = A t := agree (by simp [edges,core])
  have same (a : Vertex n) : A s = A a := by
    cases a with
    | s => rfl
    | t => exact hs
    | x => exact agree (by simp [edges])
    | y =>
      have hh : A (if b then t else s) = A y := agree (by simp [edges])
      cases b
      · exact hh
      · exact hs.trans hh
    | u i =>
      apply agree
      simp only [edges, core, List.mem_cons, arms, List.mem_flatMap]
      exact Or.inr (Or.inr (Or.inr ⟨i, List.mem_finRange i, by simp⟩))
  exact Bool.noConfusion (show true = false from cut.1.symm.trans
    (((same v).symm.trans (same w)).trans cut.2))

/-- A cut in one graph is matched at no greater cost in the other.
For two nonleaves, move each leaf to its neighbor. A leaf terminal can be isolated. -/
private theorem match_cut (a b : Bool) {v w : Vertex n} {A : Side (Vertex n)}
    (cut : Cut v w A) : ∃ B, Cut v w B ∧ cost (edges n a) B ≤ cost (edges n b) A := by
  have ne : v ≠ w := fun h ↦ by have hh := cut.1; rw [h, cut.2] at hh; contradiction
  by_cases hv : v = x ∨ v = y
  · exact ⟨tip v true, by simp [Cut, tip, Ne.symm ne], by rw [tip_cost _ _ hv]; exact positive b cut⟩
  by_cases hw : w = x ∨ w = y
  · exact ⟨tip w false, by simp [Cut, tip, ne], by rw [tip_cost _ _ hw]; exact positive b cut⟩
  have keep (z : Vertex n) (hz : ¬ (z = x ∨ z = y)) : align a A z = A z := by
    cases z <;> simp_all only [align, or_true, true_or, not_true_eq_false]
  refine ⟨align a A, ⟨(keep v hv).trans cut.1, (keep w hw).trans cut.2⟩, ?_⟩
  rw [aligned, edges, cost_cons, cost_cons]
  omega

private theorem transfer (a b : Bool) (v w : Vertex n) (r : ℕ)
    (h : (network n a).IsEdgeReachable r v w) : (network n b).IsEdgeReachable r v w := by
  rw [network, edgeReachable_iff (unique n a)] at h
  rw [network, edgeReachable_iff (unique n b)]
  intro A cut
  obtain ⟨B,hB,hcost⟩ := match_cut a b cut
  exact (h B hB).trans hcost

/-- All old pairwise deletion thresholds agree, including for all auxiliary vertices. -/
theorem same_table (n : ℕ) (v w : Vertex n) (r : ℕ) :
    (network n true).IsEdgeReachable r v w ↔ (network n false).IsEdgeReachable r v w :=
  ⟨transfer true false v w r, transfer false true v w r⟩

private def src (n : ℕ) : Side (Vertex n) := fun v ↦ decide (v = s)

private theorem before (n : ℕ) (b : Bool) :
    (network n b).IsEdgeReachable (n+1) s t ∧ ¬(network n b).IsEdgeReachable (n+2) s t := by
  rw [network, edgeReachable_iff (unique n b), edgeReachable_iff (unique n b)]
  constructor
  · intro A h
    rw [edges, cost_cons, cost_cons, core_cut _ h]
    omega
  · intro h
    have hh := h (align b (src n)) (by simp [Cut, align, src])
    rw [aligned, core_cut _ (by simp [Cut, src])] at hh
    omega

theorem after_iff (n : ℕ) (b : Bool) :
    (network n b ⊔ edge x y).IsEdgeReachable (n+2) s t ↔ b = true := by
  rw [network, threshold (unique n b) s t x y (by simp) (fresh n b) (n+1)]
  constructor
  · intro h
    have hh := h.2 (align b (src n)) (by simp [Cut, align, src])
      (by rw [aligned, core_cut _ (by simp [Cut, src])])
    cases b
    · simp [align,src] at hh
    · rfl
  · rintro rfl
    refine ⟨(before n true).1, ?_⟩
    intro A cut hc
    rw [edges, cost_cons, cost_cons, core_cut _ cut] at hc
    simp only [crosses,cut.1,cut.2,if_true] at hc
    cases hx : A x <;> cases hy : A y <;> simp_all

/-- For every positive old value, two labelled graphs attain the order bound.
All four special vertices are distinct, both queries are fresh, and the original
threshold tables agree. A positive response occurs only in the first graph.
In particular, the endpoint rule misses that response at every level above one. -/
theorem sharp (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V) (s t x y : V),
      Fintype.card V = k + 3 ∧ s ≠ t ∧ x ≠ y ∧
      s ≠ x ∧ s ≠ y ∧ t ≠ x ∧ t ≠ y ∧ ¬G.Adj x y ∧ ¬H.Adj x y ∧
      (∀ a b r, G.IsEdgeReachable r a b ↔ H.IsEdgeReachable r a b) ∧
      G.IsEdgeReachable k s t ∧ ¬G.IsEdgeReachable (k+1) s t ∧
      ¬endpointRule G (k+1) s t x y ∧
      (G ⊔ edge x y).IsEdgeReachable (k+1) s t ∧
      ¬(H ⊔ edge x y).IsEdgeReachable (k+1) s t := by
  cases k with
  | zero => omega
  | succ n =>
    have negative : ¬(network n false ⊔ edge x y).IsEdgeReachable (n+2) s t := by
      rw [after_iff]
      simp
    refine ⟨Vertex n, inferInstance, network n true, network n false, s, t, x, y,
      order n, by simp, by simp, by simp, by simp, by simp, by simp, fresh n true, fresh n false,
      same_table n, (before n true).1, (before n true).2, ?_, (after_iff n true).mpr rfl, negative⟩
    intro h
    have hh : endpointRule (network n false) (n+2) s t x y := by
      unfold endpointRule at *
      simpa only [same_table] using h
    exact negative ((positive_iff _ _ _ _ _ (by simp) (fresh n false) (n+1) hh).mpr
      (before n false).1)

end CutUpdate.Twins
