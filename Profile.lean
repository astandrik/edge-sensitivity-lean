import Cuts

/-!
# Extreme source sides

The minimum source sides form a lattice. Their intersection and union suffice for
every independent insertion query on a fixed pair of terminals.
-/

namespace CutUpdate

variable {V : Type}

/-- Both endpoints of the interval are optimal and enclose every minimizer. -/
structure Spec (E : Edges V) (F : Side V → Prop) (a : Profile V) : Prop where
  low : F a.lo
  high : F a.hi
  lowCost : cost E a.lo = a.value
  highCost : cost E a.hi = a.value
  bound : ∀ S, F S → a.value ≤ cost E S
  sandwich : ∀ S, F S → cost E S = a.value → Sub a.lo S ∧ Sub S a.hi

variable {E : Edges V} {s t : V} {F G H : Side V → Prop} {a b : Profile V}

theorem Spec.value_iff (ha : Spec E (Cut s t) a) (hu : Unique E) (k : ℕ) :
    (graph E).IsEdgeReachable k s t ↔ k ≤ a.value := by
  rw [edgeReachable_iff hu]
  exact ⟨fun h ↦ ha.lowCost ▸ h a.lo ha.low, fun h S hs ↦ h.trans (ha.bound S hs)⟩

/-- All minimum cuts separate the new endpoints iff they belong to the two opposite cores. -/
theorem Spec.cross_iff (ha : Spec E F a) (x y : V) :
    improves a x y = true ↔ ∀ S, F S → cost E S = a.value → S x ≠ S y := by
  have hh := (ha.sandwich a.lo ha.low ha.lowCost).2
  constructor
  · intro h S hs hc
    obtain ⟨hl, hr⟩ := ha.sandwich S hs hc
    have := hl x
    have := hl y
    have := hr x
    have := hr y
    unfold improves at h
    grind
  · intro h
    have left := h _ ha.low ha.lowCost
    have right := h _ ha.high ha.highCost
    have := hh x
    have := hh y
    unfold improves
    cases hx : a.lo x <;> cases hy : a.lo y <;> grind

theorem Spec.gain_iff (ha : Spec E (Cut s t) a) (hu : Unique E)
    {x y : V} (hne : x ≠ y) (hf : ¬(graph E).Adj x y) :
    (graph E ⊔ SimpleGraph.edge x y).IsEdgeReachable (a.value + 1) s t ↔
      improves a x y = true := by
  rw [threshold hu s t x y hne hf, ha.value_iff hu, ha.cross_iff]
  simp

/-- A query gives the exact deletion threshold, not just a sufficient condition. -/
theorem Spec.query_iff (ha : Spec E (Cut s t) a) (hu : Unique E)
    {x y : V} (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ SimpleGraph.edge x y).IsEdgeReachable k s t ↔ k ≤ query a x y := by
  have step := ha.gain_iff hu hne hf
  have hu' := fresh_unique hu hne hf
  have base := (ha.value_iff hu a.value).mpr le_rfl
  unfold query
  constructor
  · intro hk
    have upper := hk
    rw [← graph_cons, edgeReachable_iff hu'] at upper
    have hb := upper a.lo ha.low
    rw [cost_cons, ha.lowCost] at hb
    by_cases h : a.value + 1 ≤ k
    · have hgain := step.mp (hk.anti h)
      rw [hgain]
      cases he : crosses a.lo (x,y) <;> rw [he] at hb <;> simp at hb ⊢ <;> omega
    · omega
  · intro hk
    cases he : improves a x y
    · rw [he] at hk
      exact (base.mono (show graph E ≤ graph E ⊔ SimpleGraph.edge x y from le_sup_left)).anti
        (by simpa using hk)
    · rw [he] at hk
      exact (step.mpr he).anti (by simpa using hk)

/-- Interval of sides obtained from A by freely placing the vertices in vs. -/
def Box (A : Side V) (vs : List V) (S : Side V) : Prop :=
  Sub A S ∧ ∀ z, S z = true → A z = true ∨ z ∈ vs

private lemma closed_box {A S T : Side V} {vs : List V} (hs : Box A vs S) (ht : Box A vs T) :
    Box A vs (meetSide S T) ∧ Box A vs (joinSide S T) := by
  unfold Box Sub at *
  simp only [meetSide, joinSide, Bool.and_eq_true, Bool.or_eq_true]
  grind

private lemma cheaper (hfg : ∀ S, F S ↔ G S ∨ H S) (ha : Spec E G a)
    (hb : Spec E H b) (hlt : a.value < b.value) : Spec E F a := by
  refine ⟨(hfg _).mpr (.inl ha.low), (hfg _).mpr (.inl ha.high), ha.lowCost,
    ha.highCost, ?_, ?_⟩
  · intro S hs
    exact ((hfg S).mp hs).elim (ha.bound S) (fun h ↦ hlt.le.trans (hb.bound S h))
  · intro S hs he
    rcases (hfg S).mp hs with hg | hh
    · exact ha.sandwich S hg he
    · have := hb.bound S hh
      omega

private lemma merge_specs (hfg : ∀ S, F S ↔ G S ∨ H S)
    (closed : ∀ {S T}, F S → F T → F (meetSide S T) ∧ F (joinSide S T))
    (ha : Spec E G a) (hb : Spec E H b) : Spec E F (combine a b) := by
  unfold combine
  split
  · exact cheaper hfg ha hb ‹_›
  split
  · exact cheaper (fun S ↦ (hfg S).trans or_comm) hb ha ‹_›
  have heq : b.value = a.value := by omega
  have lb : ∀ S, F S → a.value ≤ cost E S := by
    intro S hs
    rcases (hfg S).mp hs with h | h
    · exact ha.bound S h
    · rw [← heq]
      exact hb.bound S h
  have both : ∀ S T, G S → H T → cost E S = a.value → cost E T = b.value →
      cost E (meetSide S T) = a.value ∧ cost E (joinSide S T) = a.value := by
    intro S T hs ht hc hd
    obtain ⟨hm, hj⟩ := closed ((hfg _).mpr (.inl hs)) ((hfg _).mpr (.inr ht))
    have := lb _ hm
    have := lb _ hj
    have := submodular E S T
    omega
  refine ⟨(closed ((hfg _).mpr (.inl ha.low)) ((hfg _).mpr (.inr hb.low))).1,
    (closed ((hfg _).mpr (.inl ha.high)) ((hfg _).mpr (.inr hb.high))).2,
    (both _ _ ha.low hb.low ha.lowCost hb.lowCost).1,
    (both _ _ ha.high hb.high ha.highCost hb.highCost).2, lb, ?_⟩
  intro S hs hcost
  change Sub (meetSide a.lo b.lo) S ∧ Sub S (joinSide a.hi b.hi)
  rcases (hfg S).mp hs with h | h
  · obtain ⟨hl, hr⟩ := ha.sandwich _ h hcost
    exact ⟨fun x hx ↦ hl x (Bool.and_eq_true _ _ |>.mp hx).1,
      fun x hx ↦ by simp [joinSide, hr x hx]⟩
  · obtain ⟨hl, hr⟩ := hb.sandwich _ h (hcost.trans heq.symm)
    exact ⟨fun x hx ↦ hl x (Bool.and_eq_true _ _ |>.mp hx).2,
      fun x hx ↦ by simp [joinSide, hr x hx]⟩

variable [DecidableEq V]

private lemma box_split (A : Side V) (v : V) (vs : List V) (S : Side V) :
    Box A (v::vs) S ↔ Box A vs S ∨ Box (put A v) vs S := by
  simp only [Box, Sub, put, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
  by_cases h : S v = true <;> grind

theorem sweep_spec (E : Edges V) (vs : List V) (A : Side V) :
    Spec E (Box A vs) (sweep E vs A) := by
  induction vs generalizing A with
  | nil =>
    have he : ∀ S, Box A [] S → S = A := by
      intro S h
      funext v
      have := h.1 v
      have := h.2 v
      cases hx : S v <;> cases hy : A v <;> grind
    have ha : Box A [] A := ⟨fun _ h ↦ h, fun _ h ↦ .inl h⟩
    rw [sweep]
    refine ⟨ha, ha, rfl, rfl, fun S h ↦ ?_, fun S h _ ↦ ?_⟩
    · rw [he S h]
    · rw [he S h]
      exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  | cons v vs ih =>
    rw [sweep]
    exact merge_specs (box_split A v vs) closed_box (ih A) (ih (put A v))

theorem exhaustive_spec {vs : List V} (cover : ∀ v, v ∈ vs) (E : Edges V) (hst : s ≠ t) :
    Spec E (Cut s t) (exhaustive vs E s t) := by
  unfold exhaustive
  have he : Cut s t = Box (fun v ↦ decide (v = s))
      (vs.filter fun v ↦ decide (v ≠ s ∧ v ≠ t)) := by
    funext S
    apply propext
    simp only [Box, Cut, Sub, List.mem_filter, cover, true_and, decide_eq_true_eq]
    grind
  rw [he]
  exact sweep_spec E _ _

end CutUpdate
