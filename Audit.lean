import Hierarchy
import Controls
import Twins

/-! Literal types for the theorems used by the paper and the native executable. -/

open CutUpdate SimpleGraph

section General

variable {V : Type*}

example (G : SimpleGraph V) (s t : V) (k : ℕ) :
    G.IsEdgeReachable k s t ↔
    ∀ A : Set V, s ∈ A → t ∉ A → (k : ℕ∞) ≤ (cutSet G A).encard :=
  cut_characterization G s t k

example (G : SimpleGraph V) (s t x y : V) (hne : x ≠ y) (hf : ¬G.Adj x y) (k : ℕ) :
    (G ⊔ edge x y).IsEdgeReachable (k+1) s t ↔
    G.IsEdgeReachable k s t ∧
      ∀ A : Set V, s ∈ A → t ∉ A → (cutSet G A).encard = k → ¬(x ∈ A ↔ y ∈ A) :=
  insert_threshold G s t x y hne hf k

example (G : SimpleGraph V) (s t x y : V) (hne : x ≠ y) (hf : ¬G.Adj x y)
    (k : ℕ) (h : G.IsEdgeReachable (k+1) s t ∨
      (G.IsEdgeReachable (k+1) s x ∧ G.IsEdgeReachable (k+1) y t) ∨
      (G.IsEdgeReachable (k+1) s y ∧ G.IsEdgeReachable (k+1) x t)) :
    (G ⊔ edge x y).IsEdgeReachable (k+1) s t ↔ G.IsEdgeReachable k s t :=
  positive_iff G s t x y hne hf k h

example [Fintype V] {G : SimpleGraph V} {s t x y : V} {k : ℕ}
    (hst : s ≠ t) (hsx : s ≠ x) (hsy : s ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (old : ¬G.IsEdgeReachable (k+1) s t)
    (gain : (G ⊔ edge x y).IsEdgeReachable (k+1) s t) : k+3 ≤ Fintype.card V :=
  order_bound hst hsx hsy htx hty old gain

end General

section Sharp

open CutUpdate.Twins CutUpdate.Twins.Vertex

example (n : ℕ) : Fintype.card (Vertex n) = n + 4 := Twins.order n

example (n : ℕ) (b : Bool) : ¬ (network n b).Adj x y := Twins.fresh n b

example (n : ℕ) (a b : Vertex n) (r : ℕ) :
    (network n true).IsEdgeReachable r a b ↔ (network n false).IsEdgeReachable r a b :=
  same_table n a b r

example (n : ℕ) (b : Bool) :
    (network n b ⊔ edge x y).IsEdgeReachable (n+2) s t ↔ b = true :=
  after_iff n b

example (k : ℕ) (hk : k ≥ 1) :
    ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V) (s t x y : V),
      Fintype.card V = k + 3 ∧ s ≠ t ∧ x ≠ y ∧
      s ≠ x ∧ s ≠ y ∧ t ≠ x ∧ t ≠ y ∧ ¬G.Adj x y ∧ ¬H.Adj x y ∧
      (∀ a b r, G.IsEdgeReachable r a b ↔ H.IsEdgeReachable r a b) ∧
      G.IsEdgeReachable k s t ∧ ¬G.IsEdgeReachable (k+1) s t ∧
      ¬endpointRule G (k+1) s t x y ∧
      (G ⊔ edge x y).IsEdgeReachable (k+1) s t ∧
      ¬(H ⊔ edge x y).IsEdgeReachable (k+1) s t :=
  Twins.sharp k hk

end Sharp

section Lists

variable {V : Type} {E : Edges V} {s t x y : V} {a : Profile V}

example (hu : Unique E) (k : ℕ) :
    (graph E).IsEdgeReachable k s t ↔ ∀ S : Side V, Cut s t S → k ≤ cost E S :=
  edgeReachable_iff hu s t k

example (E : Edges V) (A B : Side V) :
    cost E (meetSide A B) + cost E (joinSide A B) ≤ cost E A + cost E B :=
  submodular E A B

example (ha : Spec E (Cut s t) a) :
    improves a x y = true ↔ ∀ S, Cut s t S → cost E S = a.value → S x ≠ S y :=
  ha.cross_iff x y

example (ha : Spec E (Cut s t) a) (hu : Unique E)
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ query a x y :=
  ha.query_iff hu hne hf k

variable [DecidableEq V] {vs : List V}

example (cover : ∀ v, v ∈ vs) (hst : s ≠ t) :
    Spec E (Cut s t) (exhaustive vs E s t) := exhaustive_spec cover E hst

variable [Fintype V]

example (cover : ∀ v, v ∈ vs) (w : Witness V) (h : accept vs E s t w = true) :
    Spec E (Cut s t) w.profile := accept_sound cover h

example (cover : ∀ v, v ∈ vs) (hst : s ≠ t) (w : Witness V) :
    Spec E (Cut s t) (prepare vs E s t w) := prepare_spec cover E hst w

example (cover : ∀ v, v ∈ vs) (hst : s ≠ t) (hu : Unique E) (w : Witness V) (k : ℕ) :
    (graph E).IsEdgeReachable k s t ↔ k ≤ checkedValue vs E s t w :=
  checkedValue_iff cover hst hu w k

end Lists

section Native

variable {n : ℕ} {E : Edges (Fin n)} {s t x y : Fin n} {a : Index n} {w : Witness (Fin n)}

example : fastAccept E s t w = accept (List.finRange n) E s t w := fastAccept_eq E s t w

example : fastValueOK E s t w = acceptValue (List.finRange n) E s t w := fastValueOK_eq E s t w

example (hst : s ≠ t) : Spec E (Cut s t) (checkedIndex E s t w).view :=
  checkedIndex_spec E hst w

example (hst : s ≠ t) : Spec E (Cut s t) (build E s t).view := build_spec E hst

example (hu : Unique E) (hst : s ≠ t) (k : ℕ) :
    (graph E).IsEdgeReachable k s t ↔ k ≤ (build E s t).value := build_value_iff hu hst k

example (hu : Unique E) (hst : s ≠ t) (hne : x ≠ y) (hf : ¬(graph E).Adj x y) :
    improves (build E s t).view x y = true ↔
      (graph E ⊔ edge x y).IsEdgeReachable ((build E s t).value + 1) s t :=
  build_improves_iff hu hst hne hf

example (hu : Unique E) (hst : s ≠ t) (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ (build E s t).ask x y :=
  query_correct hu hst hne hf k

example (hu : Unique E) (hst : s ≠ t) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ safeQuery E (build E s t).view x y :=
  safeQuery_correct hu hst x y k

example (hu : Unique E) (hst : s ≠ t) (k : ℕ) :
    (graph E).IsEdgeReachable k s t ↔ k ≤ fromScratch E s t := fromScratch_correct hu hst k

example (hu : Unique E) (hst : s ≠ t) (state : FlowState)
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ fromFlow state E s t x y :=
  fromFlow_correct hu hst state hne hf k

example (hu : Unique E) (hst : s ≠ t) (state : FlowState)
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) :
    (build E s t).ask x y = fromScratch ((x,y)::E) s t ∧
    (build E s t).ask x y = fromFlow state E s t x y :=
  methods_agree hu hst state hne hf

example (hu : Unique E) (h : verifyOnly E s t w = some a)
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ a.ask x y :=
  verifyOnly_correct hu h hne hf k

example (hu : Unique E) (hst : s ≠ t) (w : Witness (Fin n))
    (hne : x ≠ y) (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable k s t ↔ k ≤ (checkedIndex E s t w).ask x y :=
  arbitrary_query hu hst w hne hf k

end Native

section Examples

open CutUpdate.Controls

example : ¬naive (graph path) 1 2 0 3 ∧
    (graph path ⊔ edge 0 3).IsEdgeReachable 2 1 2 := false_negative

example : naive (graph ([] : Edges Node)) 0 1 0 1 ∧
    ¬(graph ([] : Edges Node) ⊔ edge 0 1).IsEdgeReachable 2 0 1 := false_positive

example : verifyOnly path 0 3 middle = none := by
  rw [verifyOnly, if_neg]
  decide +kernel

end Examples


section Tree

open CutUpdate.Hu

variable {V : Type} [DecidableEq V] (D : Hu.Star V) (G H : SimpleGraph V)

example [Fintype V] (E : Edges V) (hu : Unique E) (v : V)
    [Fintype ((graph E).neighborSet v)] :
    cost E (point v) = (graph E).degree v := point_degree hu v

example (h : D.Shape) (v : V) :
    D.parent D.s = D.s ∧ D.parent (D.parent v) = D.s ∧
    ∀ z, z ≠ D.s → (D.branch z v = true ↔ v = z ∨ D.parent v = z) :=
  D.shape_paths h v

example (h : D.Shape) (u v : V) (hne : u ≠ v) :
    (∀ z, D.separates z u v → min (D.w u) (D.w v) ≤ D.w z) ∧
    ∃ z, D.separates z u v ∧ D.w z = min (D.w u) (D.w v) :=
  D.bottleneck h hne

example (E : Edges V) (h : D.Cert E) : D.Represents (graph E) := D.certify h

example (h : D.Represents G) (u v : V) (hne : u ≠ v) :
    (∃ z, D.separates z u v) ∧
    ∀ z, D.separates z u v → (∀ a, D.separates a u v → D.w z ≤ D.w a) →
      (cutSet G (asSet (D.branch z))).encard = D.w z ∧
      ∀ r, G.IsEdgeReachable r u v ↔ r ≤ D.w z :=
  D.query_path h hne

example [Fintype V] (C : Data V) (d : ℕ) (h : C.Ready d) :
    Separation C.D C.x C.y (graph C.E) (graph C.F) d := C.sound h

example (C : Data V) (d n : ℕ) (h : C.Ready d) (hk : 2 ≤ C.D.k) (hd : d ≤ 2) :
    (C.grow n).Ready d := Data.grow_ready h hk hd

example : two.Ready 1 := seed_two
example : three.Ready 1 := seed_three
example : four.Ready 2 := seed_four

example (n : ℕ) :
    let C := four.grow n
    Separation C.D C.x C.y (graph C.E) (graph C.F) 2 := family n

variable (s t x y z : V)

example [Fintype V] (n : Fintype.card V = 5) (d : Four s t x y)
    (out : z ≠ s ∧ z ≠ t ∧ z ≠ x ∧ z ≠ y) (hf : ¬G.Adj x y) (old : Exact G s t 2) :
    (G ⊔ edge x y).IsEdgeReachable 3 s t ↔ 3 ≤ deg G s ∧ 3 ≤ deg G t ∧ 2 ≤ deg G z :=
  Five.five_rule n d out G hf old

example [Fintype V] (d : Four s t x y) (absent : ¬G.Adj x y ∧ ¬H.Adj x y)
    (old : Exact G s t 2 ∧ Exact H s t 2) (degrees : ∀ v, deg G v = deg H v)
    (gain : (G ⊔ edge x y).IsEdgeReachable 3 s t)
    (flat : ¬(H ⊔ edge x y).IsEdgeReachable 3 s t) : 6 ≤ Fintype.card V :=
  Five.lower_two d absent old degrees gain flat

example (g : D.Represents G) (h : D.Represents H) : Shared G H := Hu.Star.shared g h

example (p : Shared G H) (hne : x ≠ y) (fg : ¬G.Adj x y) (fh : ¬H.Adj x y) :
    (G ⊔ edge x y).IsEdgeReachable 2 s t ↔ (H ⊔ edge x y).IsEdgeReachable 2 s t :=
  p.level_two s t x y hne fg fh

example (k : ℕ) (hk : 2 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (S : Hu.Star W)
      (a b : W) (J K : SimpleGraph W),
      Fintype.card W = (if k = 2 then 6 else k+3) ∧ S.k = k ∧
      Separation S a b J K (if 4 ≤ k then 2 else 1) := witnesses k hk

example [Fintype V] (k : ℕ) (d : Four s t x y) (absent : ¬G.Adj x y ∧ ¬H.Adj x y)
    (degree : ∀ v, deg G v = deg H v)
    (old : Exact G s t k ∧ Exact H s t k)
    (gain : (G ⊔ edge x y).IsEdgeReachable (k+1) s t)
    (flat : ¬(H ⊔ edge x y).IsEdgeReachable (k+1) s t) :
    (if k = 2 then 6 else k+3) ≤ Fintype.card V :=
  Hu.lower d absent degree old gain flat

example (k : ℕ) (h : 2 ≤ k) :
    Admits k (if k = 2 then 6 else k+3) ∧
    ∀ j, Admits k j → (if k = 2 then 6 else k+3) ≤ j := Hu.sharp k h

example (k : ℕ) :
    (k = 1 → ∀ j, ¬Ambiguous k j) ∧
    (2 ≤ k → Ambiguous k (leastOrder k) ∧ ∀ j, Ambiguous k j → leastOrder k ≤ j) :=
  classification k

example : Numerical 1 5 := path_pair

example [Fintype V] (d : Four s t x y) (fresh : ¬G.Adj x y ∧ ¬H.Adj x y)
    (degrees : ∀ v, deg G v = deg H v) (old : Exact G s t 1 ∧ Exact H s t 1)
    (gain : (G ⊔ edge x y).IsEdgeReachable 2 s t)
    (flat : ¬(H ⊔ edge x y).IsEdgeReachable 2 s t) : 5 ≤ Fintype.card V :=
  lower_one d fresh degrees old gain flat

example (k : ℕ) (h : 1 ≤ k) : Smallest (Values k) (k+3) := values_order k h

example (k : ℕ) (h : 1 ≤ k) :
    Smallest (Numerical k) (if k = 1 then 5 else leastOrder k) := numerical_order k h

example (k : ℕ) (h : 1 ≤ k) :
    Smallest (Values k) (k+3) ∧
    Smallest (Numerical k) (if k = 1 then 5 else if k = 2 then 6 else k+3) ∧
    (k = 1 → ∀ j, ¬Ambiguous k j) ∧
    (2 ≤ k → Smallest (Ambiguous k) (if k = 2 then 6 else k+3) ∧
      Smallest (Admits k) (if k = 2 then 6 else k+3)) := hierarchy k h

example (h : D.Shape) : D.tree.IsTree := D.isTree h

example (h : D.Shape) (hz : z ≠ D.s) :
    D.component z (D.parent z) = asSet (D.branch z) ∧
    D.component (D.parent z) z = (asSet (D.branch z))ᶜ := D.fundamental h hz

example (h : D.Represents G) : ∀ a b, D.tree.Adj a b →
    a ∈ D.component a b ∧ b ∉ D.component a b ∧
    (cutSet G (D.component a b)).encard = min (D.w a) (D.w b) ∧
    ∀ r, G.IsEdgeReachable r a b ↔ r ≤ min (D.w a) (D.w b) := D.edge_property h

example (h : D.Represents G) (hz : z ≠ D.s) :
    let A := D.component z (D.parent z)
    z ∈ A ∧ D.s ∉ A ∧ (cutSet G A).encard = D.w z ∧
    G.IsEdgeReachable (D.w z) z D.s ∧
    ∀ B : Set V, z ∈ B → D.s ∉ B → (cutSet G B).encard = D.w z → A ⊆ B :=
  D.nearest_root h z hz

example (k : ℕ) (hk : 2 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (S : Hu.Star W)
      (a b : W) (J K : SimpleGraph W),
      Fintype.card W = (if k = 2 then 6 else k+3) ∧ S.k = k ∧
      Separation S a b J K (if 4 ≤ k then 2 else 1) ∧
      S.tree.IsTree ∧ S.EdgeProperty J ∧ S.EdgeProperty K ∧
      (∀ v, v ≠ S.s → S.component v (S.parent v) = asSet (S.branch v)) :=
  common_tree k hk

end Tree

#print axioms CutUpdate.Hu.point_degree
#print axioms CutUpdate.Hu.Star.shape_paths
#print axioms CutUpdate.Hu.Star.bottleneck
#print axioms CutUpdate.Hu.Star.certify
#print axioms CutUpdate.Hu.Star.query_path
#print axioms CutUpdate.Hu.Data.sound
#print axioms CutUpdate.Hu.Data.grow_ready
#print axioms CutUpdate.Hu.seed_two
#print axioms CutUpdate.Hu.seed_three
#print axioms CutUpdate.Hu.seed_four
#print axioms CutUpdate.Hu.family
#print axioms CutUpdate.Hu.Five.five_rule
#print axioms CutUpdate.Hu.Five.lower_two
#print axioms CutUpdate.Hu.Star.shared
#print axioms CutUpdate.Hu.Shared.level_two
#print axioms CutUpdate.Hu.witnesses
#print axioms CutUpdate.Hu.lower
#print axioms CutUpdate.Hu.sharp
#print axioms CutUpdate.Hu.classification
#print axioms CutUpdate.Hu.path_pair
#print axioms CutUpdate.Hu.lower_one
#print axioms CutUpdate.Hu.values_order
#print axioms CutUpdate.Hu.numerical_order
#print axioms CutUpdate.Hu.hierarchy
#print axioms CutUpdate.Hu.Star.isTree
#print axioms CutUpdate.Hu.Star.fundamental
#print axioms CutUpdate.Hu.Star.edge_property
#print axioms CutUpdate.Hu.Star.nearest_root
#print axioms CutUpdate.Hu.common_tree
#print axioms CutUpdate.cut_characterization
#print axioms CutUpdate.insert_threshold
#print axioms CutUpdate.positive_iff
#print axioms CutUpdate.order_bound
#print axioms CutUpdate.Twins.order
#print axioms CutUpdate.Twins.fresh
#print axioms CutUpdate.Twins.same_table
#print axioms CutUpdate.Twins.after_iff
#print axioms CutUpdate.Twins.sharp
#print axioms CutUpdate.edgeReachable_iff
#print axioms CutUpdate.submodular
#print axioms CutUpdate.Spec.cross_iff
#print axioms CutUpdate.Spec.query_iff
#print axioms CutUpdate.exhaustive_spec
#print axioms CutUpdate.accept_sound
#print axioms CutUpdate.prepare_spec
#print axioms CutUpdate.checkedValue_iff
#print axioms CutUpdate.fastAccept_eq
#print axioms CutUpdate.fastValueOK_eq
#print axioms CutUpdate.checkedIndex_spec
#print axioms CutUpdate.build_spec
#print axioms CutUpdate.build_value_iff
#print axioms CutUpdate.build_improves_iff
#print axioms CutUpdate.query_correct
#print axioms CutUpdate.safeQuery_correct
#print axioms CutUpdate.fromScratch_correct
#print axioms CutUpdate.fromFlow_correct
#print axioms CutUpdate.methods_agree
#print axioms CutUpdate.verifyOnly_correct
#print axioms CutUpdate.arbitrary_query
#print axioms CutUpdate.Controls.false_negative
#print axioms CutUpdate.Controls.false_positive

