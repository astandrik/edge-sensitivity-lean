import Cuts

/-!
A concrete rooted weighted tree of depth at most two. The central edge joins
s and t. Other vertices attach to their hub, chosen by the side right.
An edge is named by its child. Its weight is w child, with w s = w t = k.
The minimum edge weight between distinct u and v is min (w u) (w v).
All statements about the represented graph use mathlib's deletion predicate.
-/

namespace CutUpdate.Hu

open SimpleGraph

variable {V : Type}

def point [DecidableEq V] (v : V) : Side V := fun z ↦ decide (z = v)

def asSet (A : Side V) : Set V := {v | A v = true}

theorem point_degree [DecidableEq V] [Fintype V] {E : Edges V}
    (hu : Unique E) (v : V) [Fintype ((graph E).neighborSet v)] :
    cost E (point v) = (graph E).degree v := by
  have he : cutSet (graph E) {v} = (graph E).incidenceSet v := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [mem_cutSet, mk'_mem_incidenceSet_iff]
      refine and_congr_right (fun hab ↦ ?_)
      have hn := hab.ne
      simp only [splitBy, Set.mem_singleton_iff]
      grind
  have eq := capacity_eq (A := {v}) (S := point v) hu (by simp [point])
  rw [he, ← Set.coe_fintypeCard, card_incidenceSet_eq_degree, ENat.natCast_inj] at eq
  exact eq.symm

structure Star (V : Type) where
  s : V
  t : V
  k : ℕ
  right : Side V
  w : V → ℕ

variable [DecidableEq V]

namespace Star

variable (D : Star V)

def parent (v : V) := if v ≠ D.t ∧ D.right v = true then D.t else D.s

def branch (v : V) : Side V := if v = D.t then D.right else point v

def separates (z u v : V) : Prop := z ≠ D.s ∧ D.branch z u ≠ D.branch z v

structure Shape : Prop where
  st : D.s ≠ D.t
  left : D.right D.s = false
  right_t : D.right D.t = true
  ws : D.w D.s = D.k
  wt : D.w D.t = D.k
  bounds : ∀ z, 0 < D.w z ∧ D.w z ≤ D.k

/-- Parent links really form a rooted tree. The named fundamental split
is exactly the subtree of each non-root child. -/
theorem shape_paths (h : D.Shape) (v : V) :
    D.parent D.s = D.s ∧ D.parent (D.parent v) = D.s ∧
    ∀ z, z ≠ D.s → (D.branch z v = true ↔ v = z ∨ D.parent v = z) := by
  have hl := h.left
  have hr := h.right_t
  have hn := h.st
  have pr : D.parent D.s = D.s := by simp [parent,hl]
  refine ⟨pr, ?_, ?_⟩
  · have step : D.parent v = D.s ∨ D.parent v = D.t := by unfold parent; split <;> simp
    rcases step with a | b
    · exact (congrArg D.parent a).trans pr
    · rw [b]; simp [parent]
  · intro z hz
    unfold branch parent point
    split_ifs <;> (try simp only [decide_eq_true_eq]) <;> grind

/-- All path-edge weights dominate the stated value, and one attains it. -/
theorem bottleneck (h : D.Shape) {u v : V} (hne : u ≠ v) :
    (∀ z, D.separates z u v → min (D.w u) (D.w v) ≤ D.w z) ∧
    ∃ z, D.separates z u v ∧ D.w z = min (D.w u) (D.w v) := by
  have hu := (h.bounds u).2
  have hv := (h.bounds v).2
  have ws := h.ws
  have wt := h.wt
  constructor
  · rintro z ⟨_, hz⟩
    by_cases ht : z = D.t
    · rw [ht,wt]; omega
    simp [branch,ht,point] at hz
    by_cases h₁ : u = z
    · rw [← h₁]; exact min_le_left _ _
    have h₂ : v = z := by by_contra hn; simp [h₁,hn] at hz
    rw [← h₂]; exact min_le_right _ _
  · by_cases a : u ≠ D.s ∧ u ≠ D.t ∧ D.w u ≤ D.w v
    · exact ⟨u, ⟨a.1, by simp [branch,a.2.1,point,hne.symm]⟩, (min_eq_left a.2.2).symm⟩
    by_cases b : v ≠ D.s ∧ v ≠ D.t
    · have hle : D.w v ≤ D.w u := by
        by_cases f : u = D.s
        · rw [f,ws]; exact hv
        by_cases g : u = D.t
        · rw [g,wt]; exact hv
        exact le_of_not_ge (fun q ↦ a ⟨f,g,q⟩)
      exact ⟨v, ⟨b.1, by simp [branch,b.2,point,hne]⟩, (min_eq_right hle).symm⟩
    have hh : v = D.s ∨ v = D.t := by grind
    have hw : D.w v = D.k := hh.elim (fun f ↦ by rw [f,ws]) (fun f ↦ by rw [f,wt])
    have uu : u = D.s ∨ u = D.t := by grind
    refine ⟨D.t, ⟨h.st.symm, ?_⟩, ?_⟩ <;>
      rcases hh with rfl | rfl <;> rcases uu with rfl | rfl <;>
      simp_all [branch,h.left,h.right_t]

/-- Every tree-edge split is realized in the graph and every ordered
pair has exactly the path bottleneck as its deletion threshold.
For every non-root vertex its branch is the least minimum side facing the
root. The branch edge is a lightest edge closest to the vertex. -/
structure Represents (G : SimpleGraph V) : Prop where
  shape : D.Shape
  table : ∀ a b r, G.IsEdgeReachable r a b ↔ a = b ∨ r ≤ min (D.w a) (D.w b)
  edges : ∀ z, z ≠ D.s →
    Cut z (D.parent z) (D.branch z) ∧ Cut z D.s (D.branch z) ∧
    (cutSet G (asSet (D.branch z))).encard = D.w z
  nearest : ∀ z, z ≠ D.s → ∀ A : Set V, z ∈ A → D.s ∉ A →
    (cutSet G A).encard = D.w z → asSet (D.branch z) ⊆ A

/-- Expanded path guarantee, including ties. -/
theorem query_path {G : SimpleGraph V} (rep : D.Represents G) {u v : V} (hne : u ≠ v) :
    (∃ z, D.separates z u v) ∧
    ∀ z, D.separates z u v → (∀ a, D.separates a u v → D.w z ≤ D.w a) →
      (cutSet G (asSet (D.branch z))).encard = D.w z ∧
      ∀ r, G.IsEdgeReachable r u v ↔ r ≤ D.w z := by
  obtain ⟨low,a,ha,he⟩ := D.bottleneck rep.shape hne
  refine ⟨⟨a,ha⟩, ?_⟩
  intro z hz hmin
  have eq := le_antisymm ((hmin a ha).trans_eq he) (low z hz)
  exact ⟨(rep.edges z hz.1).2.2, fun r ↦ by rw [rep.table,eq]; simp [hne]⟩


/-- Only need cut lower bounds facing the root. -/
structure Cert (E : Edges V) : Prop where
  shape : D.Shape
  simple : Unique E
  leaves : ∀ z, z ≠ D.s → z ≠ D.t → cost E (point z) = D.w z
  middle : cost E D.right = D.k
  guard : ∀ A : Side V, ∀ z, A z ≠ A D.s → D.w z ≤ cost E A
  forced : ∀ A : Side V, A D.t ≠ A D.s → cost E A = D.k →
    ∀ z, D.right z = true → A z = A D.t

theorem certify {E : Edges V} (c : D.Cert E) : D.Represents (graph E) := by
  have h := c.shape
  have cuts (z : V) (hz : z ≠ D.s) :
      Cut z (D.parent z) (D.branch z) ∧ Cut z D.s (D.branch z) ∧
      (cutSet (graph E) (asSet (D.branch z))).encard = D.w z := by
    have link : ∀ v, v ∈ asSet (D.branch z) ↔ D.branch z v = true := fun _ ↦ Iff.rfl
    rw [capacity_eq c.simple link, ENat.natCast_inj]
    by_cases he : z = D.t
    · subst z
      simp [Cut,parent,branch,h.left,h.right_t,c.middle,h.wt]
    · have hp : D.parent z ≠ z := by unfold parent; split <;> grind
      simp [Cut,branch,he,point,hp,Ne.symm hz,c.leaves z hz he]
  refine ⟨h, ?_, cuts, ?_⟩
  · intro a b r
    by_cases hab : a = b
    · subst a; simp
    rw [or_iff_right hab]
    constructor
    · intro reach
      obtain ⟨z,⟨hz,hs⟩,he⟩ := (D.bottleneck h hab).2
      have hh := (cuts z hz).2.2
      have hn : (r : ℕ∞) ≤ (cutSet (graph E) (asSet (D.branch z))).encard := by
        cases u : D.branch z a <;> cases v : D.branch z b
        · exact (hs (u.trans v.symm)).elim
        · exact (cut_characterization _ _ _ _).mp reach.symm _ v (by simp [asSet,u])
        · exact (cut_characterization _ _ _ _).mp reach _ u (by simp [asSet,v])
        · exact (hs (u.trans v.symm)).elim
      rwa [hh,he,ENat.natCast_le_natCast] at hn
    · intro hle
      rw [edgeReachable_iff c.simple]
      intro A hcut
      have h₁ := hcut.1
      have h₂ := hcut.2
      by_cases ha : A a ≠ A D.s
      · exact hle.trans ((min_le_left _ _).trans (c.guard A a ha))
      exact hle.trans ((min_le_right _ _).trans (c.guard A b (by grind)))
  · intro z hz A ha hb he v hv
    by_cases ht : z = D.t
    · subst z
      classical
      let S : Side V := fun w ↦ decide (w ∈ A)
      have link : ∀ w, w ∈ A ↔ S w = true := by simp [S]
      rw [capacity_eq c.simple link, ENat.natCast_inj,h.wt] at he
      have ht' := (link D.t).mp ha
      have rhs : D.right v = true := by simpa [asSet,branch] using hv
      have hsv : S D.s = false := by simp [S,hb]
      exact (link v).mpr ((c.forced S (by simp [ht',hsv]) he v rhs).trans ht')
    · have heq : v = z := by simpa [asSet,branch,ht,point] using hv
      exact heq.symm ▸ ha

end Star

structure Data (V : Type) where
  D : Star V
  x : V
  y : V
  E : Edges V
  F : Edges V

def Four (s t x y : V) : Prop :=
  s ≠ t ∧ x ≠ y ∧ s ≠ x ∧ s ≠ y ∧ t ≠ x ∧ t ≠ y

def Exact (G : SimpleGraph V) (s t : V) (k : ℕ) : Prop :=
  G.IsEdgeReachable k s t ∧ ¬G.IsEdgeReachable (k+1) s t

noncomputable def deg [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact G.degree v

/-- Two labelled inputs. The identity map preserves all degrees and all thresholds.
The very same rooted weighted tree certifies both inputs. -/
structure Separation [Fintype V] (D : Star V) (x y : V) (G H : SimpleGraph V) (d : ℕ) : Prop where
  distinct : Four D.s D.t x y
  fresh : ¬G.Adj x y ∧ ¬H.Adj x y
  degrees : ∀ v, deg G v = deg H v ∧ d ≤ deg G v
  common : D.Represents G ∧ D.Represents H
  same : ∀ a b r, G.IsEdgeReachable r a b ↔ H.IsEdgeReachable r a b
  old : Exact G D.s D.t D.k ∧ Exact H D.s D.t D.k
  gain : Exact (G ⊔ edge x y) D.s D.t (D.k+1)
  flat : Exact (H ⊔ edge x y) D.s D.t D.k

namespace Data
variable (C : Data V)

structure Ready (d : ℕ) : Prop where
  first : C.D.Cert C.E
  second : C.D.Cert C.F
  distinct : Four C.D.s C.D.t C.x C.y
  missing : ¬(graph C.E).Adj C.x C.y ∧ ¬(graph C.F).Adj C.x C.y
  degree : ∀ v, cost C.E (point v) = cost C.F (point v) ∧ d ≤ cost C.E (point v)
  hit : ∀ A, Cut C.D.s C.D.t A → cost C.E A = C.D.k → A C.x ≠ A C.y
  miss : ∃ A, Cut C.D.s C.D.t A ∧ cost C.F A = C.D.k ∧ A C.x = A C.y

theorem sound [Fintype V] {d : ℕ} (h : C.Ready d) :
    Separation C.D C.x C.y (graph C.E) (graph C.F) d := by
  classical
  have g := C.D.certify h.first
  have f := C.D.certify h.second
  have nc := h.distinct.2.1
  have old {G : SimpleGraph V} (r : C.D.Represents G) : Exact G C.D.s C.D.t C.D.k := by
    simp [Exact,r.table,r.shape.st,r.shape.ws,r.shape.wt]
  refine ⟨h.distinct, h.missing, ?_, ⟨g,f⟩,
    fun a b r ↦ (g.table a b r).trans (f.table a b r).symm, ⟨old g,old f⟩, ?_, ?_⟩
  · intro v
    unfold deg
    rw [← point_degree h.first.simple, ← point_degree h.second.simple]
    exact h.degree v
  · constructor
    · exact (threshold h.first.simple _ _ _ _ nc h.missing.1 _).mpr ⟨(old g).1,h.hit⟩
    · intro hy
      exact (old g).2 ((threshold h.first.simple _ _ _ _ nc h.missing.1 _).mp hy).1
  · refine ⟨(old f).1.mono le_sup_left, ?_⟩
    intro hy
    obtain ⟨A,sep,opt,he⟩ := h.miss
    exact ((threshold h.second.simple _ _ _ _ nc h.missing.2 _).mp hy).2 A sep opt he

end Data

end CutUpdate.Hu
