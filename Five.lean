import Rooted
import EdgeLimit

/-!
For five labelled vertices, old value two and fresh nonincident xy, just
three degrees suffice to decide a gain. The reduction to 9 Boolean edges
and 8 source sides is proved before applying a finite kernel computation.
-/
namespace CutUpdate.Hu

open SimpleGraph

namespace Five

private def charge (edge a b : Bool) : ℕ := if edge then (a != b).toNat else 0

/-- Edge order st,sx,sy,sz,tx,ty,tz,xz,yz. The missing edge is xy. -/
private def bill (a b c d e f g h i S T X Y Z : Bool) : ℕ :=
  charge a S T + (charge b S X + (charge c S Y + (charge d S Z +
  (charge e T X + (charge f T Y + (charge g T Z + (charge h X Z + charge i Y Z)))))))

private def AllCuts (r : ℕ) (B : Bool → Bool → Bool → Bool → Bool → ℕ) : Prop :=
  ∀ x y z : Bool, r ≤ B true false x y z

private def Gain (B : Bool → Bool → Bool → Bool → Bool → ℕ) : Prop :=
  ∀ x y z : Bool, 3 ≤ B true false x y z + (x != y).toNat

private def Signs (B : Bool → Bool → Bool → Bool → Bool → ℕ) : Prop :=
  3 ≤ B true false false false false ∧ 3 ≤ B false true false false false ∧
  2 ≤ B false false false false true

set_option maxHeartbeats 6000000 in
private theorem cube : ∀ a b c d e f g h i : Bool,
    let B := bill a b c d e f g h i
    AllCuts 2 B → ¬AllCuts 3 B → (Gain B ↔ Signs B) := by
  unfold AllCuts Gain Signs
  decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] {s t x y z : V}

private def pairs (s t x y z : V) : Edges V :=
  [(s,t),(s,x),(s,y),(s,z),(t,x),(t,y),(t,z),(x,z),(y,z)]

private structure Labels (s t x y z : V) : Prop where
  four : Four s t x y
  fifth : z ≠ s ∧ z ≠ t ∧ z ≠ x ∧ z ≠ y
  cover : ∀ v, v = s ∨ v = t ∨ v = x ∨ v = y ∨ v = z

private theorem fifth (n : Fintype.card V = 5) (d : Four s t x y) :
    ∃ z, Labels s t x y z := by
  have hd := d
  obtain ⟨a,b,c,e,f,g⟩ := d
  let L : Finset V := {s,t,x,y}
  have hL : L.card = 4 := by simp [L,a,b,c,e,f,g]
  have hc : (Finset.univ \ L).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hL,n]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  have h (v : V) : v ∉ L ↔ v = z := by
    have hh := Finset.ext_iff.mp hz v
    simpa using hh
  refine ⟨z,hd,?_,?_⟩
  · have hh := (h z).mpr rfl
    simpa [L] using hh
  · intro v
    by_cases hv : v ∈ L
    · simp [L] at hv
      tauto
    exact Or.inr (Or.inr (Or.inr (Or.inr ((h v).mp hv))))

private def selected (G : SimpleGraph V) [DecidableRel G.Adj] (s t x y z : V) : Edges V :=
  (pairs s t x y z).filter (fun p ↦ decide (G.Adj p.1 p.2))

omit [Fintype V] [DecidableEq V] in
private theorem to_graph (G : SimpleGraph V) [DecidableRel G.Adj] (l : Labels s t x y z)
    (miss : ¬G.Adj x y) :
    Unique (selected G s t x y z) ∧ graph (selected G s t x y z) = G := by
  obtain ⟨a,b,c,d,e,f⟩ := l.four
  obtain ⟨p,q,r,w⟩ := l.fifth
  constructor
  · have hu : Unique (pairs s t x y z) := by
      simp [Unique,pairs,und,a,b,c,d,e,f,q,r,w,Ne.symm a,Ne.symm b,Ne.symm c,
        Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm p,Ne.symm q,Ne.symm r,Ne.symm w]
    exact List.Nodup.sublist ((List.filter_sublist (p := fun v : V × V ↦
       decide (G.Adj v.1 v.2)) (l := pairs s t x y z)).map und) hu
  · ext u v
    rw [graph_adj]
    simp only [selected,List.mem_map,List.mem_filter,decide_eq_true_eq,und,Sym2.eq_iff]
    constructor
    · rintro ⟨⟨⟨u',v'⟩,⟨_,hadj⟩,eq⟩,_⟩
      rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hadj
      have ne := hadj.ne
      have mn : ¬ G.Adj y x := fun hy ↦ miss hy.symm
      suffices h : (u,v) ∈ pairs s t x y z ∨ (v,u) ∈ pairs s t x y z by
        rcases h with h | h
        · exact ⟨⟨(u,v),⟨h,hadj⟩,Or.inl ⟨rfl,rfl⟩⟩,ne⟩
        · exact ⟨⟨(v,u),⟨h,hadj.symm⟩,Or.inr ⟨rfl,rfl⟩⟩,ne⟩
      have h₁ := l.cover u
      have h₂ := l.cover v
      simp only [pairs,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false]
      grind

private def putBits {V : Type} [DecidableEq V] (s t x y : V) (X Y Z : Bool) : Side V :=
  fun v ↦ if v = s then true else if v = t then false else
    if v = x then X else if v = y then Y else Z

omit [Fintype V] in
private theorem realize (l : Labels s t x y z) (X Y Z : Bool) :
    let A := putBits s t x y X Y Z
    Cut s t A ∧ A x = X ∧ A y = Y ∧ A z = Z := by
  obtain ⟨a,b,c,d,e,f⟩ := l.four
  obtain ⟨p,q,r,w⟩ := l.fifth
  simp [Cut,putBits,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f,p,q,r,w]

omit [Fintype V] in
private theorem at_level (l : Labels s t x y z) (E : Edges V) (hu : Unique E)
    (B : Bool → Bool → Bool → Bool → Bool → ℕ)
    (formula : ∀ A, cost E A = B (A s) (A t) (A x) (A y) (A z)) (r : ℕ) :
    (graph E).IsEdgeReachable r s t ↔ AllCuts r B := by
  rw [edgeReachable_iff hu]
  constructor
  · intro h X Y Z
    obtain ⟨sep,hx,hy,hz⟩ := realize l X Y Z
    have hh := h _ sep
    rwa [formula,sep.1,sep.2,hx,hy,hz] at hh
  · intro h A cut
    rw [formula,cut.1,cut.2]
    exact h _ _ _

omit [Fintype V] [DecidableEq V] in
private theorem next (p : V × V → Bool) (a b : V) (E : Edges V) (A : Side V) :
    cost (((a,b)::E).filter p) A = charge (p (a,b)) (A a) (A b) + cost (E.filter p) A := by
  cases h : p (a,b) <;> simp [h,charge,cost_cons,crosses,Nat.add_comm]

/-- On five vertices, d(s) and d(t) must be at least three. Under this
condition, the only other test is d(z) ≥ 2 for the unique unused vertex. -/
private theorem criterion (l : Labels s t x y z) (G : SimpleGraph V)
    (hf : ¬G.Adj x y) (base : Exact G s t 2) :
    (G ⊔ edge x y).IsEdgeReachable 3 s t ↔ 3 ≤ deg G s ∧ 3 ≤ deg G t ∧ 2 ≤ deg G z := by
  classical
  let E := selected G s t x y z
  let B := bill (decide (G.Adj s t)) (decide (G.Adj s x)) (decide (G.Adj s y))
    (decide (G.Adj s z)) (decide (G.Adj t x)) (decide (G.Adj t y))
    (decide (G.Adj t z)) (decide (G.Adj x z)) (decide (G.Adj y z))
  obtain ⟨hu,he⟩ := to_graph G l hf
  change graph E = G at he
  have formula (A : Side V) : cost E A = B (A s) (A t) (A x) (A y) (A z) := by
    simp only [E,selected,pairs,next,List.filter_nil,B,bill]
    simp [cost]
  have old := at_level l E hu B formula
  rw [← he] at base
  have eq : Gain B ↔ Signs B := cube _ _ _ _ _ _ _ _ _ ((old 2).mp base.1)
    (fun h ↦ base.2 ((old 3).mpr h))
  have hg : (G ⊔ edge x y).IsEdgeReachable 3 s t ↔ Gain B := by
    have ha : ¬(graph E).Adj x y := by simpa [he] using hf
    rw [← he, ← graph_cons]
    exact at_level l _ (fresh_unique hu l.four.2.1 ha) (fun S T X Y Z ↦ B S T X Y Z +
      (X != Y).toNat) (by intro A; rw [cost_cons,formula]; rfl) 3
  have degree (v : V) : deg G v = cost E (point v) := by
    rw [← he]
    exact (point_degree hu v).symm
  obtain ⟨a,b,c,d,e,f⟩ := l.four
  obtain ⟨p,q,r,w⟩ := l.fifth
  rw [hg,eq,degree,degree,degree,formula,formula,formula]
  simp [Signs,point,a,Ne.symm a,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f,
    p,q,Ne.symm p,Ne.symm q,Ne.symm r,Ne.symm w]

theorem five_rule (n : Fintype.card V = 5) (d : Four s t x y)
    (outside : z ≠ s ∧ z ≠ t ∧ z ≠ x ∧ z ≠ y) (G : SimpleGraph V)
    (hf : ¬G.Adj x y) (base : Exact G s t 2) :
    (G ⊔ edge x y).IsEdgeReachable 3 s t ↔ 3 ≤ deg G s ∧ 3 ≤ deg G t ∧ 2 ≤ deg G z := by
  obtain ⟨v,l⟩ := fifth n d
  have hv : z = v := by
    have hh := l.cover z
    tauto
  subst z
  exact criterion l G hf base

theorem lower_two {G H : SimpleGraph V} (d : Four s t x y)
    (absent : ¬G.Adj x y ∧ ¬H.Adj x y) (old : Exact G s t 2 ∧ Exact H s t 2)
    (degrees : ∀ v, deg G v = deg H v)
    (gain : (G ⊔ edge x y).IsEdgeReachable 3 s t)
    (flat : ¬(H ⊔ edge x y).IsEdgeReachable 3 s t) : 6 ≤ Fintype.card V := by
  have low : 5 ≤ Fintype.card V :=
    order_bound d.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 old.1.2 gain
  by_contra! h
  obtain ⟨z,l⟩ := fifth (by omega) d
  have need := (criterion l G absent.1 old.1).mp gain
  rw [degrees, degrees, degrees] at need
  exact flat ((criterion l H absent.2 old.2).mpr need)

end Five

end CutUpdate.Hu
