import Tree
import Bridge
import Five
import Seeds

/-!
Sharp size even with identical labelled degrees and a shared rooted
minimal cut tree. The lower bounds need no tree hypothesis.
-/
namespace CutUpdate.Hu
open SimpleGraph

def leastOrder (k : ℕ) := if k = 2 then 6 else k + 3

def degreeFloor (k : ℕ) := if 4 ≤ k then 2 else 1

/-- A joint instance with every cut-table entry equal and an identical
weighted double star, down to its branches and nearest root-facing sides. -/
theorem witnesses (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Star V)
      (x y : V) (G H : SimpleGraph V),
      Fintype.card V = leastOrder k ∧ D.k = k ∧ Separation D x y G H (degreeFloor k) := by
  by_cases k2 : k = 2
  · subst k
    exact ⟨Fin 6,inferInstance,inferInstance,two.D,two.x,two.y,graph two.E,graph two.F,
      Fintype.card_fin 6,rfl,two.sound seed_two⟩
  by_cases k3 : k = 3
  · subst k
    exact ⟨Fin 6,inferInstance,inferInstance,three.D,three.x,three.y,graph three.E,graph three.F,
      Fintype.card_fin 6,rfl,three.sound seed_three⟩
  have large : 4 ≤ k := by omega
  let C := four.grow (k-4)
  refine ⟨Fin 7 ⊕ Fin (k-4),inferInstance,inferInstance,C.D,C.x,C.y,graph C.E,graph C.F,?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,leastOrder,if_neg k2]
    omega
  · change 4 + (k-4) = k
    omega
  · rw [degreeFloor,if_pos large]
    exact family (k-4)

theorem lower {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {s t x y : V} {k : ℕ} (d : Four s t x y)
    (fresh : ¬G.Adj x y ∧ ¬H.Adj x y)
    (degree : ∀ v, deg G v = deg H v)
    (old : Exact G s t k ∧ Exact H s t k)
    (gain : (G ⊔ edge x y).IsEdgeReachable (k+1) s t)
    (flat : ¬(H ⊔ edge x y).IsEdgeReachable (k+1) s t) :
    leastOrder k ≤ Fintype.card V := by
  unfold leastOrder
  split
  · next hk =>
      subst k
      exact Five.lower_two d fresh old degree gain flat
  · exact order_bound d.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 old.1.2 gain

/-- Order j admits a pair with all the extra structure. -/
def Admits (k j : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Star V)
    (x y : V) (G H : SimpleGraph V),
    Fintype.card V = j ∧ D.k = k ∧ Separation D x y G H (degreeFloor k)

theorem sharp (k : ℕ) (hk : 2 ≤ k) :
    Admits k (if k = 2 then 6 else k+3) ∧
    ∀ j, Admits k j → (if k = 2 then 6 else k+3) ≤ j := by
  refine ⟨witnesses k hk, ?_⟩
  rintro j ⟨V,fin,de,D,x,y,G,H,rfl,rfl,h⟩
  exact lower h.distinct h.fresh (fun v ↦ (h.degrees v).1) h.old h.gain.1 h.flat.2

/-- No prescribed tree shape in the lower bound. In fact, for the bridge
level even a common minimizing partition for each pair rules out ambiguity. -/
def Ambiguous (k j : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V) (s t x y : V),
    Fintype.card V = j ∧ Four s t x y ∧ ¬G.Adj x y ∧ ¬H.Adj x y ∧
    (∀ v, deg G v = deg H v) ∧ Shared G H ∧
    Exact G s t k ∧ Exact H s t k ∧
    (G ⊔ edge x y).IsEdgeReachable (k+1) s t ∧ ¬(H ⊔ edge x y).IsEdgeReachable (k+1) s t

theorem classification (k : ℕ) :
    (k = 1 → ∀ j, ¬Ambiguous k j) ∧
    (2 ≤ k → Ambiguous k (leastOrder k) ∧ ∀ j, Ambiguous k j → leastOrder k ≤ j) := by
  constructor
  · rintro rfl j ⟨V,fin,G,H,s,t,x,y,_,d,fg,fh,_,p,_,_,gain,flat⟩
    exact flat ((p.level_two s t x y d.2.1 fg fh).mp gain)
  · intro h
    obtain ⟨V,fin,de,D,x,y,G,H,card,eq,r⟩ := witnesses k h
    constructor
    · subst k
      exact ⟨V,fin,G,H,D.s,D.t,x,y,card,r.distinct,r.fresh.1,r.fresh.2,
        fun v ↦ (r.degrees v).1,Star.shared r.common.1 r.common.2,r.old.1,r.old.2,
        r.gain.1,r.flat.2⟩
    · rintro j ⟨W,fw,J,K,a,b,u,v,rfl,dis,nj,nk,degEq,_,oldJ,oldK,gain,flat⟩
      classical
      exact lower dis ⟨nj,nk⟩ degEq ⟨oldJ,oldK⟩ gain flat


/-- Both graphs have one identical weighted tree in the simple-graph
sense. The shared branches are the actual deletion components. -/
theorem common_tree (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Star V)
      (x y : V) (G H : SimpleGraph V),
      Fintype.card V = leastOrder k ∧ D.k = k ∧ Separation D x y G H (degreeFloor k) ∧
      D.tree.IsTree ∧ D.EdgeProperty G ∧ D.EdgeProperty H ∧
      (∀ z, z ≠ D.s → D.component z (D.parent z) = asSet (D.branch z)) := by
  obtain ⟨W,fw,de,D,x,y,G,H,card,eq,sep⟩ := witnesses k hk
  have shape := sep.common.1.shape
  exact ⟨W,fw,de,D,x,y,G,H,card,eq,sep,D.isTree shape,D.edge_property sep.common.1,
    D.edge_property sep.common.2,fun _ hz ↦ (D.fundamental shape hz).1⟩

end CutUpdate.Hu
