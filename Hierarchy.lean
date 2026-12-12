import Sharp
import Profile
import Twins

/-! Separating the effects of adding the degrees and adding cut partitions. -/
namespace CutUpdate.Hu

open SimpleGraph

/-- All pairwise values and the labelled degrees, without partition data. -/
def Numerical (k j : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V) (s t x y : V),
    Fintype.card V = j ∧ Four s t x y ∧ ¬G.Adj x y ∧ ¬H.Adj x y ∧
    (∀ v, deg G v = deg H v) ∧ (∀ a b r, G.IsEdgeReachable r a b ↔ H.IsEdgeReachable r a b) ∧
    Exact G s t k ∧ Exact H s t k ∧
    (G ⊔ edge x y).IsEdgeReachable (k+1) s t ∧ ¬(H ⊔ edge x y).IsEdgeReachable (k+1) s t

private def p : Edges (Fin 5) := [(3,0),(0,1),(1,2),(2,4)]
private def q : Edges (Fin 5) := [(3,0),(0,2),(2,1),(1,4)]

private theorem tab {E : Edges (Fin 5)} (hu : Unique E)
    (test : ∀ a b : Fin 5, a ≠ b → (exhaustive (List.finRange 5) E a b).value = 1)
    (a b : Fin 5) (k : ℕ) :
    (graph E).IsEdgeReachable k a b ↔ a = b ∨ k ≤ 1 := by
  by_cases e : a = b
  · subst b; simp
  rw [(exhaustive_spec List.mem_finRange E e).value_iff hu,test a b e,or_iff_right e]

theorem path_pair : Numerical 1 5 := by
  classical
  have hp : Unique p := by unfold Unique; decide +kernel
  have hq : Unique q := by unfold Unique; decide +kernel
  have tp := tab hp (by decide +kernel)
  have tq := tab hq (by decide +kernel)
  have fp : ¬(graph p).Adj 2 3 := by rw [graph_adj]; decide +kernel
  have fq : ¬(graph q).Adj 2 3 := by rw [graph_adj]; decide +kernel
  have ne : (0 : Fin 5) ≠ 1 := by decide
  have nxy : (2 : Fin 5) ≠ 3 := by decide
  refine ⟨Fin 5,inferInstance,graph p,graph q,0,1,2,3,Fintype.card_fin 5,by unfold Four; decide,
    fp,fq,?_,fun a b r ↦ (tp a b r).trans (tq a b r).symm,?_,?_,?_,?_⟩
  · intro v
    unfold deg
    rw [← point_degree hp,← point_degree hq]
    exact (by decide +kernel : ∀ i, cost p (point i) = cost q (point i)) v
  · simp [Exact,tp,ne]
  · simp [Exact,tq,ne]
  · rw [← graph_cons, (exhaustive_spec List.mem_finRange _ ne).value_iff (fresh_unique hp nxy fp)]
    decide +kernel
  · rw [← graph_cons, (exhaustive_spec List.mem_finRange _ ne).value_iff (fresh_unique hq nxy fq)]
    decide +kernel

variable {V : Type} [Fintype V]

private theorem isolated_side (G : SimpleGraph V) (v : V) (A : Set V)
    (side : (∀ a, a ∈ A ↔ a = v) ∨ ∀ a, a ∈ A ↔ a ≠ v) :
    (cutSet G A).encard = deg G v := by
  classical
  have he : cutSet G A = G.incidenceSet v := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [mem_cutSet,mk'_mem_incidenceSet_iff]
      refine and_congr_right (fun hab ↦ ?_)
      have hn := hab.ne
      rcases side with h | h <;> rw [splitBy,h a,h b] <;> grind
  unfold deg
  rw [he,← Set.coe_fintypeCard,card_incidenceSet_eq_degree]

theorem lower_one {G H : SimpleGraph V} {s t x y : V} (d : Four s t x y)
    (fresh : ¬G.Adj x y ∧ ¬H.Adj x y) (degrees : ∀ v, deg G v = deg H v)
    (old : Exact G s t 1 ∧ Exact H s t 1)
    (gain : (G ⊔ edge x y).IsEdgeReachable 2 s t)
    (flat : ¬(H ⊔ edge x y).IsEdgeReachable 2 s t) : 5 ≤ Fintype.card V := by
  classical
  by_contra! h
  obtain ⟨a,b,c,e,f,g⟩ := d
  let L : Finset V := {s,t,x,y}
  have hL : L.card = 4 := by simp [L,a,b,c,e,f,g]
  have eq : L = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [hL,Finset.card_univ]; omega)
  have full (v : V) : v = s ∨ v = t ∨ v = x ∨ v = y := by
    have hh : v ∈ L := by rw [eq]; simp
    simpa [L] using hh
  apply flat
  refine (insert_threshold _ _ _ _ _ b fresh.2 1).mpr ⟨old.2.1,?_⟩
  intro A hs ht bound same
  have narrow : ∃ v, (∀ w, w ∈ A ↔ w = v) ∨ (∀ w, w ∈ A ↔ w ≠ v) := by
    by_cases hm : x ∈ A
    · have hmy := same.mp hm
      exact ⟨t,Or.inr (fun w ↦ by have cover := full w; grind)⟩
    · have hmy : y ∉ A := fun hy ↦ hm (same.mpr hy)
      exact ⟨s,Or.inl (fun w ↦ by have cover := full w; grind)⟩
  obtain ⟨v,hv⟩ := narrow
  apply ((insert_threshold _ _ _ _ _ b fresh.1 1).mp gain).2 A hs ht _ same
  rw [isolated_side G v A hv,degrees,← isolated_side H v A hv,bound]

def Values (k j : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V) (s t x y : V),
    Fintype.card V = j ∧ Four s t x y ∧ ¬G.Adj x y ∧ ¬H.Adj x y ∧
    (∀ a b r, G.IsEdgeReachable r a b ↔ H.IsEdgeReachable r a b) ∧
    Exact G s t k ∧ Exact H s t k ∧
    (G ⊔ edge x y).IsEdgeReachable (k+1) s t ∧ ¬(H ⊔ edge x y).IsEdgeReachable (k+1) s t

def Smallest (P : ℕ → Prop) (n : ℕ) : Prop := P n ∧ ∀ j, P j → n ≤ j

theorem values_order (k : ℕ) (hk : 1 ≤ k) : Smallest (Values k) (k+3) := by
  constructor
  · obtain ⟨W,fw,G,H,s,t,x,y,card,a,b,c,d,e,f,fg,fh,table,yes,no,_,gain,flat⟩ :=
      Twins.sharp k hk
    exact ⟨W,fw,G,H,s,t,x,y,card,⟨a,b,c,d,e,f⟩,fg,fh,table,⟨yes,no⟩,
      ⟨(table _ _ _).mp yes,fun h ↦ no ((table _ _ _).mpr h)⟩,gain,flat⟩
  · rintro j ⟨W,fw,G,H,s,t,x,y,rfl,⟨a,_,c,d,e,f⟩,_,_,_,old,_,gain,_⟩
    exact order_bound a c d e f old.2 gain

theorem numerical_order (k : ℕ) (hk : 1 ≤ k) :
    Smallest (Numerical k) (if k = 1 then 5 else leastOrder k) := by
  by_cases one : k = 1
  · subst k
    refine ⟨path_pair,?_⟩
    rintro j ⟨W,fw,G,H,s,t,x,y,rfl,d,fg,fh,degs,_,g,h,gain,flat⟩
    exact lower_one d ⟨fg,fh⟩ degs ⟨g,h⟩ gain flat
  · rw [if_neg one]
    constructor
    · obtain ⟨W,fw,G,H,s,t,x,y,card,d,fg,fh,degs,p,g,h,gain,flat⟩ :=
        ((classification k).2 (by omega)).1
      exact ⟨W,fw,G,H,s,t,x,y,card,d,fg,fh,degs,p.same,g,h,gain,flat⟩
    · rintro j ⟨W,fw,G,H,s,t,x,y,rfl,d,fg,fh,degs,_,g,h,gain,flat⟩
      classical
      exact lower d ⟨fg,fh⟩ degs ⟨g,h⟩ gain flat

/-- All entries of Table 1, plus attainment with a single rooted double star.
Shared partitions are allowed to be completely unrelated across queries. -/
theorem hierarchy (k : ℕ) (hk : 1 ≤ k) :
    Smallest (Values k) (k+3) ∧
    Smallest (Numerical k) (if k = 1 then 5 else if k = 2 then 6 else k+3) ∧
    (k = 1 → ∀ j, ¬Ambiguous k j) ∧
    (2 ≤ k → Smallest (Ambiguous k) (if k = 2 then 6 else k+3) ∧
      Smallest (Admits k) (if k = 2 then 6 else k+3)) :=
  ⟨values_order k hk,numerical_order k hk,(classification k).1,
   fun h ↦ ⟨(classification k).2 h,sharp k h⟩⟩

end CutUpdate.Hu
