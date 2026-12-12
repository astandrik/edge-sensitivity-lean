import Rooted

/-! Any common cut-equivalent tree supplies one common minimum partition
for every distinct pair. That information suffices at the bridge threshold. -/
namespace CutUpdate.Hu
open SimpleGraph

variable {V : Type} {G H : SimpleGraph V}

/-- One shared minimizing partition per pair, with the same minimum value.
No simultaneous compatibility between the partitions is required. -/
def Shared (G H : SimpleGraph V) : Prop :=
  ∀ a b, a ≠ b → ∃ (B : Set V) (m : ℕ), splitBy B a b ∧
    (cutSet G B).encard = m ∧ (cutSet H B).encard = m ∧
    (∀ r, G.IsEdgeReachable r a b ↔ r ≤ m) ∧ (∀ r, H.IsEdgeReachable r a b ↔ r ≤ m)

theorem Star.shared [DecidableEq V] {D : Star V}
    (g : D.Represents G) (h : D.Represents H) : Shared G H := by
  intro u v hn
  obtain ⟨z,⟨hz,hs⟩,he⟩ := (D.bottleneck g.shape hn).2
  refine ⟨asSet (D.branch z), D.w z, ?_, (g.edges z hz).2.2, (h.edges z hz).2.2,
    fun r ↦ by rw [he,g.table]; simp [hn], fun r ↦ by rw [he,h.table]; simp [hn]⟩
  exact fun eq ↦ hs (Bool.eq_iff_iff.mpr eq)

theorem Shared.symm (p : Shared G H) : Shared H G := by
  intro a b hn
  obtain ⟨B,m,h,u,v,i,j⟩ := p a b hn
  exact ⟨B,m,h,v,u,j,i⟩

theorem Shared.same (p : Shared G H) (a b : V) (r : ℕ) :
    G.IsEdgeReachable r a b ↔ H.IsEdgeReachable r a b := by
  by_cases hn : a = b
  · subst b; simp
  obtain ⟨_,_,_,_,_,g,h⟩ := p a b hn
  exact (g r).trans (h r).symm

/-- Two partitions with the same boundary in H have the same crossing
parity along every H-walk. This also covers disconnected graphs. -/
private theorem along {A B : Set V} (eq : cutSet H A = cutSet H B)
    {u v : V} (w : H.Walk u v) : splitBy A u v ↔ splitBy B u v := by
  induction w with
  | nil => simp [splitBy]
  | @cons a b c e _ ih =>
    have step : splitBy A a b ↔ splitBy B a b := by
      have hh := Set.ext_iff.mp eq (Sym2.mk a b)
      simpa only [mem_cutSet,e,true_and] using hh
    unfold splitBy at *
    tauto

/-- A one-edge cut in either graph has cost at most one in the other,
even when disconnected components allow different choices of side. -/
theorem Shared.unit_bound (p : Shared G H) (A : Set V) (ha : (cutSet H A).encard = 1) :
    (cutSet G A).encard ≤ 1 := by
  obtain ⟨e,he⟩ := Set.encard_eq_one.mp ha
  have heA : e ∈ cutSet H A := he.symm ▸ Set.mem_singleton e
  obtain ⟨u,v,rfl,adj,split⟩ := heA
  obtain ⟨B,m,hb,g,h,_,table⟩ := p u v adj.ne
  have reach := (table m).mpr le_rfl
  have low : (m : ℕ∞) ≤ (cutSet H A).encard := by
    by_cases hu : u ∈ A
    · exact (cut_characterization _ _ _ _).mp reach A hu (fun hv ↦ split (iff_of_true hu hv))
    · have hv : v ∈ A := by by_contra hn; exact split (iff_of_false hu hn)
      exact (cut_characterization _ _ _ _).mp reach.symm A hv hu
  have small := low.trans_eq ha
  have mem := (mem_cutSet H B u v).mpr ⟨adj,hb⟩
  have eq : cutSet H A = cutSet H B := by
    rw [he]
    ext z
    rw [Set.mem_singleton_iff]
    exact ⟨fun hz ↦ hz.symm ▸ mem,fun hz ↦ Set.encard_le_one_iff.mp
      (h.le.trans small) _ _ hz mem⟩
  have sub : cutSet G A ⊆ cutSet G B := by
    rintro e ⟨a,b,rfl,hab,s⟩
    have r := (p.same a b 1).mp (isEdgeReachable_one.mpr hab.reachable)
    obtain ⟨walk⟩ := isEdgeReachable_one.mp r
    exact (mem_cutSet G B a b).mpr ⟨hab,(along eq walk).mp s⟩
  exact (Set.encard_mono sub).trans (g.le.trans small)

theorem Shared.level_two (p : Shared G H) (s t x y : V) (hne : x ≠ y)
    (fg : ¬G.Adj x y) (fh : ¬H.Adj x y) :
    (G ⊔ edge x y).IsEdgeReachable 2 s t ↔ (H ⊔ edge x y).IsEdgeReachable 2 s t := by
  have step {M N : SimpleGraph V} (q : Shared M N) (fm : ¬M.Adj x y) (fn : ¬N.Adj x y)
      (gain : (M ⊔ edge x y).IsEdgeReachable 2 s t) :
      (N ⊔ edge x y).IsEdgeReachable 2 s t := by
    obtain ⟨base,hit⟩ := (insert_threshold _ _ _ _ _ hne fm 1).mp gain
    apply (insert_threshold _ _ _ _ _ hne fn 1).mpr
    refine ⟨(q.same _ _ _).mp base,?_⟩
    intro A hs ht h
    exact hit A hs ht (le_antisymm (by simpa using q.unit_bound A (by simpa using h))
      ((cut_characterization _ _ _ _).mp base A hs ht))
  exact ⟨step p fg fh,step p.symm fh fg⟩

end CutUpdate.Hu
