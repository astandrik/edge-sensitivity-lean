import Rooted

/-! Adding independent two-edge paths raises the central value by exactly their number. -/
namespace CutUpdate.Hu
open SimpleGraph

variable {V : Type} {n : ℕ}

private def armList (s t : V) (is : List (Fin n)) : Edges (V ⊕ Fin n) :=
  is.flatMap fun i ↦ [(.inl s,.inr i),(.inr i,.inl t)]

private def liftEdge (n : ℕ) (e : V × V) : (V ⊕ Fin n) × (V ⊕ Fin n) :=
  (.inl e.1,.inl e.2)

def extend (n : ℕ) (s t : V) (E : Edges V) : Edges (V ⊕ Fin n) :=
  E.map (liftEdge n) ++ armList s t (List.finRange n)

private theorem arm_mem (s t : V) (is : List (Fin n)) (a b : V ⊕ Fin n) :
    Sym2.mk a b ∈ (armList s t is).map und ↔
      ∃ i ∈ is, (Sum.inl s = a ∧ Sum.inr i = b) ∨ (Sum.inl s = b ∧ Sum.inr i = a) ∨
        (Sum.inr i = a ∧ Sum.inl t = b) ∨ (Sum.inr i = b ∧ Sum.inl t = a) := by
  simp only [armList, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    und, Sym2.eq_iff]
  constructor
  · rintro ⟨e, ⟨i, hi, rfl | rfl⟩, h⟩
    · exact ⟨i, hi, by simp only at h; tauto⟩
    · exact ⟨i, hi, by simp only at h; tauto⟩
  · rintro ⟨i, hi, h⟩
    rcases h with h | h | h | h
    · exact ⟨(.inl s,.inr i), ⟨i, hi, Or.inl rfl⟩, Or.inl h⟩
    · exact ⟨(.inl s,.inr i), ⟨i, hi, Or.inl rfl⟩, Or.inr h⟩
    · exact ⟨(.inr i,.inl t), ⟨i, hi, Or.inr rfl⟩, Or.inl h⟩
    · exact ⟨(.inr i,.inl t), ⟨i, hi, Or.inr rfl⟩, Or.inr h⟩

private theorem arms_unique {s t : V} (hne : s ≠ t) (is : List (Fin n))
    (h : is.Nodup) : Unique (armList s t is) := by
  induction is with
  | nil => simp [armList,Unique]
  | cons i is ih =>
    rw [List.nodup_cons] at h
    change Unique ((Sum.inl s,Sum.inr i) :: (Sum.inr i,Sum.inl t) :: armList s t is)
    have hh := ih h.2
    rw [Unique, List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hh⟩
    · change Sym2.mk (.inl s) (.inr i) ∉ Sym2.mk (.inr i) (.inl t) :: (armList s t is).map und
      simp [arm_mem,hne,hne.symm,h.1]
    · change Sym2.mk (.inr i) (.inl t) ∉ (armList s t is).map und
      simp [arm_mem,hne,h.1]

private theorem disjoint_old (s t : V) (is : List (Fin n)) (x y : V) :
    Sym2.mk (Sum.inl x) (Sum.inl y) ∉ (armList s t is).map und := by simp [arm_mem]

private theorem lifted_mem (n : ℕ) (E : Edges V) (x y : V) :
    Sym2.mk (.inl x) (.inl y) ∈ (E.map (liftEdge n)).map und ↔
    Sym2.mk x y ∈ E.map und := by
  simp [List.mem_map, Function.comp_def, liftEdge, und]

private theorem lifted_unique {E : Edges V} (hu : Unique E) (n : ℕ) :
    Unique (E.map (liftEdge n)) := by
  induction E with
  | nil => simp [Unique]
  | cons e E ih =>
    rw [Unique,List.map_cons,List.nodup_cons] at hu
    rw [Unique,List.map_cons,List.map_cons,List.nodup_cons]
    exact ⟨fun h ↦ hu.1 ((lifted_mem n E e.1 e.2).mp h), ih hu.2⟩

theorem extended_unique {s t : V} (hne : s ≠ t) {E : Edges V} (hu : Unique E) :
    Unique (extend n s t E) := by
  rw [Unique,extend,List.map_append,List.nodup_append]
  refine ⟨lifted_unique hu n, arms_unique hne _ (List.nodup_finRange n), ?_⟩
  intro a ha b hb he
  subst b
  rw [List.mem_map] at ha
  obtain ⟨e,he,rfl⟩ := ha
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
  exact disjoint_old s t _ z.1 z.2 hb

private theorem old_adj (n : ℕ) (s t : V) (E : Edges V) (x y : V) :
    (graph (extend n s t E)).Adj (.inl x) (.inl y) ↔ (graph E).Adj x y := by
  simp only [graph_adj,extend,List.map_append,List.mem_append,lifted_mem,disjoint_old,
    or_false, ne_eq, Sum.inl.injEq]

private theorem lifted_cost (E : Edges V) (A : Side (V ⊕ Fin n)) :
    cost (E.map (liftEdge n)) A = cost E (A ∘ Sum.inl) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    simp only [List.map_cons,liftEdge,cost_cons,ih,crosses,Function.comp_apply]

private theorem arms_split (s t : V) (is : List (Fin n)) (A : Side (V ⊕ Fin n))
    (h : A (.inl s) ≠ A (.inl t)) : cost (armList s t is) A = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change cost ((.inl s,.inr i) :: (.inr i,.inl t) :: armList s t is) A = _
    rw [cost_cons,cost_cons,ih,List.length_cons]
    simp only [crosses]
    cases hs : A (.inl s) <;> cases ht : A (.inl t) <;> cases A (.inr i) <;> simp_all

theorem extend_cost (s t : V) (E : Edges V) (A : Side (V ⊕ Fin n)) :
    cost (extend n s t E) A = cost E (A ∘ Sum.inl) +
      cost (armList s t (List.finRange n)) A := by
  rw [extend,cost,List.countP_append,← cost,← cost,lifted_cost]

theorem split_cost (s t : V) (E : Edges V) (A : Side (V ⊕ Fin n))
    (h : A (.inl s) ≠ A (.inl t)) :
    cost (extend n s t E) A = cost E (A ∘ Sum.inl) + n := by
  rw [extend_cost,arms_split _ _ _ _ h,List.length_finRange]

variable [DecidableEq V]

private theorem leaf_extra (s t : V) (is : List (Fin n)) (i : Fin n) (hn : is.Nodup) :
    cost (armList s t is) (point (.inr i)) = if i ∈ is then 2 else 0 := by
  induction is with
  | nil => simp [armList,cost]
  | cons j is ih =>
    rw [List.nodup_cons] at hn
    change cost ((.inl s,.inr j) :: (.inr j,.inl t) :: armList s t is) _ = _
    rw [cost_cons,cost_cons,ih hn.2]
    by_cases h : j = i
    · subst j; simp [point,crosses,hn.1]
    simp [point,crosses,h,Ne.symm h]

private theorem new_degree (s t : V) (E : Edges V) (i : Fin n) :
    cost (extend n s t E) (point (.inr i)) = 2 := by
  rw [extend_cost, leaf_extra _ _ _ _ (List.nodup_finRange _)]
  have he : cost E (point (Sum.inr i) ∘ (@Sum.inl V (Fin n))) = 0 := by
    rw [cost,List.countP_eq_zero]
    simp [crosses,point]
  simp [he]

private theorem old_degree {s t : V} (hne : s ≠ t) (E : Edges V) (v : V) :
    cost (extend n s t E) (point (.inl v)) =
      cost E (point v) + (if v = s ∨ v = t then n else 0) := by
  rw [extend_cost]
  have h : point (Sum.inl v) ∘ (@Sum.inl V (Fin n)) = point v := by
    funext a; simp [point]
  rw [h]
  congr 1
  suffices ∀ is : List (Fin n), cost (armList s t is) (point (Sum.inl v)) =
      if v = s ∨ v = t then is.length else 0 by simpa using this (List.finRange n)
  intro is
  induction is with
  | nil => simp [cost,armList]
  | cons i is ih =>
    change cost ((.inl s,.inr i) :: (.inr i,.inl t) :: armList s t is) _ = _
    rw [cost_cons,cost_cons,ih]
    simp only [crosses,point, List.length_cons]
    by_cases h₁ : v = s
    · subst v; simp [hne.symm]
    by_cases h₂ : v = t
    · subst v; simp [hne]
    simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]

omit [DecidableEq V] in
private theorem arm_lower (s t : V) (is : List (Fin n)) (A : Side (V ⊕ Fin n))
    (hst : A (.inl s) = A (.inl t)) (i : Fin n) (hi : i ∈ is)
    (h : A (.inr i) ≠ A (.inl s)) : 2 ≤ cost (armList s t is) A := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    change 2 ≤ cost ((.inl s,.inr j) :: (.inr j,.inl t) :: armList s t is) _
    rw [cost_cons,cost_cons]
    rcases List.mem_cons.mp hi with rfl | hin
    · simp only [crosses, ← hst, bne_iff_ne.mpr h, bne_iff_ne.mpr h.symm, Bool.toNat_true]; omega
    · have hh := ih hin
      omega

def Star.grow (D : Star V) (n : ℕ) : Star (V ⊕ Fin n) :=
  ⟨.inl D.s,.inl D.t,D.k+n,Sum.elim D.right (fun _ ↦ false),
    Sum.elim (fun v ↦ if v = D.s ∨ v = D.t then D.k+n else D.w v) (fun _ ↦ 2)⟩

theorem Star.grow_cert {D : Star V} {E : Edges V} (h : D.Cert E) (hk : 2 ≤ D.k) :
    (D.grow n).Cert (extend n D.s D.t E) := by
  have b := h.shape
  have hs : (D.grow n).Shape := by
    refine ⟨by simpa [grow] using b.st,b.left,b.right_t,by simp [grow],by simp [grow],?_⟩
    rintro (v|i)
    · have h₁ := b.bounds v
      simp only [grow, Sum.elim_inl]
      split <;> omega
    · simp only [grow, Sum.elim_inr]; omega
  refine ⟨hs,extended_unique b.st h.simple,?_,?_,?_,?_⟩
  · rintro (v|i) l r
    · simp only [grow,ne_eq,Sum.inl.injEq] at l r
      rw [old_degree b.st,h.leaves v l r]
      simp [grow,l,r]
    · exact new_degree D.s D.t E i
  · rw [split_cost _ _ _ _ (by simp [grow,b.left,b.right_t])]
    exact congrArg (· + n) h.middle
  · intro A z hz
    by_cases sep : A (.inl D.s) ≠ A (.inl D.t)
    · have low := h.guard (A ∘ Sum.inl) D.t sep.symm
      rw [b.wt] at low
      rw [split_cost _ _ _ _ sep]
      exact (hs.bounds z).2.trans (Nat.add_le_add_right low _)
    · have eq := not_not.mp sep
      rw [extend_cost]
      cases z with
      | inl v =>
        have ns : v ≠ D.s := fun e ↦ hz (by rw [e]; rfl)
        have nt : v ≠ D.t := fun e ↦ hz (by rw [e]; exact eq.symm)
        have low := h.guard (A ∘ Sum.inl) v hz
        simpa [grow,ns,nt] using low.trans (Nat.le_add_right _ (cost (armList D.s D.t (List.finRange n)) A))
      | inr i =>
        exact (arm_lower D.s D.t _ A eq i (List.mem_finRange i) hz).trans (Nat.le_add_left _ _)
  · intro A sep hc z right
    rw [split_cost _ _ _ _ (Ne.symm sep)] at hc
    cases z with
    | inl v => exact h.forced (A ∘ Sum.inl) sep (Nat.add_right_cancel hc) v right
    | inr i => contradiction

def Data.grow (C : Data V) (n : ℕ) : Data (V ⊕ Fin n) :=
  ⟨C.D.grow n,.inl C.x,.inl C.y,extend n C.D.s C.D.t C.E,extend n C.D.s C.D.t C.F⟩

theorem Data.grow_ready {C : Data V} {d : ℕ} (h : C.Ready d) (hk : 2 ≤ C.D.k)
    (hd : d ≤ 2) : (C.grow n).Ready d := by
  refine ⟨Star.grow_cert h.first hk,Star.grow_cert h.second hk,
    by simpa [grow,Star.grow,Four] using h.distinct,?_,?_,?_,?_⟩
  · simpa only [grow,old_adj] using h.missing
  · rintro (v|i)
    · have hn := h.distinct.1
      obtain ⟨he,hv⟩ := h.degree v
      simp only [grow,old_degree hn,he]
      exact ⟨trivial,(he ▸ hv : d ≤ cost C.F (point v)).trans (Nat.le_add_right _ _)⟩
    · simp [grow,new_degree,hd]
  · intro A ha hc
    have sep : A (.inl C.D.s) ≠ A (.inl C.D.t) := by
      change A (.inl C.D.s) = true ∧ A (.inl C.D.t) = false at ha
      simp [ha.1,ha.2]
    change cost (extend n _ _ C.E) A = C.D.k + n at hc
    rw [split_cost _ _ _ _ sep] at hc
    exact h.hit (A ∘ Sum.inl) ha (Nat.add_right_cancel hc)
  · obtain ⟨A,sep,opt,he⟩ := h.miss
    let B : Side (V ⊕ Fin n) := Sum.elim A (fun _ ↦ false)
    refine ⟨B,sep,?_,he⟩
    change cost (extend n C.D.s C.D.t C.F) B = C.D.k + n
    rw [split_cost _ _ _ _ (by simp [B,sep.1,sep.2])]
    exact congrArg (· + n) opt

end CutUpdate.Hu
