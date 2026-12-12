import Extend

/-! Three finite pairs, checked by kernel reduction. Vertices 0,1 are the
terminals, 2,3 the inserted edge. The second graph swaps labels 2 and 5. -/
namespace CutUpdate.Hu

variable {V : Type} [DecidableEq V]

private def allSides (test : Side V → Bool) : List V → Side V → Bool
  | [], A => test A
  | v :: vs, A => allSides test vs A && allSides test vs (put A v)

private theorem covers (test : Side V → Bool) (vs : List V) (A B : Side V)
    (same : ∀ v, A v = true → B v = true) (cover : ∀ v, v ∉ vs → B v = true → A v = true)
    (h : allSides test vs A = true) : test B = true := by
  induction vs generalizing A with
  | nil =>
    have he : A = B := funext (fun z ↦ Bool.eq_iff_iff.mpr ⟨same z,cover z (by simp)⟩)
    exact he ▸ h
  | cons v vs ih =>
    rw [allSides,Bool.and_eq_true] at h
    by_cases b : B v = true
    · refine ih (put A v) ?_ ?_ h.2
      · intro w hw
        simp only [put,Bool.or_eq_true,decide_eq_true_eq] at hw
        rcases hw with rfl | ha
        · exact b
        · exact same w ha
      · intro w hw hb
        by_cases e : w = v
        · simp [put,e]
        have ha := cover w (by simp [e,hw]) hb
        simp [put,ha]
    · refine ih A same ?_ h.1
      intro w hw hb
      exact cover w (by simp [hw, show w ≠ v from fun e ↦ b (e ▸ hb)]) hb

private def testSide {m : ℕ} (C : Data (Fin m)) (E : Edges (Fin m)) (A : Side (Fin m)) : Bool :=
  let D := C.D
  let c := cost E A
  (List.finRange m).all fun z ↦
    decide ((A z ≠ A D.s → D.w z ≤ c) ∧
      (A D.t ≠ A D.s → c = D.k → D.right z = true → A z = A D.t))

private def allTests {m : ℕ} (C : Data (Fin m)) : Bool :=
  allSides (fun A ↦ testSide C C.E A && testSide C C.F A &&
    decide ((A C.D.s = true ∧ A C.D.t = false) → cost C.E A = C.D.k → A C.x ≠ A C.y))
    (List.finRange m) (fun _ ↦ false)

private theorem unpack {m : ℕ} (C : Data (Fin m)) (h : allTests C = true) :
    (∀ A, testSide C C.E A = true) ∧ (∀ A, testSide C C.F A = true) ∧
    ∀ A, Cut C.D.s C.D.t A → cost C.E A = C.D.k → A C.x ≠ A C.y := by
  unfold allTests at h
  have hc := fun B ↦ covers _ _ _ B (by simp) (by simp) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨fun A ↦ (hc A).1.1,fun A ↦ (hc A).1.2,fun A ↦ (hc A).2⟩

private theorem cert {m : ℕ} {C : Data (Fin m)} {E : Edges (Fin m)}
    (shape : C.D.Shape) (hu : Unique E)
    (leaf : ∀ v, v ≠ C.D.s → v ≠ C.D.t → cost E (point v) = C.D.w v)
    (mid : cost E C.D.right = C.D.k)
    (check : ∀ A, testSide C E A = true) : C.D.Cert E := by
  simp only [testSide,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq] at check
  exact ⟨shape,hu,leaf,mid,fun A v ↦ (check A v).1,fun A h e v ↦ (check A v).2 h e⟩

def two : Data (Fin 6) :=
  ⟨⟨0,1,2,fun v ↦ v == 1 || v == 3,fun v ↦ if v == 3 then 1 else 2⟩,2,3,
    [(0,1),(0,2),(2,4),(1,3),(0,4),(0,5),(5,1)],
    [(0,1),(0,5),(5,4),(1,3),(0,4),(0,2),(2,1)]⟩

def three : Data (Fin 6) :=
  ⟨⟨0,1,3,fun v ↦ v == 1 || v == 3,
      fun v ↦ if v == 3 then 1 else if v == 0 || v == 1 || v == 4 then 3 else 2⟩,2,3,
    [(0,1),(0,2),(2,4),(1,3),(0,4),(4,1),(0,5),(5,1)],
    [(0,1),(0,5),(5,4),(1,3),(0,4),(4,1),(0,2),(2,1)]⟩

def four : Data (Fin 7) :=
  ⟨⟨0,1,4,fun v ↦ v == 1 || v == 3 || v == 6,
      fun v ↦ if v == 0 || v == 1 then 4 else if v == 4 || v == 6 then 3 else 2⟩,2,3,
    [(0,1),(0,2),(2,4),(1,3),(0,4),(4,1),(0,5),(5,1),(0,6),(6,1),(3,6)],
    [(0,1),(0,5),(5,4),(1,3),(0,4),(4,1),(0,2),(2,1),(0,6),(6,1),(3,6)]⟩

private theorem checked {m d : ℕ} (C : Data (Fin m)) (B : Side (Fin m))
    (h : allTests C = true) (sh : C.D.Shape)
    (hu : Unique C.E ∧ Unique C.F)
    (leaves : ∀ v, v ≠ C.D.s → v ≠ C.D.t →
      cost C.E (point v) = C.D.w v ∧ cost C.F (point v) = C.D.w v)
    (middle : cost C.E C.D.right = C.D.k ∧ cost C.F C.D.right = C.D.k)
    (dis : Four C.D.s C.D.t C.x C.y)
    (absent : ¬(graph C.E).Adj C.x C.y ∧ ¬(graph C.F).Adj C.x C.y)
    (degree : ∀ v, cost C.E (point v) = cost C.F (point v) ∧ d ≤ cost C.E (point v))
    (miss : Cut C.D.s C.D.t B ∧ cost C.F B = C.D.k ∧ B C.x = B C.y) : C.Ready d := by
  obtain ⟨a,b,c⟩ := unpack C h
  exact ⟨cert sh hu.1 (fun v i j ↦ (leaves v i j).1) middle.1 a,
         cert sh hu.2 (fun v i j ↦ (leaves v i j).2) middle.2 b,
         dis,absent,degree,c,B,miss⟩

set_option maxHeartbeats 3200000 in
theorem seed_two : two.Ready 1 := by
  apply checked two (fun v ↦ v == 0 || v == 4 || v == 5)
  · decide +kernel
  · constructor <;> decide +kernel
  · unfold Unique; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Four; decide +kernel
  · rw [graph_adj,graph_adj]; decide +kernel
  · decide +kernel
  · unfold Cut; decide +kernel

set_option maxHeartbeats 3200000 in
theorem seed_three : three.Ready 1 := by
  apply checked three (fun v ↦ v == 0 || v == 4 || v == 5)
  · decide +kernel
  · constructor <;> decide +kernel
  · unfold Unique; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Four; decide +kernel
  · rw [graph_adj,graph_adj]; decide +kernel
  · decide +kernel
  · unfold Cut; decide +kernel

set_option maxHeartbeats 3200000 in
theorem seed_four : four.Ready 2 := by
  apply checked four (fun v ↦ v == 0 || v == 4 || v == 5)
  · decide +kernel
  · constructor <;> decide +kernel
  · unfold Unique; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Four; decide +kernel
  · rw [graph_adj,graph_adj]; decide +kernel
  · decide +kernel
  · unfold Cut; decide +kernel

/-- The extra paths are fresh vertices joined to both hubs. -/
theorem family (n : ℕ) :
    let C := four.grow n
    Separation C.D C.x C.y (graph C.E) (graph C.F) 2 := by
  exact (four.grow n).sound (Data.grow_ready seed_four (by decide) le_rfl)

end CutUpdate.Hu
