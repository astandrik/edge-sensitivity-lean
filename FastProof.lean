import FastCheck
import Certificate

/-! Equivalence of the native array passes and the mathematical checker. -/
namespace CutUpdate

variable {n : ℕ}

private theorem bump_at (b : Vector ℤ n) (v i : Fin n) (x : ℤ) :
    (bump b v x)[i.val] = b[i.val] + if i = v then x else 0 := by
  by_cases h : i = v
  · subst i; simp [bump]
  · simp [bump, Fin.val_inj, h, Ne.symm h]

private theorem balanceStep_at (f : Fin n × Fin n → Mark) (b : Vector ℤ n)
    (e : Fin n × Fin n) (v : Fin n) :
    (balanceStep f b e)[v.val] = b[v.val] + contribution v e (f e) := by
  unfold balanceStep
  cases f e <;> simp only [bump_at, contribution, unitAt] <;> (try split_ifs) <;> omega

private theorem balances_at (E : Edges (Fin n)) (f : Fin n × Fin n → Mark)
    (b : Vector ℤ n) (v : Fin n) :
    (E.foldl (balanceStep f) b)[v.val] = b[v.val] + balance E f v := by
  induction E generalizing b with
  | nil => simp [balance]
  | cons e E ih =>
    rw [List.foldl_cons, ih, balanceStep_at]
    simp [balance, add_assoc]

theorem fastBalance_eq (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) :
    fastBalance E s t w = checkBalance (List.finRange n) E s t w := by
  unfold fastBalance checkBalance
  apply List.all_congr rfl
  intro v
  simp [balances_at]

private theorem flag_at (b : Vector Bool n) (v i : Fin n) (x : Bool) :
    (flag b v x)[i.val] = (b[i.val] || (decide (i = v) && x)) := by
  by_cases h : i = v
  · subst i; cases x <;> simp [flag]
  · cases x <;> simp [flag, Fin.val_inj, h, Ne.symm h]

private theorem linkStep_at (w : Witness (Fin n)) (rev : Bool) (b : Vector Bool n)
    (e : Fin n × Fin n) (v : Fin n) :
    (linkStep w rev b e)[v.val] = (b[v.val] || hop w rev v e) := by
  simp only [linkStep, flag_at]
  by_cases h : v = e.1
  · subst v
    by_cases h' : e.1 = e.2
    · simp [h']
    · simp [h']
  by_cases h' : v = e.2
  · subst v; simp [h]
  have no : hop w rev v e = false := by
    cases rev <;> simp [hop, residual, Ne.symm h, Ne.symm h']
  simp [h, h', no]

private theorem links_at (E : Edges (Fin n)) (w : Witness (Fin n))
    (rev : Bool) (b : Vector Bool n) (v : Fin n) :
    (E.foldl (linkStep w rev) b)[v.val] = (b[v.val] || E.any (hop w rev v)) := by
  induction E generalizing b with
  | nil => simp
  | cons e E ih =>
    rw [List.foldl_cons, ih, linkStep_at, List.any_cons, Bool.or_assoc]

theorem fastTree_eq (E : Edges (Fin n)) (w : Witness (Fin n)) (root : Fin n)
    (X : Side (Fin n)) (rev : Bool) :
    fastTree E w root X rev = checkTree (List.finRange n) E w root X rev := by
  unfold fastTree checkTree
  apply List.all_congr rfl
  intro v
  simp only [links_at, Vector.getElem_replicate, Bool.false_or]
  rfl

theorem fastAccept_eq (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) :
    fastAccept E s t w = accept (List.finRange n) E s t w := by
  simp only [fastAccept, fastTree_eq, fastBalance_eq, accept]

theorem fastValueOK_eq (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) :
    fastValueOK E s t w = acceptValue (List.finRange n) E s t w := by
  simp only [fastValueOK, fastBalance_eq, acceptValue]

theorem fastValue_eq (E : Edges (Fin n)) (s t : Fin n) (w : Witness (Fin n)) :
    fastValue E s t w = checkedValue (List.finRange n) E s t w := by
  rw [fastValue, fastValueOK_eq, checkedValue]

@[simp] theorem view_pack (a : Profile (Fin n)) : (pack a).view = a := by
  simp [pack, Index.view]

theorem Index.ask_eq (a : Index n) (x y : Fin n) : a.ask x y = query a.view x y := rfl

theorem checkedIndex_spec (E : Edges (Fin n)) {s t : Fin n} (hst : s ≠ t)
    (w : Witness (Fin n)) : Spec E (Cut s t) (checkedIndex E s t w).view := by
  rw [checkedIndex, fastAccept_eq, view_pack]
  exact prepare_spec List.mem_finRange E hst w

end CutUpdate
