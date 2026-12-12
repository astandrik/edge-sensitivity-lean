import Profile
import Check
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Verifying the proposed extreme cuts

A unit flow lower-bounds every cut. A tight cut has no outgoing residual arc.
Two trees certify which vertices must stay on the source and sink sides, respectively.
-/

namespace CutUpdate

variable {V : Type}

private def mass (S : Side V) (x : V) : ℤ := if S x then 1 else 0

private def send (S : Side V) (e : V × V) (m : Mark) : ℤ :=
  match m with
  | .idle => 0
  | .forward => mass S e.1 - mass S e.2
  | .backward => mass S e.2 - mass S e.1

private def flux (E : Edges V) (f : V × V → Mark) (S : Side V) : ℤ :=
  (E.map fun e ↦ send S e (f e)).sum

private def cap (S : Side V) (e : V × V) : ℤ := if crosses S e then 1 else 0

private theorem send_le (S : Side V) (e : V × V) (m : Mark) : send S e m ≤ cap S e := by
  cases hx : S e.1 <;> cases hy : S e.2 <;> cases m <;>
    simp [send, mass, cap, crosses, hx, hy]

private theorem cost_cons_int (S : Side V) (e : V × V) (E : Edges V) :
    (cost (e :: E) S : ℤ) = cap S e + (cost E S : ℤ) := by
  simp only [cap, cost, List.countP_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  omega

private theorem flux_cons (S : Side V) (e : V × V) (E : Edges V) (f : V × V → Mark) :
    flux (e :: E) f S = send S e (f e) + flux E f S := by
  simp [flux]

private theorem flux_le (E : Edges V) (f : V × V → Mark) (S : Side V) :
    flux E f S ≤ (cost E S : ℤ) := by
  induction E with
  | nil => simp [flux, cost]
  | cons e E ih =>
    rw [flux_cons, cost_cons_int]
    exact add_le_add (send_le _ _ _) ih

private theorem saturated {E : Edges V} {f : V × V → Mark} {S : Side V}
    (h : flux E f S = (cost E S : ℤ)) : ∀ e ∈ E, send S e (f e) = cap S e := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [flux_cons, cost_cons_int] at h
    have := send_le S e (f e)
    have := flux_le E f S
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact ih (by omega) b hb

variable [DecidableEq V]

private theorem residual_closed {S : Side V} {e : V × V} {m : Mark} {x y : V}
    (hs : send S e m = cap S e) (hr : residual e m x y = true)
    (hx : S x = true) : S y = true := by
  rw [residual, decide_eq_true_eq] at hr
  by_contra hy
  rw [Bool.not_eq_true] at hy
  rcases hr with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ <;>
    cases m <;> simp [send, cap, crosses, mass, hx, hy] at hs hm

private theorem forced {vs : List V} (cover : ∀ v, v ∈ vs)
    {E : Edges V} {w : Witness V} {root : V} {X Y : Side V} {rev : Bool}
    (ht : checkTree vs E w root X rev = true) (hroot : Y root = true)
    (closed : ∀ e ∈ E, ∀ x y, (if rev then residual e (w.mark e) y x
      else residual e (w.mark e) x y) = true → Y x = true → Y y = true) :
    Sub X Y := by
  intro v hv
  induction v using (measure w.rank).wf.induction with
  | h v ih =>
    by_cases hr : v = root
    · exact hr.symm ▸ hroot
    have step := List.all_eq_true.mp ht v (cover v)
    simp only [if_pos (And.intro hv hr), Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true] at step
    obtain ⟨⟨hx, hlt⟩, e, he, hres⟩ := step
    exact closed e he (w.parent v) v hres (ih (w.parent v) hlt hx)

variable [Fintype V]

private def part (S : Side V) := Finset.univ.filter (fun v ↦ S v = true)

private theorem sum_unit (S : Side V) (x : V) :
    ∑ v ∈ part S, unitAt v x = mass S x := by
  simp [unitAt, Finset.sum_ite_eq', part, mass]

private theorem sum_contribution (S : Side V) (e : V × V) (m : Mark) :
    ∑ v ∈ part S, contribution v e m = send S e m := by
  cases m <;> simp only [contribution, send, Finset.sum_sub_distrib, sum_unit,
    Finset.sum_const_zero]

private theorem sum_balance (E : Edges V) (f : V × V → Mark) (S : Side V) :
    ∑ v ∈ part S, balance E f v = flux E f S := by
  induction E with
  | nil => simp [balance, flux]
  | cons e E ih =>
    have eq (v : V) : balance (e :: E) f v = contribution v e (f e) + balance E f v := by
      simp [balance]
    simp only [eq, Finset.sum_add_distrib, sum_contribution, ih, flux_cons]

private theorem balance_value {vs : List V} (cover : ∀ v, v ∈ vs) {E : Edges V}
    {s t : V} {w : Witness V} (h : checkBalance vs E s t w = true)
    {S : Side V} (hs : Cut s t S) : flux E w.mark S = w.profile.value := by
  have bal (v : V) : balance E w.mark v =
      (if v = s then (w.profile.value : ℤ) else 0) -
      (if v = t then (w.profile.value : ℤ) else 0) :=
    of_decide_eq_true (List.all_eq_true.mp h v (cover v))
  rw [← sum_balance]
  simp only [bal, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq', part, hs.1, hs.2]

/-- Every accepted certificate determines the correct value and the extreme minimum sides. -/
theorem accept_sound {vs : List V} (cover : ∀ v, v ∈ vs) {E : Edges V}
    {s t : V} {w : Witness V} (h : accept vs E s t w = true) : Spec E (Cut s t) w.profile := by
  simp only [accept, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hends, hbal⟩, hleft⟩, hright⟩ := h
  rw [checkEnds, decide_eq_true_eq] at hends
  obtain ⟨hls, hlt, hhs, hht, hl, hh⟩ := hends
  refine ⟨⟨hls, hlt⟩, ⟨hhs, hht⟩, hl, hh, ?_, ?_⟩
  · intro S hs
    have hbound := flux_le E w.mark S
    rw [balance_value cover hbal hs] at hbound
    omega
  · intro S hs he
    have eq : flux E w.mark S = (cost E S : ℤ) := by rw [he, balance_value cover hbal hs]
    have sat := saturated eq
    constructor
    · exact forced cover hleft hs.1 fun e hn _ _ he' hx ↦ residual_closed (sat e hn) he' hx
    · have hrev : Sub (fun z ↦ !w.profile.hi z) (fun z ↦ !S z) := by
        apply forced cover hright (by simp [hs.2])
        intro e hn x y hres hx
        have hclose : S y = true → S x = true := residual_closed (sat e hn) hres
        simp at hx ⊢
        grind
      intro v hv
      have := hrev v
      simp [hv] at this
      exact this

/-- Certificate generation can be arbitrary. Failure to validate invokes the exact fallback. -/
theorem prepare_spec {vs : List V} (cover : ∀ v, v ∈ vs) (E : Edges V)
    {s t : V} (hst : s ≠ t) (w : Witness V) : Spec E (Cut s t) (prepare vs E s t w) := by
  rw [prepare]
  split
  · exact accept_sound cover ‹_›
  · exact exhaustive_spec cover _ hst

theorem checkedValue_iff {vs : List V} (cover : ∀ v, v ∈ vs) {E : Edges V}
    {s t : V} (hst : s ≠ t) (hu : Unique E) (w : Witness V) (k : ℕ) :
    (graph E).IsEdgeReachable k s t ↔ k ≤ checkedValue vs E s t w := by
  rw [checkedValue]
  split
  · rename_i h
    rw [acceptValue, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, ht, hc⟩, hbal⟩ := h
    rw [edgeReachable_iff hu]
    constructor
    · intro h
      rw [← hc]
      exact h _ ⟨hs, ht⟩
    · intro h S hS
      have hb := flux_le E w.mark S
      rw [balance_value cover hbal hS] at hb
      omega
  · exact (exhaustive_spec cover E hst).value_iff hu k

end CutUpdate
