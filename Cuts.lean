import EdgeCore
import CutRule
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Edge deletion and cuts

A list stores one arbitrary orientation per edge. No ordering of the vertex type is
needed. The graph interface is mathlib's deletion-based `SimpleGraph.IsEdgeReachable`.
-/

namespace CutUpdate

open SimpleGraph

variable {V : Type}

def und (e : V × V) : Sym2 V := Sym2.mk e.1 e.2

/-- Distinct as undirected edges. A loop, if supplied, never contributes. -/
def Unique (E : Edges V) : Prop := (E.map und).Nodup

def graph (E : Edges V) : SimpleGraph V := fromEdgeSet {e | e ∈ E.map und}

def Cut (s t : V) (S : Side V) : Prop := S s = true ∧ S t = false

def meetSide (A B : Side V) : Side V := fun x ↦ A x && B x

def joinSide (A B : Side V) : Side V := fun x ↦ A x || B x

def Sub (A B : Side V) : Prop := ∀ v, A v = true → B v = true

theorem cost_cons (E : Edges V) (x y : V) (S : Side V) :
    cost ((x,y)::E) S = cost E S + (crosses S (x,y)).toNat := by
  rw [cost, List.countP_cons, cost]
  cases crosses S (x,y) <;> simp

/-- A direct, edge-by-edge proof of cut submodularity. -/
theorem submodular (E : Edges V) (A B : Side V) :
    cost E (meetSide A B) + cost E (joinSide A B) ≤ cost E A + cost E B := by
  induction E with
  | nil => simp [cost]
  | cons e E ih =>
    obtain ⟨x, y⟩ := e
    have one : (crosses (meetSide A B) (x,y)).toNat + (crosses (joinSide A B) (x,y)).toNat ≤
        (crosses A (x,y)).toNat + (crosses B (x,y)).toNat := by
      simp only [crosses, meetSide, joinSide]
      cases A x <;> cases A y <;> cases B x <;> cases B y <;> decide
    simp only [cost_cons]
    omega

theorem graph_adj {E : Edges V} {x y : V} :
    (graph E).Adj x y ↔ Sym2.mk x y ∈ E.map und ∧ x ≠ y :=
  fromEdgeSet_adj _

theorem graph_cons (E : Edges V) (x y : V) :
    graph ((x,y)::E) = graph E ⊔ edge x y := by
  unfold graph edge
  rw [← fromEdgeSet_union]
  congr 1
  ext e
  simp [und]

theorem fresh_unique {E : Edges V} (h : Unique E) {x y : V} (hne : x ≠ y)
    (hf : ¬ (graph E).Adj x y) : Unique ((x,y)::E) := by
  rw [Unique, List.map_cons, List.nodup_cons]
  exact ⟨fun hm ↦ hf (graph_adj.mpr ⟨hm, hne⟩), h⟩

private def boundary [DecidableEq V] (E : Edges V) (S : Side V) : Finset (Sym2 V) :=
  ((E.filter (crosses S)).map und).toFinset

private theorem boundary_card [DecidableEq V] {E : Edges V} (h : Unique E) (S : Side V) :
    (boundary E S).card = cost E S := by
  have hd := List.Nodup.sublist (List.filter_sublist (p := crosses S) (l := E) |>.map und) h
  rw [boundary, List.toFinset_card_of_nodup hd, List.length_map, cost,
    List.countP_eq_length_filter]

private theorem boundary_mem [DecidableEq V] {E : Edges V} {S : Side V} {x y : V} :
    Sym2.mk x y ∈ boundary E S ↔ (graph E).Adj x y ∧ S x ≠ S y := by
  simp only [boundary, List.mem_toFinset, List.mem_map, List.mem_filter, graph_adj, und,
    Sym2.eq_iff, crosses, bne_iff_ne]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨he, hne⟩, heq⟩
    refine ⟨⟨⟨(a,b), he, heq⟩, ?_⟩, ?_⟩ <;> simp only at heq hne <;> grind
  · rintro ⟨⟨⟨⟨a,b⟩, he, heq⟩, _⟩, hne⟩
    refine ⟨(a,b), ⟨he, ?_⟩, heq⟩
    simp only at heq ⊢
    grind

private theorem split_bool {A : Set V} {S : Side V} (link : ∀ v, v ∈ A ↔ S v = true)
    (x y : V) : splitBy A x y ↔ S x ≠ S y := by
  rw [splitBy, link x, link y]
  cases S x <;> cases S y <;> decide

theorem capacity_eq {A : Set V} {S : Side V} {E : Edges V}
    (hu : Unique E) (link : ∀ v, v ∈ A ↔ S v = true) :
    (cutSet (graph E) A).encard = cost E S := by
  classical
  have he : cutSet (graph E) A = (↑(boundary E S) : Set (Sym2 V)) := by
    ext z
    induction z using Sym2.inductionOn with
    | _ x y => rw [mem_cutSet, Finset.mem_coe, boundary_mem, split_bool link]
  rw [he, Set.encard_coe_eq_coe_finsetCard, boundary_card hu]

theorem edgeReachable_iff {E : Edges V} (h : Unique E) (s t : V) (k : ℕ) :
    (graph E).IsEdgeReachable k s t ↔ ∀ S : Side V, Cut s t S → k ≤ cost E S := by
  classical
  rw [cut_characterization]
  constructor
  · intro hn S hs
    have link : ∀ v, v ∈ {z | S z = true} ↔ S v = true := fun _ ↦ Iff.rfl
    have hh := hn {z | S z = true} hs.1 (by simp [hs.2])
    rwa [capacity_eq h link, ENat.natCast_le_natCast] at hh
  · intro hh A hs ht
    let S : Side V := fun v ↦ decide (v ∈ A)
    have link : ∀ v, v ∈ A ↔ S v = true := by simp [S]
    rw [capacity_eq h link, ENat.natCast_le_natCast]
    exact hh S (by simp [Cut, S, hs, ht])

/-- List representation of the general threshold theorem. -/
theorem threshold {E : Edges V} (h : Unique E) (s t x y : V) (hne : x ≠ y)
    (hf : ¬(graph E).Adj x y) (k : ℕ) :
    (graph E ⊔ edge x y).IsEdgeReachable (k+1) s t ↔
      (graph E).IsEdgeReachable k s t ∧
        ∀ S : Side V, Cut s t S → cost E S = k → S x ≠ S y := by
  classical
  rw [insert_threshold _ s t x y hne hf]
  refine and_congr_right (fun _ ↦ ?_)
  constructor
  · intro hn S hs he
    have link : ∀ v, v ∈ {z | S z = true} ↔ S v = true := fun _ ↦ Iff.rfl
    exact (split_bool link x y).mp
      (hn _ hs.1 (by simp [hs.2]) (by rw [capacity_eq h link, he]))
  · intro hh A hs ht he
    let S : Side V := fun v ↦ decide (v ∈ A)
    have link : ∀ v, v ∈ A ↔ S v = true := by simp [S]
    rw [capacity_eq h link] at he
    exact (split_bool link x y).mpr
      (hh S (by simp [Cut, S, hs, ht]) (by exact_mod_cast he))

end CutUpdate
