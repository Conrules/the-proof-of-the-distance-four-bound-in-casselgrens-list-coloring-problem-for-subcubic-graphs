import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset

/-!
Theorem 1.1 of the revised Casselgren manuscript. Colors may be drawn from
any type with decidable equality. Distances use the extended natural metric,
so distinct connected components have distance infinity.
-/

namespace Casselgren

universe u w

variable {V : Type u} {Color : Type w}

/-- Every two distinct marked vertices are at distance at least four. -/
def FourSeparated (G : SimpleGraph V) (P : Set V) : Prop :=
  ∀ ⦃p q⦄, p ∈ P → q ∈ P → p ≠ q → 4 ≤ G.edist p q

def Subcubic (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v ≤ 3

def ListBounds (P : Set V) (L : V → Finset Color) : Prop :=
  (∀ v ∈ P, 2 ≤ (L v).card) ∧ (∀ v ∉ P, 3 ≤ (L v).card)

def ExactListSizes (P : Set V) (L : V → Finset Color) : Prop :=
  (∀ v ∈ P, (L v).card = 2) ∧ (∀ v ∉ P, (L v).card = 3)

def ListColorable (G : SimpleGraph V) (L : V → Finset Color) : Prop :=
  ∃ f : G.Coloring Color, ∀ v, f v ∈ L v

def DistanceFour : Prop :=
  ∀ (V : Type u) (Color : Type w) [Fintype V] [DecidableEq Color]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Set V) (L : V → Finset Color),
    G.CliqueFree 4 → Subcubic G → FourSeparated G P →
    ListBounds P L → ListColorable G L

variable {G : SimpleGraph V} {P : Set V}

theorem listColorable_mono {L M : V → Finset Color} (h : ∀ v, L v ⊆ M v) :
    ListColorable G L → ListColorable G M := by
  rintro ⟨f, hf⟩
  exact ⟨f, fun v => h v (hf v)⟩

theorem exists_exact_sublists {L : V → Finset Color} (h : ListBounds P L) :
    ∃ M : V → Finset Color, (∀ v, M v ⊆ L v) ∧ ExactListSizes P M := by
  classical
  have sub (v : V) : ∃ s ⊆ L v, s.card = (if v ∈ P then 2 else 3) := by
    apply Finset.exists_subset_card_eq
    by_cases hv : v ∈ P
    · simpa [hv] using h.1 v hv
    · simpa [hv] using h.2 v hv
  choose M hsub hcard using sub
  exact ⟨M, hsub, fun v hv => by simpa [hv] using hcard v,
    fun v hv => by simpa [hv] using hcard v⟩

theorem separation_iff_walks :
    FourSeparated G P ↔
      ∀ ⦃p q⦄, p ∈ P → q ∈ P → p ≠ q → ∀ w : G.Walk p q, 4 ≤ w.length := by
  constructor
  · intro h p q hp hq ne w
    exact_mod_cast (h hp hq ne).trans (G.edist_le w)
  · intro h p q hp hq ne
    by_cases reach : G.Reachable p q
    · obtain ⟨p, hp'⟩ := reach.exists_walk_length_eq_edist
      rw [← hp']
      exact_mod_cast h hp hq ne p
    · rw [G.edist_eq_top_of_not_reachable reach]
      exact le_top

theorem same_mark_of_short_walk (h : FourSeparated G P) {p q : V}
    (hp : p ∈ P) (hq : q ∈ P) (w : G.Walk p q) (short : w.length < 4) : p = q := by
  by_contra hne
  exact (Nat.not_le_of_lt short) (separation_iff_walks.mp h hp hq hne w)

theorem marked_independent (h : FourSeparated G P) : G.IsIndepSet P := by
  intro p hp q hq hne adj
  exact hne (same_mark_of_short_walk h hp hq (.cons adj .nil) (by change 1 < 4; decide))

theorem same_mark_of_shared_neighbor (h : FourSeparated G P) {p q v : V}
    (hp : p ∈ P) (hq : q ∈ P) (hvp : G.Adj v p) (hvq : G.Adj v q) : p = q :=
  same_mark_of_short_walk h hp hq (.cons (G.adj_symm hvp) (.cons hvq .nil)) (by change 2 < 4; decide)

theorem same_mark_of_three_edges (h : FourSeparated G P) {p q x y : V}
    (hp : p ∈ P) (hq : q ∈ P) (hpx : G.Adj p x) (hxy : G.Adj x y) (hyq : G.Adj y q) : p = q :=
  same_mark_of_short_walk h hp hq (.cons hpx (.cons hxy (.cons hyq .nil))) (by change 3 < 4; decide)

end Casselgren
