import Casselgren.Contract

/-!
The common three-color palette version of the distance-four theorem.
Each marked vertex excludes exactly its prescribed shade.
-/

namespace Casselgren

universe u

variable {V : Type u} {G : SimpleGraph V} {P : Set V}

noncomputable def commonPaletteLists (forbidden : P → Fin 3) : V → Finset (Fin 3) := by
  classical
  exact fun v => if hv : v ∈ P then Finset.univ.erase (forbidden ⟨v, hv⟩) else Finset.univ

theorem commonPalette_exact (forbidden : P → Fin 3) :
    ExactListSizes P (commonPaletteLists forbidden) := by
  constructor
  · intro v hv
    simp [commonPaletteLists, hv, Finset.card_erase_of_mem (Finset.mem_univ _)]
  · intro v hv
    simp [commonPaletteLists, hv]

theorem mem_commonPaletteLists (forbidden : P → Fin 3) (v : V) (a : Fin 3) :
    a ∈ commonPaletteLists forbidden v ↔ ∀ hv : v ∈ P, a ≠ forbidden ⟨v, hv⟩ := by
  classical
  by_cases hv : v ∈ P <;> simp [commonPaletteLists, hv]

theorem listColorable_iff_avoids (forbidden : P → Fin 3) :
    ListColorable G (commonPaletteLists forbidden) ↔
      ∃ color : G.Coloring (Fin 3), ∀ p : P, color p.val ≠ forbidden p := by
  constructor
  · rintro ⟨color, hList⟩
    exact ⟨color, fun p => (mem_commonPaletteLists forbidden p.val (color p.val)).mp
      (hList p.val) p.property⟩
  · rintro ⟨color, avoids⟩
    exact ⟨color, fun v => (mem_commonPaletteLists forbidden v (color v)).mpr
      (fun hv => avoids ⟨v, hv⟩)⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem subcubic_iff_maxDegree_le : Subcubic G ↔ G.maxDegree ≤ 3 :=
  ⟨G.maxDegree_le_of_forall_degree_le 3, fun h v => (G.degree_le_maxDegree v).trans h⟩

/-- The list theorem implies the forbidden-shade form on one common palette. -/
theorem common_palette_of_distanceFour (statement : DistanceFour.{u, 0})
    (free : G.CliqueFree 4) (degree : G.maxDegree ≤ 3) (separated : FourSeparated G P)
    (forbidden : P → Fin 3) :
    ∃ color : G.Coloring (Fin 3), ∀ p : P, color p.val ≠ forbidden p := by
  have hExact := commonPalette_exact forbidden
  have hLists : ListBounds P (commonPaletteLists forbidden) :=
    ⟨fun v hv => (hExact.1 v hv).ge, fun v hv => (hExact.2 v hv).ge⟩
  apply (listColorable_iff_avoids forbidden).mp
  exact statement V (Fin 3) G P _ free (subcubic_iff_maxDegree_le.mpr degree) separated hLists

end Casselgren
