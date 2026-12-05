import Casselgren.ReducedColoring
import Casselgren.ContractionCover
import Casselgren.ContractionLift
import Casselgren.CommonPalette

namespace Casselgren

universe u w

/-- Theorem 1.1 of The Proof of the Distance-Four Bound in Casselgren's
List-Coloring Problem for Subcubic Graphs. -/
theorem distance_four : DistanceFour.{u,w} := by
  intro V Color _ _ G _ P L free subcubic sep bounds
  classical
  obtain ⟨M, included, exactSizes⟩ := exists_exact_sublists bounds
  apply listColorable_mono included
  let plan := Contraction.makePlan (G := G) (P := P) (L := M) sep exactSizes
  have prepared := Contraction.reducedRules plan exactSizes free subcubic sep
  exact Contraction.lift plan subcubic sep prepared.colorable

theorem distance_four_common_palette {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Set V}
    (free : G.CliqueFree 4) (bound : G.maxDegree ≤ 3) (sep : FourSeparated G P)
    (forbidden : P → Fin 3) :
    ∃ c : G.Coloring (Fin 3), ∀ p : P, c p.val ≠ forbidden p :=
  common_palette_of_distanceFour distance_four free bound sep forbidden

end Casselgren
