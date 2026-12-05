import Casselgren.OrdinaryReduction
import Casselgren.ReducedColoring

namespace Casselgren

/-- Direct precoloring suffices when no marked vertex is a diamond end. -/
theorem colorable_of_no_marked_ends {V Color : Type*} [Fintype V] [DecidableEq Color]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Set V} {L : V → Finset Color}
    (free : G.CliqueFree 4) (cubic : Subcubic G) (sep : FourSeparated G P)
    (sizes : ListBounds P L) (none : NoMarkedEndDiamond G P) :
    ListColorable G L := by
  classical
  obtain ⟨M, sub, exactSize⟩ := exists_exact_sublists sizes
  apply listColorable_mono sub
  have chooseShade (v : V) : ∃ c, c ∈ M v := by
    apply Finset.card_pos.mp
    by_cases hv : v ∈ P
    · rw [exactSize.1 v hv]; decide
    · rw [exactSize.2 v hv]; decide
  choose f hf using chooseShade
  let A := P.toFinset
  let K := ordinaryCover G M
  have inA (v : V) : v ∈ A ↔ v ∈ P := Set.mem_toFinset
  have proper : K.ProperOn A f := by
    refine ⟨fun v _ => hf v, ?_⟩
    intro u hu v hv conflict
    obtain ⟨adj, _⟩ := conflict
    exact marked_independent sep ((inA u).mp hu) ((inA v).mp hv) adj.ne adj
  have rules := ordinaryReducedRules free cubic sep exactSize none A inA f proper.1
  exact (ordinaryCover_iff M).mp (K.lift_residual A f proper rules.colorable)

end Casselgren
