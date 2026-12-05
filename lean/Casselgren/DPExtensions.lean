import Casselgren.DP

namespace Casselgren.DP.Cover
open Finset

variable {V Color : Type*} {G : SimpleGraph V} [DecidableEq Color]
variable (K : Cover G Color)

theorem proper_of_independent {A : Finset V} {f : V → Color}
    (hf : ∀ u ∈ A, f u ∈ K.lists u)
    (hind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) : K.ProperOn A f :=
  ⟨hf,fun u hu v hv h => hind u hu v hv (K.edge h)⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- Color the complement of a nonempty core. Each nonempty subset of the
    complement has an edge leaving it, so its boundary vertex can be restored
    last in the recursive list coloring. -/
theorem proper_on_complement [Nonempty Color] (hc : G.Preconnected) (hd : K.DegreeFeasible)
    {S : Set V} [Fintype ↥(Sᶜ)] (hs : S.Nonempty) :
    ∃ f, K.ProperOn Sᶜ.toFinset f := by
  classical
  apply K.greedy_on
  intro T hT ht
  obtain ⟨w,hw⟩ := hs
  have hwt : w ∉ T := by
    intro h
    have hout : w ∈ Sᶜ := Set.mem_toFinset.mp (hT h)
    exact hout hw
  obtain ⟨u,hu,v,hv,uv⟩ := boundary_edge hc (T := (T : Set V)) ht hwt
  refine ⟨u,hu,lt_of_lt_of_le ?_ (hd u)⟩
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset Finset.inter_subset_left).mpr
  exact ⟨v,(G.mem_neighborFinset u v).mpr uv,fun h => hv (Finset.mem_inter.mp h).2⟩

/-- BKP Lemma 15, for simple graphs. Precolor two nonadjacent neighbors so
    that both eliminate the same option at their common neighbor. -/
theorem colorable_of_pair (hd : K.DegreeFeasible)
    (del : ∀ v, (G.induce ({v}ᶜ : Set V)).Preconnected) {u z w : V}
    (huz : u ≠ z) (hn : ¬ G.Adj u z) (huw : G.Adj u w) (hzw : G.Adj z w)
    (hpair : (G.induce ({u,z}ᶜ : Set V)).Preconnected) : K.Colorable := by
  classical
  by_contra bad
  have pos : 0 < G.degree w := (G.degree_pos_iff_exists_adj w).mpr ⟨u,huw.symm⟩
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos (hd w))
  obtain ⟨a,⟨ha,hwua⟩,_⟩ := K.partner_of_bad hd bad huw.symm (del w) hb
  obtain ⟨c,⟨hc,hwzc⟩,_⟩ := K.partner_of_bad hd bad hzw.symm (del w) hb
  let A : Finset V := {u,z}
  let f := fun x : V => if x = u then a else c
  have proper : K.ProperOn A f := by
    apply K.proper_of_independent
    · intro x hx
      have he : x=u ∨ x=z := by simpa [A] using hx
      rcases he with rfl | rfl
      · simpa [f] using ha
      · simpa [f,huz.symm] using hc
    · intro i hi j hj
      have x : i=u ∨ i=z := by simpa [A] using hi
      have y : j=u ∨ j=z := by simpa [A] using hj
      rcases x with rfl | rfl <;> rcases y with rfl | rfl <;>
        first | exact G.loopless.irrefl _ | exact hn | exact fun e => hn e.symm
  have lossSubset : K.removed A f w ⊆ {b} := by
    intro d hd'
    obtain ⟨hdL,i,hi,hid⟩ := K.mem_removed.mp hd'
    have h : i=u ∨ i=z := by simpa [A] using hi
    apply Finset.mem_singleton.mpr
    rcases h with rfl | rfl
    · exact K.matching ha hdL hb (by simpa [f] using hid) (K.symm hwua)
    · exact K.matching hc hdL hb (by simpa [f,huz.symm] using hid) (K.symm hwzc)
  have loss : (K.removed A f w).card ≤ 1 := by simpa using Finset.card_le_card lossSubset
  have sub : A ⊆ G.neighborFinset w := by
    intro i hi
    have h : i=u ∨ i=z := by simpa [A] using hi
    exact (G.mem_neighborFinset w i).mpr (h.elim (fun e => e ▸ huw.symm) (fun e => e ▸ hzw.symm))
  have two : (G.neighborFinset w ∩ A).card = 2 := by
    rw [Finset.inter_eq_right.mpr sub]
    simp [A,huz]
  have ew : w ∉ A := by simp [A,huw.ne.symm,hzw.ne.symm]
  let w' : ↥((↑A : Set V)ᶜ) := ⟨w,ew⟩
  have slack := K.residual_slack hd A f w' (by
    change (K.removed A f w).card < (G.neighborFinset w ∩ A).card
    omega)
  have setA : (↑A : Set V) = {u,z} := by ext t; simp [A]
  have conn : (G.induce ((↑A : Set V)ᶜ)).Preconnected := setA ▸ hpair
  exact bad (K.lift_residual A f proper ((K.residual A f).colorable_of_slack conn
    (K.residual_feasible hd A f proper.1) slack))

end Casselgren.DP.Cover

