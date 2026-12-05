import Casselgren.ReducedRules
import Casselgren.DiamondStructure

namespace Casselgren

variable {V Color : Type*} [DecidableEq Color] {G : SimpleGraph V} {P : Set V}

/-- The ordinary list assignment as a correspondence cover. -/
def ordinaryCover (G : SimpleGraph V) (L : V → Finset Color) : DP.Cover G Color where
  lists := L
  conflict u a v b := G.Adj u v ∧ a = b
  symm := fun ⟨h, e⟩ => ⟨h.symm, e.symm⟩
  edge := And.left
  matching _ _ _ h h' := h.2.symm.trans h'.2

theorem ordinaryCover_iff (L : V → Finset Color) :
    (ordinaryCover G L).Colorable ↔ ListColorable G L := by
  constructor
  · rintro ⟨f, hf, proper⟩
    exact ⟨SimpleGraph.Coloring.mk f (fun {u v} adj eq => proper u v ⟨adj, eq⟩), hf⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc, fun _ _ h => c.valid h.1 h.2⟩

/-- No marked vertex is an end of a diamond. -/
def NoMarkedEndDiamond (G : SimpleGraph V) (P : Set V) : Prop :=
  ∀ p ∈ P, ¬ Nonempty (MarkedDiamond G p)

section Reduction

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {L : V → Finset Color}

private theorem one_marked_neighbor (sep : FourSeparated G P) (A : Finset V)
    (hA : ∀ v, v ∈ A ↔ v ∈ P) (v : V) : (G.neighborFinset v ∩ A).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨hna, hpa⟩ := Finset.mem_inter.mp ha
  obtain ⟨hnb, hpb⟩ := Finset.mem_inter.mp hb
  exact same_mark_of_shared_neighbor sep ((hA a).mp hpa) ((hA b).mp hpb)
    ((G.mem_neighborFinset v a).mp hna) ((G.mem_neighborFinset v b).mp hnb)

noncomputable def ordinaryReducedRules (free : G.CliqueFree 4) (subcubic : Subcubic G)
    (sep : FourSeparated G P) (sizes : ExactListSizes P L) (diamonds : NoMarkedEndDiamond G P)
    (A : Finset V) (hA : ∀ v, v ∈ A ↔ v ∈ P) (paint : V → Color)
    (follows : ∀ v ∈ A, paint v ∈ L v) :
    ReducedRules (G.induce ((↑A : Set V)ᶜ)) ((ordinaryCover G L).residual A paint) V := by
  classical
  let S := ((↑A : Set V)ᶜ)
  let H := G.induce S
  let K := ordinaryCover G L
  let K' := K.residual A paint
  have unmarked (v : S) : v.val ∉ P := fun h => v.property ((hA v.val).mpr h)
  have allThree (v : S) : (K.lists v.val).card = 3 := sizes.2 v.val (unmarked v)
  have countRemoved (v : S) :
      (K.removed A paint v.val).card ≤ (G.neighborFinset v.val ∩ A).card :=
    K.removed_card_le A paint v.val follows
  have atMostOne (v : S) : (K.removed A paint v.val).card ≤ 1 :=
    (countRemoved v).trans (one_marked_neighbor sep A hA v.val)
  have sumLists (v : S) :
      (K'.lists v).card + (K.removed A paint v.val).card = 3 :=
    (K.available_add_removed A paint v.val).trans (allThree v)
  have sumDegrees (v : S) :
      H.degree v + (G.neighborFinset v.val ∩ A).card = G.degree v.val :=
    DP.Cover.residual_degree_sum (G := G) A v
  refine {
    contracted := ∅
    port := fun _ _ => False
    support := fun v q => q ∈ P ∧ G.Adj v.val q
    subcubic := ?_
    cliqueFree := (G.cliqueFree_induce_iff S 4).mpr (fun T _ h => free T h)
    feasible := ?_
    two_options := ?_
    contracted_degree := fun _ h => h.elim
    marked_port := fun _ h _ => h.elim
    port_adj := fun h => h.elim
    port_ordinary := fun h => h.elim
    port_options := fun h => h.elim
    unique_port := fun h => h.elim
    support_of_tight_two := ?_
    common_support := ?_
    support_card := ?_
    no_supported_triangle := ?_
    no_port_near_support := fun h => h.elim
    ordinary_conflict := by intros; rfl
  }
  · intro v
    change H.degree v ≤ 3
    have a := sumDegrees v
    have b := subcubic v.val
    omega
  · intro v
    change H.degree v ≤ (K'.lists v).card
    have a := sumDegrees v
    have b := subcubic v.val
    have c := countRemoved v
    have d := sumLists v
    omega
  · intro v
    change 2 ≤ (K'.lists v).card
    have a := sumLists v
    have b := atMostOne v
    omega
  · intro v _ _ hTwo
    have opt : (K'.lists v).card = 2 := hTwo
    have hsum := sumLists v
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (show 0 < (K.removed A paint v.val).card from by omega)
    obtain ⟨_, q, hq, hconf⟩ := K.mem_removed.mp hb
    exact ⟨q, (hA q).mp hq, (K.edge hconf).symm⟩
  · intro a b q t adj qa tb
    exact same_mark_of_three_edges sep qa.1 tb.1 qa.2.symm adj tb.2
  · intro q
    let e (u : {v : S // q ∈ P ∧ G.Adj v.val q}) : G.neighborSet q :=
      ⟨u.val.val, u.property.2.symm⟩
    have inj : Function.Injective e := fun _ _ eq =>
      Subtype.ext (Subtype.ext (congrArg (fun n : G.neighborSet q => n.val) eq))
    have card := Nat.card_le_card_of_injective e inj
    rw [Nat.card_eq_fintype_card (α := ↥(G.neighborSet q)), G.card_neighborSet_eq_degree] at card
    exact card.trans (subcubic q)
  · intro a b c q supA supB _ ab bc ca
    have ne : q ≠ c.val := fun eq => unmarked c (eq ▸ supA.1)
    obtain ⟨D, _⟩ := MarkedDiamond.of_five_edges free
      supA.2.symm supB.2.symm ca bc.symm ab ne
    exact diamonds q supA.1 ⟨D⟩

end Reduction

end Casselgren
