import Casselgren.ReducedShape
import Casselgren.CycleFourList
import Casselgren.ComponentRules
import Casselgren.DPExtensions

/-! The reduced degree-feasible correspondence instance is colorable.
Only the simple-graph case of the degree theorem is needed here. -/

namespace Casselgren.ReducedRules

open Connectivity

universe u v s

variable {V : Type u} {Color : Type v} {Source : Type s} [DecidableEq Color]
  [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : DP.Cover G Color}

private theorem two_regular_of_bad (hConn : G.Connected)
    (del : ∀ v, (G.induce (({v} : Set V)ᶜ)).Preconnected)
    (clique : G.CliqueFree 4) (hd : K.DegreeFeasible) (bad : ¬ K.Colorable)
    (hasTwo : ∃ v, 2 ≤ G.degree v) : ∀ x, G.degree x = 2 := by
  classical
  obtain ⟨w, hw⟩ := hasTwo
  intro x
  have same := K.regular_of_bad hConn.preconnected hd bad del x w
  by_contra notTwo
  have high : 3 ≤ G.degree x := by omega
  obtain ⟨a, b, c, hab, noEdge, hac, hbc, rest⟩ :=
    brooks_pair_of_cliqueFree hConn del clique x high
  exact bad (K.colorable_of_pair hd del hab noEdge hac hbc rest.preconnected)

private def restrictionAfterDeleting {B : Set V} (x : B) :
    ((G.induce B).induce (({x} : Set B)ᶜ)) ≃g G.induce (B \ ({x.val} : Set V)) where
  toFun y := ⟨y.val.val, y.val.property, fun he => y.property (Subtype.ext he)⟩
  invFun y := ⟨⟨y.val, y.property.1⟩, fun he => y.property.2 (congrArg Subtype.val he)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

omit [Fintype V] [DecidableRel G.Adj] in
private theorem leaf_deleted_preconnected {w : V} {S : Set V} (h : LeafSide G w S)
    (x : ↥(insert w S)) :
    ((G.induce (insert w S)).induce (({x} : Set (↥(insert w S)))ᶜ)).Preconnected := by
  let e := restrictionAfterDeleting (G := G) x
  intro a b
  have hReach := h.deletion_preconnected x.val x.property (e a) (e b)
  have hm := hReach.map e.symm.toHom
  change ((G.induce (insert w S)).induce (({x} : Set (↥(insert w S)))ᶜ)).Reachable
    (e.symm (e a)) (e.symm (e b)) at hm
  simpa only [e.symm_apply_apply] using hm

private def setRelabel {A B : Set V} (h : A = B) : G.induce A ≃g G.induce B where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun y := ⟨y.val, h.symm ▸ y.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private def pullCover {W : Type*} {A : SimpleGraph W} {T : Type*} {B : SimpleGraph T}
    (c : DP.Cover B Color) (e : A ≃g B) : DP.Cover A Color where
  lists v := c.lists (e v)
  conflict x a y b := c.conflict (e x) a (e y) b
  symm := c.symm
  edge h := e.map_adj_iff.mp (c.edge h)
  matching := c.matching

private theorem colorable_of_pull {W : Type*} {A : SimpleGraph W} {T : Type*} {B : SimpleGraph T}
    (c : DP.Cover B Color) (e : A ≃g B) (h : (pullCover c e).Colorable) : c.Colorable := by
  obtain ⟨f, mem, fine⟩ := h
  refine ⟨f ∘ e.symm, ?_, ?_⟩
  · intro x
    simpa [pullCover] using mem (e.symm x)
  · intro x y
    simpa [pullCover] using fine (e.symm x) (e.symm y)

private theorem colorable_connected (R : ReducedRules G K Source) (connected : G.Connected) :
    K.Colorable := by
  classical
  by_contra bad
  have tight := K.tight_of_bad connected.preconnected R.feasible bad
  by_cases allDel : ∀ v, (G.induce (({v} : Set V)ᶜ)).Preconnected
  · obtain ⟨v⟩ := connected.nonempty
    exact R.no_two_regular_component tight connected
      (two_regular_of_bad connected allDel R.cliqueFree R.feasible bad ⟨v, R.minimum_two tight v⟩)
  · obtain ⟨cut, hCut⟩ := not_forall.mp allDel
    obtain ⟨w, S, leaf, proper, blockConnected, _⟩ := exists_leafSide connected.preconnected hCut
    let B : Set V := insert w S
    let A := G.induce B
    let outside : Finset V := Bᶜ.toFinset
    have center : w ∈ B := Or.inl rfl
    have colorNonempty : Nonempty Color := by
      have bound := R.two_options w
      obtain ⟨c, _⟩ := Finset.card_pos.mp (show 0 < (K.lists w).card by omega)
      exact ⟨c⟩
    let _ : Nonempty Color := colorNonempty
    obtain ⟨f, hf⟩ := K.proper_on_complement connected.preconnected R.feasible (S := B) ⟨w, center⟩
    have same : B = ((↑outside : Set V)ᶜ) := by
      ext x
      simp [outside]
    let e : A ≃g G.induce ((↑outside : Set V)ᶜ) := setRelabel same
    let L := K.residual outside f
    let prepared := pullCover L e
    have feasiblePrepared : prepared.DegreeFeasible := by
      intro x
      change A.degree x ≤ (L.lists (e x)).card
      rw [← e.degree_eq x]
      exact K.residual_feasible R.feasible outside f hf.1 (e x)
    have unpaintable : ¬ prepared.Colorable := fun h =>
      bad (K.lift_residual outside f hf (colorable_of_pull L e h))
    have cliqueA : A.CliqueFree 4 :=
      (G.cliqueFree_induce_iff B 4).mpr (fun T _ h => R.cliqueFree T h)
    have blockDel : ∀ x : B, (A.induce (({x} : Set B)ᶜ)).Preconnected :=
      fun x => leaf_deleted_preconnected leaf x
    obtain ⟨x, hx⟩ := leaf.nonempty
    let y : B := ⟨x, Or.inr hx⟩
    have inside (z : V) (adj : G.Adj x z) : z ∈ B := by
      rcases leaf.edge_ends hx adj with hz | hw
      · exact Or.inr hz
      · exact Or.inl hw
    have bottom : 2 ≤ A.degree y := by
      rw [degree_eq_inside y inside]
      exact R.minimum_two tight x
    have deg := two_regular_of_bad blockConnected blockDel cliqueA feasiblePrepared unpaintable
      ⟨y, bottom⟩
    obtain ⟨orderFour, ordinary⟩ := R.leaf_has_four_ordinary tight connected.preconnected leaf proper deg
    obtain ⟨paint, hPaint⟩ := CycleFourList.four_vertices_two_degree (G := A) orderFour deg prepared.lists (by
      intro u
      exact deg u ▸ feasiblePrepared u)
    apply unpaintable
    refine ⟨paint, hPaint, ?_⟩
    intro a b conflict
    have start (x : B) : paint x ∈ K.lists x.val := by
      have hx := hPaint x
      change paint x ∈ K.available outside f (e x).val at hx
      exact (K.mem_available.mp hx).1
    change K.conflict a.val (paint a) b.val (paint b) at conflict
    obtain ⟨adj, eq⟩ := (R.ordinary_conflict
      (ordinary a.val a.property) (ordinary b.val b.property) (start a) (start b)).mp conflict
    exact paint.valid (show A.Adj a b from adj) eq

/-- The reduction remains colorable without a connectedness assumption. -/
theorem colorable (R : ReducedRules G K Source) : K.Colorable :=
  ComponentRules.colorable_of_connected_case R (by
    intro W _ H _ C conn rules
    exact colorable_connected rules conn)

end Casselgren.ReducedRules
