import Casselgren.ReducedRules
import Casselgren.Connectivity
import Mathlib.Data.Fintype.Card

namespace Casselgren.ReducedRules

open Connectivity

variable {V Color Source : Type*} [DecidableEq Color] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {K : DP.Cover G Color}

private def neighborMap (B : Set V) (x : B) :
    (G.induce B).neighborSet x ↪ G.neighborSet x.val where
  toFun y := ⟨y.val.val, y.property⟩
  inj' := by
    intro y z he
    have eq : y.val.val = z.val.val :=
      congrArg (fun t : G.neighborSet x.val => t.val) he
    exact Subtype.ext (Subtype.ext eq)

theorem degree_eq_inside {B : Set V} [Fintype B] [DecidableRel (G.induce B).Adj]
    (x : B) (inside : ∀ y, G.Adj x.val y → y ∈ B) :
    (G.induce B).degree x = G.degree x.val := by
  classical
  let e := neighborMap (G := G) B x
  have surj : Function.Surjective e := by
    intro y
    exact ⟨⟨⟨y.val, inside y.val y.property⟩, y.property⟩, Subtype.ext rfl⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.ofBijective _ ⟨e.injective, surj⟩)

private theorem degree_lt_of_outside {B : Set V} [Fintype B] [DecidableRel (G.induce B).Adj]
    (x : B) {y : V} (out : y ∉ B) (adj : G.Adj x.val y) :
    (G.induce B).degree x < G.degree x.val := by
  classical
  let e := neighborMap (G := G) B x
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_lt_of_injective_of_notMem e e.injective (b := ⟨y, adj⟩)
  rintro ⟨z, hz⟩
  have eq : z.val.val = y := congrArg (fun t : G.neighborSet x.val => t.val) hz
  exact out (eq ▸ z.val.property)

theorem minimum_two (R : ReducedRules G K Source) (tight : ∀ x, (K.lists x).card = G.degree x)
    (x : V) : 2 ≤ G.degree x := tight x ▸ R.two_options x

theorem port_degree_three (R : ReducedRules G K Source) (tight : ∀ x, (K.lists x).card = G.degree x)
    {d z : V} (p : R.port d z) : G.degree z = 3 := by
  have lo : 3 ≤ G.degree z := tight z ▸ R.port_options p (R.minimum_two tight z)
  exact le_antisymm (R.subcubic z) lo

private theorem common_source_of_walks (R : ReducedRules G K Source)
    {W : Type*} {H : SimpleGraph W} (label : W → V)
    (preserve : ∀ ⦃x y⦄, H.Adj x y → G.Adj (label x) (label y))
    (connected : H.Preconnected) (start : W) (hs : ∀ x, ∃ q, R.support (label x) q) :
    ∃ q, ∀ x, R.support (label x) q := by
  classical
  let src (x : W) : Source := Classical.choose (hs x)
  have provided (x : W) : R.support (label x) (src x) := Classical.choose_spec (hs x)
  have along {x y : W} (p : H.Walk x y) : src x = src y := by
    induction p with
    | nil => rfl
    | @cons x y z adj p ih =>
      exact (R.common_support (preserve adj) (provided x) (provided y)).trans ih
  refine ⟨src start, fun x => ?_⟩
  obtain ⟨p⟩ := connected x start
  exact (along p) ▸ provided x

private theorem small_complete {W : Type*} [Fintype W] (A : SimpleGraph W)
    [DecidableRel A.Adj] (small : Fintype.card W ≤ 3) (degrees : ∀ v, A.degree v = 2) :
    ∀ ⦃u v : W⦄, u ≠ v → A.Adj u v := by
  classical
  intro u v different
  have incl : A.neighborFinset u ⊆ Finset.univ.erase u := by
    intro x hx
    exact Finset.mem_erase.mpr
      ⟨(A.ne_of_adj ((A.mem_neighborFinset u x).mp hx)).symm, Finset.mem_univ _⟩
  have bound : (Finset.univ.erase u).card ≤ (A.neighborFinset u).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      A.card_neighborFinset_eq_degree, degrees u]
    omega
  have hEq := Finset.eq_of_subset_of_card_le incl bound
  exact (A.mem_neighborFinset u v).mp (hEq.symm ▸
    Finset.mem_erase.mpr ⟨different.symm, Finset.mem_univ v⟩)

theorem no_two_regular_component (R : ReducedRules G K Source)
    (tight : ∀ x, (K.lists x).card = G.degree x)
    (hConn : G.Connected) (allTwo : ∀ x, G.degree x = 2) : False := by
  classical
  have usual (x : V) : x ∉ R.contracted := by
    intro hx
    obtain ⟨z, p⟩ := R.marked_port x hx (allTwo x)
    have three := R.port_degree_three tight p
    rw [allTwo z] at three
    contradiction
  obtain ⟨a⟩ := hConn.nonempty
  obtain ⟨q, supported⟩ := R.common_source_of_walks (H := G) id (fun {_ _} h => h) hConn.preconnected a
    (fun x => R.support_of_tight_two x (usual x) (allTwo x) ((tight x).trans (allTwo x)))
  let e (x : V) : {v // R.support v q} := ⟨x, supported x⟩
  have emb : Function.Injective e := fun _ _ he => congrArg (fun t : {v // R.support v q} => t.val) he
  have size : Fintype.card V ≤ 3 := by
    have hN := Nat.card_le_card_of_injective e emb
    rw [← Nat.card_eq_fintype_card (α := V)]
    exact hN.trans (R.support_card q)
  have hn : (G.neighborFinset a).card = 2 := (G.card_neighborFinset_eq_degree a).trans (allTwo a)
  obtain ⟨b, c, different, he⟩ := Finset.card_eq_two.mp hn
  have ab : G.Adj a b := (G.mem_neighborFinset a b).mp (he ▸ (by simp : b ∈ ({b,c} : Finset V)))
  have ac : G.Adj a c := (G.mem_neighborFinset a c).mp (he ▸ (by simp : c ∈ ({b,c} : Finset V)))
  exact R.no_supported_triangle (supported b) (supported c) (usual a)
    (small_complete G size allTwo different) (G.adj_symm ac) ab

/-- A two-regular leaf block of a tight component consists of four ordinary
vertices. The interior is joined to a common marked vertex before reduction. -/
theorem leaf_has_four_ordinary (R : ReducedRules G K Source)
    (tight : ∀ x, (K.lists x).card = G.degree x)
    (connected : G.Preconnected) {w : V} {S : Set V} (side : LeafSide G w S)
    (proper : insert w S ≠ Set.univ) [Fintype ↥(insert w S)]
    [DecidableRel (G.induce (insert w S)).Adj]
    (degrees : ∀ x : ↥(insert w S), (G.induce (insert w S)).degree x = 2) :
    Fintype.card ↥(insert w S) = 4 ∧ ∀ x ∈ insert w S, x ∉ R.contracted := by
  classical
  let B : Set V := insert w S
  let A := G.induce B
  let center : B := ⟨w, Or.inl rfl⟩
  have inside (x : V) (hx : x ∈ S) (y : V) (adj : G.Adj x y) : y ∈ B := by
    rcases side.edge_ends hx adj with hy | he
    · exact Or.inr hy
    · exact Or.inl he
  have interiorDegree (x : V) (hx : x ∈ S) : G.degree x = 2 :=
    (degree_eq_inside (⟨x, Or.inr hx⟩ : B) (inside x hx)).symm.trans (degrees ⟨x, Or.inr hx⟩)
  have outside : ∃ b : V, b ∉ B := by
    by_contra! h
    exact proper (Set.eq_univ_of_forall h)
  obtain ⟨outer, ho⟩ := outside
  obtain ⟨a, ha, b, hb, hab⟩ :=
    DP.Cover.boundary_edge connected (show B.Nonempty from ⟨w, center.property⟩) ho
  have aw : a = w := ha.resolve_right (fun hx => hb (inside a hx b hab))
  have extAdj : G.Adj w b := aw ▸ hab
  have centerDegree : G.degree w = 3 := by
    have lo := degree_lt_of_outside center hb extAdj
    have inner : A.degree center = 2 := degrees center
    have high := R.subcubic w
    change A.degree center < G.degree w at lo
    rw [inner] at lo
    omega
  have centerOrdinary : w ∉ R.contracted := by
    intro hw
    have up := R.contracted_degree w hw
    omega
  have portOnlyCenter {x z : V} (hx : x ∈ S) (p : R.port x z) : z = w := by
    have inB := inside x hx z (R.port_adj p)
    refine inB.resolve_right fun hz => ?_
    have d2 := interiorDegree z hz
    have d3 := R.port_degree_three tight p
    omega
  have innerOrdinary (x : V) (hx : x ∈ S) : x ∉ R.contracted := by
    intro marked
    obtain ⟨port, p⟩ := R.marked_port x marked (interiorDegree x hx)
    have pp : R.port x w := portOnlyCenter hx p ▸ p
    let bx : B := ⟨x, Or.inr hx⟩
    have inN : bx ∈ A.neighborFinset center :=
      (A.mem_neighborFinset center bx).mpr (G.adj_symm (R.port_adj pp))
    have existsY : ((A.neighborFinset center).erase bx).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem inN, A.card_neighborFinset_eq_degree, degrees center]
      decide
    obtain ⟨y, hy⟩ := existsY
    have hyNe : y.val ≠ x := fun he => (Finset.mem_erase.mp hy).1 (Subtype.ext he)
    have hwy : G.Adj w y.val := (A.mem_neighborFinset center y).mp (Finset.mem_erase.mp hy).2
    have hyInside : y.val ∈ S := y.property.resolve_left (G.ne_of_adj hwy).symm
    by_cases hc : y.val ∈ R.contracted
    · obtain ⟨z, hz⟩ := R.marked_port y.val hc (interiorDegree y.val hyInside)
      have py : R.port y.val w := portOnlyCenter hyInside hz ▸ hz
      exact hyNe (R.unique_port py pp)
    · obtain ⟨q, hq⟩ := R.support_of_tight_two y.val hc (interiorDegree y.val hyInside)
        ((tight y.val).trans (interiorDegree y.val hyInside))
      exact R.no_port_near_support pp hwy hq
  have hAll (x : V) (hx : x ∈ B) : x ∉ R.contracted := hx.elim
    (fun he => he.symm ▸ centerOrdinary) (innerOrdinary x)
  have insideConn : (G.induce S).Preconnected := by
    have eq : B \ ({w} : Set V) = S := by
      ext x
      constructor
      · rintro ⟨hx,hNe⟩
        exact hx.resolve_left (fun e => hNe e)
      · intro hx
        exact ⟨Or.inr hx, fun e => side.boundary_not_mem (e ▸ hx)⟩
    exact eq ▸ side.deletion_preconnected w center.property
  obtain ⟨insideRoot, hi⟩ := side.nonempty
  obtain ⟨q, witness⟩ := R.common_source_of_walks (G := G) (H := G.induce S) Subtype.val
    (fun {_ _} h => h) insideConn ⟨insideRoot, hi⟩ (fun x =>
      R.support_of_tight_two x.val (innerOrdinary x.val x.property)
        (interiorDegree x.val x.property) ((tight x.val).trans (interiorDegree x.val x.property)))
  let e (x : S) : {v // R.support v q} := ⟨x.val, witness x⟩
  have noextras : Nat.card ↥S ≤ 3 :=
    (Nat.card_le_card_of_injective e (fun _ _ he =>
      Subtype.ext (congrArg (fun t : {v // R.support v q} => t.val) he))).trans
      (R.support_card q)
  have size : Fintype.card B = Nat.card ↥S + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_insert_of_notMem side.boundary_not_mem
  have bottom : 2 < Fintype.card B := by
    have hb := A.degree_lt_card_verts center
    rwa [degrees center] at hb
  have atLeast : 2 ≤ Nat.card ↥S := by omega
  by_cases ord : Fintype.card B = 3
  · have adjAll := small_complete A ord.le degrees
    have hn : (A.neighborFinset center).card = 2 :=
      (A.card_neighborFinset_eq_degree center).trans (degrees center)
    obtain ⟨y, z, different, he⟩ := Finset.card_eq_two.mp hn
    have cwY : G.Adj w y.val :=
      (A.mem_neighborFinset center y).mp (he ▸ (by simp : y ∈ ({y,z} : Finset B)))
    have cwZ : G.Adj w z.val :=
      (A.mem_neighborFinset center z).mp (he ▸ (by simp : z ∈ ({y,z} : Finset B)))
    have yS : y.val ∈ S := y.property.resolve_left (G.ne_of_adj cwY).symm
    have zS : z.val ∈ S := z.property.resolve_left (G.ne_of_adj cwZ).symm
    exact (R.no_supported_triangle (witness ⟨y.val, yS⟩) (witness ⟨z.val, zS⟩)
      centerOrdinary (adjAll different) (G.adj_symm cwZ) cwY).elim
  · change Fintype.card B = 4 ∧ _
    exact ⟨by omega, hAll⟩

end Casselgren.ReducedRules
