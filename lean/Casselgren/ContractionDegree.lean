import Casselgren.ContractionGeometry

namespace Casselgren.Contraction

universe u

variable {V : Type u} {G : SimpleGraph V} {P : Set V}

noncomputable def edgeStart {r s : Vertex G P} (h : (graph G P).Adj r s) : V :=
  (graph_adj.mp h).choose

noncomputable def edgeEnd {r s : Vertex G P} (h : (graph G P).Adj r s) : V :=
  (graph_adj.mp h).choose_spec.choose

theorem edge_witness {r s : Vertex G P} (h : (graph G P).Adj r s) :
    represents r (edgeStart h) ∧ represents s (edgeEnd h) ∧ G.Adj (edgeStart h) (edgeEnd h) :=
  (graph_adj.mp h).choose_spec.choose_spec

theorem ordinary_start {v : Ordinary G P} {r : Vertex G P}
    (e : (graph G P).Adj (.inl v) r) : edgeStart e = v.val := (edge_witness e).1

theorem ordinary_boundary {v : Ordinary G P} {r : Vertex G P}
    (e : (graph G P).Adj (.inl v) r) : G.Adj v.val (edgeEnd e) :=
  ordinary_start e ▸ (edge_witness e).2.2

/-- The marked port of a contracted vertex can meet only an ordinary
vertex. -/
def port : Vertex G P → Vertex G P → Prop
  | .inr i, .inl v => G.Adj i.val.val v.val
  | _, _ => False

theorem port_adj {d z : Vertex G P} (h : port d z) : (graph G P).Adj d z := by
  cases d with
  | inl _ => exact False.elim h
  | inr i =>
    cases z with
    | inl v => exact ⟨i.val.val, v.val, Or.inl rfl, rfl, h⟩
    | inr _ => exact False.elim h

theorem port_ordinary {d z : Vertex G P} (h : port d z) : z ∉ contracted G P := by
  cases d with
  | inl _ => exact False.elim h
  | inr _ =>
    cases z with
    | inl v => exact ordinary_not_contracted v
    | inr _ => exact False.elim h

theorem unique_port (sep : FourSeparated G P) {d e z : Vertex G P}
    (hd : port d z) (he : port e z) : d = e := by
  cases d with
  | inl _ => exact False.elim hd
  | inr d =>
    cases e with
    | inl _ => exact False.elim he
    | inr e =>
      cases z with
      | inl w => exact congrArg Sum.inr (Subtype.ext (Subtype.ext
          (same_mark_of_shared_neighbor sep d.val.property.1 e.val.property.1
            (G.adj_symm hd) (G.adj_symm he))))
      | inr _ => exact False.elim hd

section Degrees

variable [Fintype V] [DecidableRel G.Adj]

theorem degree_ordinary_le (lo : Subcubic G) (sep : FourSeparated G P) (v : Ordinary G P) :
    (graph G P).degree (.inl v) ≤ G.degree v.val := by
  classical
  let toNeighbor : (graph G P).neighborSet (.inl v) → G.neighborSet v.val :=
    fun z => ⟨edgeEnd z.property, ordinary_boundary z.property⟩
  have inj : Function.Injective toNeighbor := by
    intro x y h
    have same : edgeEnd x.property = edgeEnd y.property := congrArg Subtype.val h
    exact Subtype.ext (represents_unique lo sep (edge_witness x.property).2.1
      (same.symm ▸ (edge_witness y.property).2.1))
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_le_of_injective toNeighbor inj

theorem degree_ordinary_with_source_le (lo : Subcubic G) (sep : FourSeparated G P)
    (v : Ordinary G P) (q : Source G P) (hq : G.Adj v.val q.val) :
    (graph G P).degree (.inl v) ≤ 2 := by
  classical
  let B := (G.neighborFinset v.val).erase q.val
  let toNeighbor : (graph G P).neighborSet (.inl v) → B :=
    fun z => ⟨edgeEnd z.property, Finset.mem_erase.mpr ⟨
      fun eq => represents_not_source sep ((edge_witness z.property).2.1) (eq.symm ▸ q.property),
      (G.mem_neighborFinset _ _).mpr (ordinary_boundary z.property)⟩⟩
  have inj : Function.Injective toNeighbor := by
    intro x y h
    have same : edgeEnd x.property = edgeEnd y.property := congrArg Subtype.val h
    exact Subtype.ext (represents_unique lo sep (edge_witness x.property).2.1
      (same.symm ▸ (edge_witness y.property).2.1))
  have counted := Fintype.card_le_of_injective toNeighbor inj
  simp only [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_coe] at counted
  have hq' := (G.mem_neighborFinset v.val q.val).mpr hq
  rw [show B.card = G.degree v.val - 1 by
    change ((G.neighborFinset v.val).erase q.val).card = _
    rw [Finset.card_erase_of_mem hq', G.card_neighborFinset_eq_degree]] at counted
  have low := lo v.val
  omega

private theorem neighbor_equal_of_same_port (lo : Subcubic G) (sep : FourSeparated G P)
    (i : Active G P) {r s : Vertex G P} (er : (graph G P).Adj (.inr i) r)
    (es : (graph G P).Adj (.inr i) s) (same : edgeStart er = edgeStart es) : r = s := by
  have outsideR := represented_outside_active lo sep ((graph G P).ne_of_adj er).symm
    (edge_witness er).2.1
  have outsideS := represented_outside_active lo sep ((graph G P).ne_of_adj es).symm
    (edge_witness es).2.1
  have sameEnd := (selected i.val).unique_exterior_neighbor lo
    (edge_witness er).1 outsideR outsideS (edge_witness er).2.2 (same.symm ▸ (edge_witness es).2.2)
  exact represents_unique lo sep (edge_witness er).2.1 (sameEnd.symm ▸ (edge_witness es).2.1)

theorem degree_active_le (lo : Subcubic G) (sep : FourSeparated G P) (i : Active G P) :
    (graph G P).degree (.inr i) ≤ 2 := by
  classical
  let flag : (graph G P).neighborSet (.inr i) → Bool :=
    fun z => decide (edgeStart z.property = i.val.val)
  have inj : Function.Injective flag := by
    intro x y same
    have hx := (edge_witness x.property).1
    have hy := (edge_witness y.property).1
    have portSame : edgeStart x.property = edgeStart y.property := by
      change edgeStart x.property = i.val.val ∨ edgeStart x.property = (selected i.val).x at hx
      change edgeStart y.property = i.val.val ∨ edgeStart y.property = (selected i.val).x at hy
      rcases hx with a | a <;> rcases hy with b | b
      · exact a.trans b.symm
      · simp [flag, a, b, Ne.symm (selected i.val).p_ne_x] at same
      · simp [flag, a, b, Ne.symm (selected i.val).p_ne_x] at same
      · exact a.trans b.symm
    exact Subtype.ext (neighbor_equal_of_same_port lo sep i x.property y.property portSame)
  simpa only [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_bool] using
    Fintype.card_le_of_injective flag inj

theorem degree_shared_le (lo : Subcubic G) (sep : FourSeparated G P)
    (v : Ordinary G P) {i : Index G P} (shared : (selected i).SharedOutside v.val) :
    (graph G P).degree (.inl v) ≤ 1 := by
  classical
  rw [← (graph G P).card_neighborFinset_eq_degree]
  apply Finset.card_le_one.mpr
  intro r hr s hs
  have er := ((graph G P).mem_neighborFinset _ r).mp hr
  have es := ((graph G P).mem_neighborFinset _ s).mp hs
  have inactive : ¬ active i := fun h => h ⟨v.val, shared⟩
  have origR := represented_outside_inactive lo sep inactive (edge_witness er).2.1
  have origS := represented_outside_inactive lo sep inactive (edge_witness es).2.1
  have same := (selected i).shared_outside_unique_remaining_neighbor lo shared origR origS
    (ordinary_boundary er) (ordinary_boundary es)
  exact represents_unique lo sep (edge_witness er).2.1 (same.symm ▸ (edge_witness es).2.1)

theorem marked_start_implies_port (lo : Subcubic G) (sep : FourSeparated G P)
    {i : Active G P} {z : Vertex G P} (e : (graph G P).Adj (.inr i) z)
    (marked : edgeStart e = i.val.val) : port (.inr i) z := by
  have w := edge_witness e
  cases z with
  | inl v =>
    have normal : edgeEnd e = v.val := w.2.1
    change G.Adj i.val.val v.val
    exact marked ▸ (normal ▸ w.2.2)
  | inr j =>
    have e_ne : i ≠ j := fun he => (graph G P).ne_of_adj e (congrArg Sum.inr he)
    have ne : i.val.val ≠ j.val.val := fun h => e_ne (Subtype.ext (Subtype.ext h))
    have hit := (selected i.val).edge_between_diamonds (selected j.val) lo sep
      i.val.property.1 j.val.property.1 ne
      ((MarkedDiamond.mem_vertices _).mpr (w.1.imp_right Or.inl))
      ((MarkedDiamond.mem_vertices _).mpr (w.2.1.imp_right Or.inl)) w.2.2
    exact False.elim ((selected i.val).p_ne_x (marked.symm.trans hit.1))

theorem marked_port_of_degree_two (lo : Subcubic G) (sep : FourSeparated G P) (i : Active G P)
    (degree : (graph G P).degree (.inr i) = 2) : ∃ z, port (.inr i) z := by
  by_contra absent
  have far {z : Vertex G P} (e : (graph G P).Adj (.inr i) z) :
      edgeStart e = (selected i.val).x :=
    ((edge_witness e).1).resolve_left (fun m => absent ⟨z, marked_start_implies_port lo sep e m⟩)
  have few : ((graph G P).neighborFinset (.inr i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    have er := ((graph G P).mem_neighborFinset _ r).mp hr
    have es := ((graph G P).mem_neighborFinset _ s).mp hs
    exact neighbor_equal_of_same_port lo sep i er es ((far er).trans (far es).symm)
  rw [(graph G P).card_neighborFinset_eq_degree, degree] at few
  omega

theorem subcubic_reduced (lo : Subcubic G) (sep : FourSeparated G P) :
    Subcubic (graph G P) := by
  intro v
  cases v with
  | inl v => exact (degree_ordinary_le lo sep v).trans (lo _)
  | inr v => exact (degree_active_le lo sep v).trans (by decide)

theorem clique_free_reduced (lo : Subcubic G) (sep : FourSeparated G P)
    (free : G.CliqueFree 4) : (graph G P).CliqueFree 4 := by
  classical
  intro s clique
  have all_ordinary (v : Vertex G P) (hv : v ∈ s) : ∃ w : Ordinary G P, v = .inl w := by
    cases v with
    | inl w => exact ⟨w, rfl⟩
    | inr i =>
      have sub : s.erase (.inr i) ⊆ (graph G P).neighborFinset (.inr i) := by
        intro x hx
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx
        exact ((graph G P).mem_neighborFinset _ _).mpr
          (clique.isClique hv hm (Ne.symm hne))
      have count := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem hv, clique.card_eq, (graph G P).card_neighborFinset_eq_degree] at count
      have bound := degree_active_le lo sep i
      omega
  apply free (s.image representative)
  refine ⟨?_, by rw [Finset.card_image_of_injective _ representative_injective, clique.card_eq]⟩
  intro v hv w hw hne
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
  have edge := clique.isClique ha hb (fun e => hne (congrArg representative e))
  obtain ⟨av, rfl⟩ := all_ordinary a ha
  obtain ⟨bv, rfl⟩ := all_ordinary b hb
  exact (ordinary_adj av bv).mp edge

end Degrees

end Casselgren.Contraction
