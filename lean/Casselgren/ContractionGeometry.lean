import Casselgren.DiamondStructure

/-!
The graph obtained by contracting the two tips of each marked diamond
with separate outside edges, deleting the other diamonds, and deleting
the marked vertices that are not diamond tips.
-/

namespace Casselgren.Contraction

universe u

variable {V : Type u}

def tips (G : SimpleGraph V) (P : Set V) : Set V :=
  {p | p ∈ P ∧ Nonempty (MarkedDiamond G p)}

def sources (G : SimpleGraph V) (P : Set V) : Set V :=
  {p | p ∈ P ∧ ¬ Nonempty (MarkedDiamond G p)}

abbrev Index (G : SimpleGraph V) (P : Set V) := ↥(tips G P)

abbrev Source (G : SimpleGraph V) (P : Set V) := ↥(sources G P)

noncomputable def selected {G : SimpleGraph V} {P : Set V} (i : Index G P) :
    MarkedDiamond G i.val := Classical.choice i.property.2

def ordinary (G : SimpleGraph V) (P : Set V) : Set V :=
  {u | u ∉ P ∧ ∀ i : Index G P, u ∉ (selected i).vertices}

abbrev Ordinary (G : SimpleGraph V) (P : Set V) := ↥(ordinary G P)

def active {G : SimpleGraph V} {P : Set V} (i : Index G P) : Prop :=
  ¬ ∃ w, (selected i).SharedOutside w

abbrev Active (G : SimpleGraph V) (P : Set V) := {i : Index G P // active i}

abbrev Vertex (G : SimpleGraph V) (P : Set V) := Ordinary G P ⊕ Active G P

variable {G : SimpleGraph V} {P : Set V}

def represents : Vertex G P → V → Prop
  | .inl v, u => u = v.val
  | .inr i, u => (selected i.val).IsTip u

def representative : Vertex G P → V
  | .inl v => v.val
  | .inr i => i.val.val

def contracted (G : SimpleGraph V) (P : Set V) : Set (Vertex G P) :=
  Set.range Sum.inr

@[simp] theorem ordinary_not_contracted (v : Ordinary G P) :
    (Sum.inl v : Vertex G P) ∉ contracted G P := by
  simp [contracted]

@[simp] theorem active_contracted (i : Active G P) :
    (Sum.inr i : Vertex G P) ∈ contracted G P := ⟨i, rfl⟩

theorem representative_injective :
    Function.Injective (representative : Vertex G P → V) := by
  intro y z eq
  cases y with
  | inl y =>
    cases z with
    | inl z => exact congrArg Sum.inl (Subtype.ext eq)
    | inr z =>
      change y.val = z.val.val at eq
      exact False.elim (y.property.1 (eq.symm ▸ z.val.property.1))
  | inr y =>
    cases z with
    | inl z =>
      change y.val.val = z.val at eq
      exact False.elim (z.property.1 (eq ▸ y.val.property.1))
    | inr z => exact congrArg Sum.inr (Subtype.ext (Subtype.ext eq))

noncomputable instance vertexFintype (G : SimpleGraph V) (P : Set V) [Finite V] :
    Fintype (Vertex G P) := by
  let _ : Finite (Vertex G P) := Finite.of_injective representative representative_injective
  exact Fintype.ofFinite _

theorem source_not_marked_tip (q : Source G P) (i : Index G P) : q.val ≠ i.val := by
  intro eq
  exact q.property.2 (eq.symm ▸ i.property.2)

theorem source_not_on_diamond (sep : FourSeparated G P) (q : Source G P) (i : Index G P) :
    q.val ∉ (selected i).vertices := by
  intro member
  exact source_not_marked_tip q i
    ((selected i).only_mark sep i.property.1 member q.property.1)

theorem source_no_diamond_edge (sep : FourSeparated G P) (q : Source G P) (i : Index G P)
    {u : V} (hu : u ∈ (selected i).vertices) : ¬ G.Adj u q.val := by
  intro e
  exact source_not_marked_tip q i
    ((selected i).no_other_mark_adjacent sep i.property.1 hu q.property.1 e)

theorem vertex_cases (v : V) :
    v ∈ sources G P ∨ (∃ i : Index G P, v ∈ (selected i).vertices) ∨ v ∈ ordinary G P := by
  by_cases hq : v ∈ sources G P
  · exact Or.inl hq
  by_cases hd : ∃ i : Index G P, v ∈ (selected i).vertices
  · exact Or.inr (Or.inl hd)
  refine Or.inr (Or.inr ⟨?_, fun i hv => hd ⟨i, hv⟩⟩)
  intro hm
  have existsD : Nonempty (MarkedDiamond G v) := by
    by_contra no
    exact hq ⟨hm, no⟩
  exact hd ⟨⟨v, hm, existsD⟩, (MarkedDiamond.mem_vertices _).mpr (Or.inl rfl)⟩

theorem represents_not_source {r : Vertex G P} {u : V} (sep : FourSeparated G P)
    (hu : represents r u) : u ∉ sources G P := by
  intro hq
  cases r with
  | inl v =>
    change u = v.val at hu
    subst u
    exact v.property.1 hq.1
  | inr i =>
    exact source_not_on_diamond sep ⟨u, hq⟩ i.val
      ((MarkedDiamond.mem_vertices _).mpr (hu.imp_right Or.inl))

theorem selected_disjoint [Fintype V] [DecidableRel G.Adj]
    (lo : Subcubic G) (sep : FourSeparated G P) {i j : Index G P} (ne : i ≠ j) :
    Disjoint (selected i).vertices (selected j).vertices :=
  (selected i).disjoint_of_marks (selected j) lo sep i.property.1 j.property.1
    (fun eq => ne (Subtype.ext eq))

theorem unique_diamond_member [Fintype V] [DecidableRel G.Adj]
    (lo : Subcubic G) (sep : FourSeparated G P) {i j : Index G P} {u : V}
    (hi : u ∈ (selected i).vertices) (hj : u ∈ (selected j).vertices) : i = j := by
  by_contra ne
  exact Set.disjoint_left.mp (selected_disjoint lo sep ne) hi hj

theorem shared_ordinary (sep : FourSeparated G P) {i : Index G P} {w : V}
    (hw : (selected i).SharedOutside w) : w ∈ ordinary G P := by
  refine ⟨(selected i).shared_outside_unmarked sep i.property.1 hw, ?_⟩
  intro j
  by_cases e : i = j
  · subst j
    exact hw.1
  · exact (selected i).shared_outside_not_in_other (selected j) sep i.property.1 j.property.1
      (fun same => e (Subtype.ext same)) hw

theorem shared_index_unique (sep : FourSeparated G P) {i j : Index G P} {w : V}
    (hi : (selected i).SharedOutside w) (hj : (selected j).SharedOutside w) : i = j := by
  apply Subtype.ext
  exact same_mark_of_shared_neighbor sep i.property.1 j.property.1
    (G.adj_symm hi.2.1) (G.adj_symm hj.2.1)

theorem shared_no_source_edge (sep : FourSeparated G P) {i : Index G P} {w : V}
    (hw : (selected i).SharedOutside w) (q : Source G P) : ¬ G.Adj w q.val := by
  intro h
  exact source_not_marked_tip q i
    ((selected i).shared_outside_no_other_mark_neighbor sep i.property.1 hw q.property.1 h)

theorem unique_source_neighbor (sep : FourSeparated G P) {v : V} {q r : Source G P}
    (hq : G.Adj v q.val) (hr : G.Adj v r.val) : q = r :=
  Subtype.ext (same_mark_of_shared_neighbor sep q.property.1 r.property.1 hq hr)

theorem represents_unique [Fintype V] [DecidableRel G.Adj]
    (lo : Subcubic G) (sep : FourSeparated G P) {r s : Vertex G P} {u : V}
    (hr : represents r u) (hs : represents s u) : r = s := by
  cases r with
  | inl r =>
    cases s with
    | inl s => exact congrArg Sum.inl (Subtype.ext (hr.symm.trans hs))
    | inr s => exact False.elim (r.property.2 s.val
        (hr ▸ (MarkedDiamond.mem_vertices _).mpr (hs.imp_right Or.inl)))
  | inr r =>
    cases s with
    | inl s => exact False.elim (s.property.2 r.val
        (hs ▸ (MarkedDiamond.mem_vertices _).mpr (hr.imp_right Or.inl)))
    | inr s => exact congrArg Sum.inr (Subtype.ext
        (unique_diamond_member lo sep ((MarkedDiamond.mem_vertices _).mpr (hr.imp_right Or.inl))
           ((MarkedDiamond.mem_vertices _).mpr (hs.imp_right Or.inl))))

theorem no_edge_with_same_representative {r : Vertex G P} {u v : V}
    (hu : represents r u) (hv : represents r v) : ¬ G.Adj u v := by
  cases r with
  | inl r =>
    change u = r.val at hu
    change v = r.val at hv
    subst u
    subst v
    exact G.loopless.irrefl _
  | inr r =>
    change u = r.val.val ∨ u = (selected r.val).x at hu
    change v = r.val.val ∨ v = (selected r.val).x at hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.loopless.irrefl _
    · exact (selected r.val).no_tip_edge
    · exact fun e => (selected r.val).no_tip_edge (G.adj_symm e)
    · exact G.loopless.irrefl _

/-- Vertices are adjacent when an original edge joins their retained tips
or ordinary representatives. -/
def graph (G : SimpleGraph V) (P : Set V) : SimpleGraph (Vertex G P) where
  Adj r s := ∃ u v, represents r u ∧ represents s v ∧ G.Adj u v
  symm := ⟨fun {_ _} ⟨u, v, hr, hs, e⟩ => ⟨v, u, hs, hr, G.adj_symm e⟩⟩
  loopless := ⟨fun _ ⟨_, _, hu, hv, e⟩ => no_edge_with_same_representative hu hv e⟩

noncomputable instance graphDecidable (G : SimpleGraph V) (P : Set V) :
    DecidableRel (graph G P).Adj := Classical.decRel _

theorem graph_adj {r s : Vertex G P} :
    (graph G P).Adj r s ↔ ∃ u v, represents r u ∧ represents s v ∧ G.Adj u v :=
  Iff.rfl

@[simp] theorem ordinary_adj (v w : Ordinary G P) :
    (graph G P).Adj (.inl v) (.inl w) ↔ G.Adj v.val w.val := by
  constructor
  · rintro ⟨u, z, h, r, e⟩
    exact h ▸ (r ▸ e)
  · intro e
    exact ⟨v.val, w.val, rfl, rfl, e⟩

theorem unique_edge_representatives [Fintype V] [DecidableRel G.Adj]
    (lo : Subcubic G) (sep : FourSeparated G P) {r s : Vertex G P} {u v u' v' : V}
    (hu : represents r u) (hv : represents s v) (hu' : represents r u') (hv' : represents s v')
    (e : G.Adj u v) (e' : G.Adj u' v') : u = u' ∧ v = v' := by
  cases r with
  | inl r =>
    change u = r.val at hu
    change u' = r.val at hu'
    subst u
    subst u'
    cases s with
    | inl s => exact ⟨rfl, hv.trans hv'.symm⟩
    | inr s =>
      refine ⟨rfl, (selected s.val).unique_tip_at_ordinary_neighbor lo s.property
        (r.property.2 s.val) ((MarkedDiamond.mem_vertices _).mpr (hv.imp_right Or.inl))
        ((MarkedDiamond.mem_vertices _).mpr (hv'.imp_right Or.inl)) (G.adj_symm e) (G.adj_symm e')⟩
  | inr r =>
    cases s with
    | inl s =>
      change v = s.val at hv
      change v' = s.val at hv'
      subst v
      subst v'
      refine ⟨(selected r.val).unique_tip_at_ordinary_neighbor lo r.property
        (s.property.2 r.val) ((MarkedDiamond.mem_vertices _).mpr (hu.imp_right Or.inl))
        ((MarkedDiamond.mem_vertices _).mpr (hu'.imp_right Or.inl)) e e', rfl⟩
    | inr s =>
      have ne : r.val.val ≠ s.val.val := by
        intro eq
        have same : r = s := Subtype.ext (Subtype.ext eq)
        subst s
        exact no_edge_with_same_representative hu hv e
      have a := (selected r.val).edge_between_diamonds (selected s.val) lo sep
        r.val.property.1 s.val.property.1 ne ((MarkedDiamond.mem_vertices _).mpr (hu.imp_right Or.inl))
        ((MarkedDiamond.mem_vertices _).mpr (hv.imp_right Or.inl)) e
      have b := (selected r.val).edge_between_diamonds (selected s.val) lo sep
        r.val.property.1 s.val.property.1 ne ((MarkedDiamond.mem_vertices _).mpr (hu'.imp_right Or.inl))
        ((MarkedDiamond.mem_vertices _).mpr (hv'.imp_right Or.inl)) e'
      exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

theorem represented_outside_active [Fintype V] [DecidableRel G.Adj]
    (lo : Subcubic G) (sep : FourSeparated G P) {i : Active G P} {r : Vertex G P}
    (ne : r ≠ .inr i) {u : V} (hu : represents r u) : u ∉ (selected i.val).vertices := by
  intro member
  cases r with
  | inl r =>
    change u = r.val at hu
    subst u
    exact r.property.2 i.val member
  | inr r =>
    have same := unique_diamond_member lo sep
      ((MarkedDiamond.mem_vertices _).mpr (hu.imp_right Or.inl)) member
    exact ne (congrArg Sum.inr (Subtype.ext same))

theorem represented_outside_inactive [Fintype V] [DecidableRel G.Adj]
    (lo : Subcubic G) (sep : FourSeparated G P) {i : Index G P}
    (gone : ¬ active i) {r : Vertex G P} {u : V} (hu : represents r u) :
    u ∉ (selected i).vertices := by
  intro member
  cases r with
  | inl r =>
    change u = r.val at hu
    subst u
    exact r.property.2 i member
  | inr r =>
    have same := unique_diamond_member lo sep
      ((MarkedDiamond.mem_vertices _).mpr (hu.imp_right Or.inl)) member
    exact gone (same ▸ r.property)

end Casselgren.Contraction
