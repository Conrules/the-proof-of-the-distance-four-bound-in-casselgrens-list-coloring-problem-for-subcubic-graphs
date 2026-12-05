import Casselgren.ContractionLists
import Casselgren.ReducedRules

namespace Casselgren.Contraction

universe u v

variable {V : Type u} {Color : Type v} [DecidableEq Color]
variable {G : SimpleGraph V} {P : Set V} {L : V → Finset Color}
variable [Fintype V] [DecidableRel G.Adj]

/-- Ordinary quotient vertices are supported by their precolored marked
neighbors. A surviving diamond has no such support. -/
def support : Vertex G P → Source G P → Prop
  | .inl n, q => G.Adj n.val q.val
  | .inr _, _ => False

namespace Plan

variable (plan : Plan G P L) (lo : Subcubic G) (sep : FourSeparated G P)

/-- Original edges induce the color conflicts of the quotient cover. -/
def conflict (r : Vertex G P) (c : Color) (s : Vertex G P) (d : Color) : Prop :=
  ∃ u v, represents r u ∧ represents s v ∧ G.Adj u v ∧
    plan.value r c u = plan.value s d v

noncomputable def cover : DP.Cover (graph G P) Color where
  lists := plan.lists
  conflict := plan.conflict
  symm := by
    rintro r c s d ⟨u, v, hu, hv, e, eq⟩
    exact ⟨v, u, hv, hu, G.adj_symm e, eq.symm⟩
  edge := by
    rintro r c s d ⟨u, v, hu, hv, e, _⟩
    exact ⟨u, v, hu, hv, e⟩
  matching := by
    rintro r c s d t _ hd ht ⟨u, v, hu, hv, e, eq⟩ ⟨u', v', hu', hv', e', eq'⟩
    obtain ⟨rfl, rfl⟩ := unique_edge_representatives lo sep hu hv hu' hv' e e'
    exact plan.value_injective_at_representative hv hd ht (eq.symm.trans eq')

omit [Fintype V] [DecidableRel G.Adj] in
theorem two_options (sizes : ExactListSizes P L) (r : Vertex G P) :
    2 ≤ (plan.lists r).card := by
  cases r with
  | inl n => exact plan.ordinaryList_card sizes n
  | inr i => exact le_of_eq (plan.pair i.val).ids_card.symm

theorem feasible (sizes : ExactListSizes P L) : (plan.cover lo sep).DegreeFeasible := by
  intro r
  change (graph G P).degree r ≤ (plan.lists r).card
  have enough := plan.two_options sizes r
  cases r with
  | inl n =>
    by_cases sh : HasShared (G := G) (P := P) n.val
    · obtain ⟨_, h⟩ := sh
      have low := degree_shared_le lo sep n h
      omega
    by_cases so : HasSource (G := G) (P := P) n.val
    · obtain ⟨q, h⟩ := so
      exact (degree_ordinary_with_source_le lo sep n q h).trans enough
    have full := plan.ordinaryList_full sizes n sh so
    change (graph G P).degree (.inl n) ≤ (plan.ordinaryList n).card
    rw [full]
    exact (degree_ordinary_le lo sep n).trans (lo n.val)
  | inr i => exact (degree_active_le lo sep i).trans enough

include lo sep in
theorem port_options (sizes : ExactListSizes P L) {d z : Vertex G P}
    (port_dz : port d z) (deg : 2 ≤ (graph G P).degree z) : 3 ≤ (plan.lists z).card := by
  cases d with
  | inl _ => exact False.elim port_dz
  | inr i =>
    cases z with
    | inr _ => exact False.elim port_dz
    | inl n =>
      have sh : ¬ HasShared (G := G) (P := P) n.val := by
        rintro ⟨_, h⟩
        have low := degree_shared_le lo sep n h
        omega
      have so : ¬ HasSource (G := G) (P := P) n.val := by
        rintro ⟨q, h⟩
        exact source_not_marked_tip q i.val (same_mark_of_shared_neighbor sep
          q.property.1 i.val.property.1 h (G.adj_symm port_dz))
      exact le_of_eq (plan.ordinaryList_full sizes n sh so).symm

include lo sep in
theorem support_of_tight_two (sizes : ExactListSizes P L) {r : Vertex G P}
    (normal : r ∉ contracted G P) (deg : (graph G P).degree r = 2)
    (tight : (plan.lists r).card = 2) : ∃ q, support r q := by
  cases r with
  | inr i => exact False.elim (normal (active_contracted i))
  | inl n =>
    have sh : ¬ HasShared (G := G) (P := P) n.val := by
      rintro ⟨_, h⟩
      have low := degree_shared_le lo sep n h
      omega
    by_contra absent
    have so : ¬ HasSource (G := G) (P := P) n.val := absent
    have full := plan.ordinaryList_full sizes n sh so
    change (plan.ordinaryList n).card = 2 at tight
    omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem ordinary_conflict {r s : Vertex G P}
    (hr : r ∉ contracted G P) (hs : s ∉ contracted G P) {c d : Color} :
    plan.conflict r c s d ↔ (graph G P).Adj r s ∧ c = d := by
  cases r with
  | inr i => exact False.elim (hr (active_contracted i))
  | inl n =>
    cases s with
    | inr i => exact False.elim (hs (active_contracted i))
    | inl m =>
      constructor
      · rintro ⟨u, v, hu, hv, e, eq⟩
        exact ⟨⟨u, v, hu, hv, e⟩, eq⟩
      · rintro ⟨⟨u, v, hu, hv, e⟩, eq⟩
        exact ⟨u, v, hu, hv, e, eq⟩

end Plan

omit [Fintype V] [DecidableRel G.Adj] in
theorem common_support (sep : FourSeparated G P) {a b : Vertex G P} {q t : Source G P}
    (adj : (graph G P).Adj a b) (aq : support a q) (bt : support b t) : q = t := by
  cases a with
  | inr _ => exact False.elim aq
  | inl a =>
    cases b with
    | inr _ => exact False.elim bt
    | inl b =>
      exact Subtype.ext (same_mark_of_three_edges sep q.property.1 t.property.1
        (G.adj_symm aq) ((ordinary_adj a b).mp adj) bt)

theorem support_card (lo : Subcubic G) (q : Source G P) :
    Nat.card {r : Vertex G P // support r q} ≤ 3 := by
  let toNeighbor (r : {r : Vertex G P // support r q}) : G.neighborSet q.val :=
    ⟨representative r.val, by
      have h := r.property
      rcases r with ⟨a | a, h⟩
      · exact G.adj_symm h
      · exact False.elim h⟩
  have inj : Function.Injective toNeighbor := fun _ _ eq =>
    Subtype.ext (representative_injective (congrArg Subtype.val eq))
  have count := Nat.card_le_card_of_injective toNeighbor inj
  rw [Nat.card_eq_fintype_card (α := G.neighborSet q.val),
    SimpleGraph.card_neighborSet_eq_degree] at count
  exact count.trans (lo q.val)

omit [Fintype V] [DecidableRel G.Adj] in
theorem no_supported_triangle (free : G.CliqueFree 4) {a b c : Vertex G P} {q : Source G P}
    (aq : support a q) (bq : support b q) (normal : c ∉ contracted G P)
    (ab : (graph G P).Adj a b) (bc : (graph G P).Adj b c) (ca : (graph G P).Adj c a) :
    False := by
  cases a with
  | inr _ => exact aq
  | inl a =>
    cases b with
    | inr _ => exact bq
    | inl b =>
      cases c with
      | inr i => exact normal (active_contracted i)
      | inl c =>
        have ne : q.val ≠ c.val := fun eq => c.property.1 (eq ▸ q.property.1)
        obtain ⟨D, _⟩ := MarkedDiamond.of_five_edges free (G.adj_symm aq) (G.adj_symm bq)
          ((ordinary_adj c a).mp ca) (G.adj_symm ((ordinary_adj b c).mp bc))
          ((ordinary_adj a b).mp ab) ne
        exact q.property.2 ⟨D⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem no_port_near_support (sep : FourSeparated G P)
    {d z y : Vertex G P} {q : Source G P}
    (port_dz : port d z) (zy : (graph G P).Adj z y) (yq : support y q) : False := by
  cases d with
  | inl _ => exact port_dz
  | inr i =>
    cases z with
    | inr _ => exact port_dz
    | inl z =>
      cases y with
      | inr _ => exact yq
      | inl y =>
        exact source_not_marked_tip q i.val (same_mark_of_three_edges sep
          i.val.property.1 q.property.1 port_dz ((ordinary_adj z y).mp zy) yq).symm

/-- The reduction yields every local rule required by the subsequent
correspondence-coloring argument. -/
noncomputable def reducedRules (plan : Plan G P L) (sizes : ExactListSizes P L)
    (free : G.CliqueFree 4) (lo : Subcubic G) (sep : FourSeparated G P) :
    ReducedRules (graph G P) (plan.cover lo sep) (Source G P) where
  contracted := contracted G P
  port := port
  support := support
  subcubic := subcubic_reduced lo sep
  cliqueFree := clique_free_reduced lo sep free
  feasible := plan.feasible lo sep sizes
  two_options := plan.two_options sizes
  contracted_degree := by
    rintro r ⟨i, rfl⟩
    exact degree_active_le lo sep i
  marked_port := by
    rintro r ⟨i, rfl⟩
    exact marked_port_of_degree_two lo sep i
  port_adj := port_adj
  port_ordinary := port_ordinary
  port_options := plan.port_options lo sep sizes
  unique_port := unique_port sep
  support_of_tight_two := fun _ => plan.support_of_tight_two lo sep sizes
  common_support := common_support sep
  support_card := support_card lo
  no_supported_triangle := no_supported_triangle free
  no_port_near_support := no_port_near_support sep
  ordinary_conflict := by
    intro r s hr hs c d _ _
    exact plan.ordinary_conflict hr hs

end Casselgren.Contraction
