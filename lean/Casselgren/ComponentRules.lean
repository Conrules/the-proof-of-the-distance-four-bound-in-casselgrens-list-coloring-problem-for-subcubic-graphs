import Casselgren.ReducedRules

/-!
Closed vertex sets keep the original lists, conflicts and degrees. In
particular the reduced rules pass to each connected component, whose
colorings can then be combined.
-/

namespace Casselgren

universe u v w

variable {V : Type u} {Color : Type v} {Source : Type w}
variable {G : SimpleGraph V} [DecidableEq Color]

namespace DP.Cover

/-- Restrict a cover to an induced vertex set without discarding any colors. -/
def restrictSet (K : Cover G Color) (S : Set V) : Cover (G.induce S) Color where
  lists x := K.lists x.val
  conflict x a y b := K.conflict x.val a y.val b
  symm := K.symm
  edge := K.edge
  matching := K.matching

@[simp] theorem restrictSet_lists (K : Cover G Color) (S : Set V) (x : S) :
    (K.restrictSet S).lists x = K.lists x.val := rfl

@[simp] theorem restrictSet_conflict (K : Cover G Color) (S : Set V) (x y : S) (a b : Color) :
    (K.restrictSet S).conflict x a y b ↔ K.conflict x.val a y.val b := Iff.rfl

theorem colorable_restrictSet {K : Cover G Color} (h : K.Colorable) (S : Set V) :
    (K.restrictSet S).Colorable := by
  obtain ⟨paint, lists, noConflict⟩ := h
  exact ⟨fun x => paint x.val, fun x => lists x.val, fun x y => noConflict x.val y.val⟩

/-- Components may choose their colorings independently. Any conflicting
pair would be an edge and hence would belong to a single component. -/
theorem colorable_of_components (K : Cover G Color)
    (h : ∀ C : G.ConnectedComponent, (K.restrictSet C.supp).Colorable) : K.Colorable := by
  classical
  choose paints hList hNoConflict using h
  let color (x : V) : Color := paints (G.connectedComponentMk x) ⟨x, rfl⟩
  have same_component {x : V} {C : G.ConnectedComponent} (hx : x ∈ C.supp) :
      color x = paints C ⟨x, hx⟩ := by
    have hc := (C.mem_supp_iff x).mp hx
    subst C
    rfl
  refine ⟨color, fun x => hList _ ⟨x, rfl⟩, ?_⟩
  intro x y hConflict
  let C := G.connectedComponentMk x
  have hx : x ∈ C.supp := rfl
  have hy : y ∈ C.supp := C.mem_supp_of_adj_mem_supp hx (K.edge hConflict)
  exact hNoConflict C ⟨x, hx⟩ ⟨y, hy⟩
    (by simpa only [restrictSet_conflict, ← same_component hx, ← same_component hy] using hConflict)

theorem colorable_iff_components (K : Cover G Color) :
    K.Colorable ↔ ∀ C : G.ConnectedComponent, (K.restrictSet C.supp).Colorable :=
  ⟨fun h C => colorable_restrictSet h C.supp, K.colorable_of_components⟩

end DP.Cover

namespace ComponentRules

/-- Every edge incident with a vertex of S stays in S. -/
def Closed (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S

theorem component_closed (C : G.ConnectedComponent) : Closed G C.supp :=
  fun _ _ hx hAdj => C.mem_supp_of_adj_mem_supp hx hAdj

section Finite

variable [Fintype V] [DecidableRel G.Adj]

theorem degree_induce_of_closed {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (closed : Closed G S) (x : S) : (G.induce S).degree x = G.degree x.val := by
  rw [← (G.induce S).card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact {
    toFun := fun y => ⟨y.val.val, y.property⟩
    invFun := fun y => ⟨⟨y.val, closed x.property y.property⟩, y.property⟩
    left_inv := fun y => Subtype.ext (Subtype.ext rfl)
    right_inv := fun y => Subtype.ext rfl }

/-- Restrict all reduced rules to a closed induced subgraph. Incident
witnesses for the marked port stay in the subgraph, and support counts only decrease. -/
def restrict {K : DP.Cover G Color} (rules : ReducedRules G K Source) {S : Set V}
    [Fintype S] [DecidableRel (G.induce S).Adj] (closed : Closed G S) :
    ReducedRules (G.induce S) (K.restrictSet S) Source := by
  have degree := degree_induce_of_closed closed
  exact {
    contracted := (fun x : S => x.val) ⁻¹' rules.contracted
    port := fun d z => rules.port d.val z.val
    support := fun v q => rules.support v.val q
    subcubic := fun x => (degree x).trans_le (rules.subcubic x.val)
    cliqueFree := (SimpleGraph.cliqueFree_induce_iff (G := G) S 4).mpr
      (fun t _ => rules.cliqueFree t)
    feasible := fun x => (degree x).trans_le (rules.feasible x.val)
    two_options := fun x => rules.two_options x.val
    contracted_degree := fun x hx => (degree x).trans_le (rules.contracted_degree x.val hx)
    marked_port := by
      intro d hd hDegree
      obtain ⟨z, hz⟩ := rules.marked_port d.val hd ((degree d).symm.trans hDegree)
      exact ⟨⟨z, closed d.property (rules.port_adj hz)⟩, hz⟩
    port_adj := rules.port_adj
    port_ordinary := rules.port_ordinary
    port_options := fun {d z} hPort hDegree =>
      rules.port_options (d := d.val) (z := z.val) hPort (hDegree.trans_eq (degree z))
    unique_port := fun hd he => Subtype.ext (rules.unique_port hd he)
    support_of_tight_two := fun x hx hDegree hLists =>
      rules.support_of_tight_two x.val hx ((degree x).symm.trans hDegree) hLists
    common_support := rules.common_support
    support_card := by
      intro q
      let incl : {x : S // rules.support x.val q} → {x : V // rules.support x q} :=
        fun x => ⟨x.val.val, x.property⟩
      have injective : Function.Injective incl := fun _ _ he =>
        Subtype.ext (Subtype.ext (congrArg (fun x : {x : V // rules.support x q} => x.val) he))
      exact (Nat.card_le_card_of_injective incl injective).trans (rules.support_card q)
    no_supported_triangle := rules.no_supported_triangle
    no_port_near_support := rules.no_port_near_support
    ordinary_conflict := rules.ordinary_conflict }

/-- It suffices to solve the reduced coloring theorem for finite connected graphs. -/
theorem colorable_of_connected_case {K : DP.Cover G Color} (rules : ReducedRules G K Source)
    (solve : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (C : DP.Cover H Color), H.Connected → ReducedRules H C Source → C.Colorable) :
    K.Colorable := by
  classical
  apply K.colorable_of_components
  intro C
  let : Fintype C.supp := Fintype.ofFinite _
  exact solve (G.induce C.supp) (K.restrictSet C.supp) C.connected_toSimpleGraph
    (restrict rules (component_closed C))

end Finite
end ComponentRules
end Casselgren
