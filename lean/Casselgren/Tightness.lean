import Casselgren.Contract
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! The twelve-vertex sharpness example from Casselgren's original paper. -/

namespace Casselgren.Tightness

abbrev Vertex := Fin 12
abbrev Shade := Fin 3

def edgeList : List (Vertex × Vertex) :=
  [(3,4), (4,5), (3,5), (0,3), (0,4), (1,5),
   (6,7), (7,8), (6,8), (1,6), (1,7), (2,8),
   (9,10), (10,11), (9,11), (2,9), (2,10), (0,11)]

def edges (u v : Vertex) : Bool :=
  edgeList.contains (u,v) || edgeList.contains (v,u)

theorem no_loop : ∀ v : Vertex, edges v v = false := by decide

def graph : SimpleGraph Vertex where
  Adj u v := edges u v = true
  symm := ⟨by intro u v h; simpa only [edges, Bool.or_comm] using h⟩
  loopless := ⟨by intro v; simp [no_loop v]⟩

instance : DecidableRel graph.Adj := by
  intro u v
  change Decidable (edges u v = true)
  infer_instance

def marks : Set Vertex := {v | v.val < 3}

def lists (v : Vertex) : Finset Shade :=
  if v.val < 3 then {0,1} else Finset.univ

theorem all_degrees_three : ∀ v : Vertex, graph.degree v = 3 := by
  decide +kernel

theorem subcubic : Subcubic graph := fun v => (all_degrees_three v).le

private theorem not_clique_labels : ∀ a b c d : Vertex,
    graph.Adj a b → graph.Adj a c → graph.Adj a d → graph.Adj b c →
    graph.Adj b d → ¬ graph.Adj c d := by
  decide +kernel

theorem clique_free : graph.CliqueFree 4 := by
  by_contra h
  obtain ⟨e⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained (G := graph) 4).mp h
  exact not_clique_labels (e 0) (e 1) (e 2) (e 3)
    (e.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1))
    (e.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2))
    (e.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 3))
    (e.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2))
    (e.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 3))
    (e.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3))

private theorem nonadjacent_marks : ∀ p q : Vertex, p.val < 3 → q.val < 3 →
    ¬ graph.Adj p q := by decide

private theorem no_common_neighbor : ∀ p q z : Vertex, p.val < 3 → q.val < 3 → p ≠ q →
    graph.Adj p z → ¬ graph.Adj q z := by decide

private theorem three_edges_between_marks : ∀ p q : Vertex,
    p.val < 3 → q.val < 3 → p ≠ q → ∃ x y : Vertex,
      graph.Adj p x ∧ graph.Adj x y ∧ graph.Adj y q := by decide

theorem marked_distance_three {p q : Vertex} (hp : p ∈ marks) (hq : q ∈ marks) (ne : p ≠ q) :
    graph.edist p q = 3 := by
  have hp' : p.val < 3 := hp
  have hq' : q.val < 3 := hq
  obtain ⟨x, y, hpx, hxy, hyq⟩ := three_edges_between_marks p q hp' hq' ne
  let w : graph.Walk p q := .cons hpx (.cons hxy (.cons hyq .nil))
  have hUpper : graph.edist p q ≤ 3 := graph.edist_le w
  have hgt : 2 < graph.edist p q := by
    apply graph.two_lt_edist_iff.mpr
    refine ⟨ne, nonadjacent_marks p q hp' hq', ?_⟩
    ext z
    rw [graph.mem_commonNeighbors]
    exact ⟨fun h => (no_common_neighbor p q z hp' hq' ne h.1 h.2).elim,
      fun h => (Set.notMem_empty z h).elim⟩
  obtain ⟨short, len⟩ := (show graph.Reachable p q from ⟨w⟩).exists_walk_length_eq_edist
  have hNat : 2 < short.length := by
    rw [← len] at hgt
    exact_mod_cast hgt
  apply le_antisymm hUpper
  rw [← len]
  exact_mod_cast (show 3 ≤ short.length by omega)

theorem exact_lists : ExactListSizes marks lists := by
  constructor
  · intro v hv
    change v.val < 3 at hv
    simp [lists, hv]
  · intro v hv
    change ¬ v.val < 3 at hv
    simp [lists, hv]

private theorem triangle_forces_third : ∀ a b c p : Shade,
    a ≠ b → a ≠ c → b ≠ c → p ≠ a → p ≠ b → p = c := by decide

theorem no_list_coloring : ¬ ListColorable graph lists := by
  rintro ⟨paint, valid⟩
  have same (p a b c : Vertex) (ab : graph.Adj a b) (ac : graph.Adj a c) (bc : graph.Adj b c)
      (pa : graph.Adj p a) (pb : graph.Adj p b) : paint p = paint c :=
    triangle_forces_third _ _ _ _ (paint.valid ab) (paint.valid ac) (paint.valid bc)
      (paint.valid pa) (paint.valid pb)
  have h0 := same 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := same 1 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := same 2 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have d01 : paint 0 ≠ paint 1 := h0 ▸ paint.valid (show graph.Adj 5 1 by decide)
  have d12 : paint 1 ≠ paint 2 := h1 ▸ paint.valid (show graph.Adj 8 2 by decide)
  have d20 : paint 2 ≠ paint 0 := h2 ▸ paint.valid (show graph.Adj 11 0 by decide)
  have no_three : ∀ a b c : Shade, a ∈ ({0,1} : Finset Shade) →
      b ∈ ({0,1} : Finset Shade) → c ∈ ({0,1} : Finset Shade) →
      a ≠ b → b ≠ c → ¬ c ≠ a := by decide
  exact no_three _ _ _ (valid 0) (valid 1) (valid 2) d01 d12 d20

/-- Distance three cannot replace distance four in the manuscript statement. -/
theorem distance_three_counterexample :
    graph.CliqueFree 4 ∧ Subcubic graph ∧
      (∀ p ∈ marks, ∀ q ∈ marks, p ≠ q → graph.edist p q = 3) ∧
      ExactListSizes marks lists ∧ ¬ ListColorable graph lists :=
  ⟨clique_free, subcubic, fun _ hp _ hq ne => marked_distance_three hp hq ne,
    exact_lists, no_list_coloring⟩

end Casselgren.Tightness
