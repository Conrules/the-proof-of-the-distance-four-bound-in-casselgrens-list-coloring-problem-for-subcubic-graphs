import Casselgren.Contract
import Casselgren.Diamond
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Casselgren

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- An induced diamond with a distinguished tip `p`; `x` is its other tip. -/
structure MarkedDiamond (G : SimpleGraph V) (p : V) where
  x : V
  a : V
  b : V
  p_a : G.Adj p a
  p_b : G.Adj p b
  x_a : G.Adj x a
  x_b : G.Adj x b
  a_b : G.Adj a b
  p_ne_x : p ≠ x
  no_tip_edge : ¬ G.Adj p x

namespace MarkedDiamond

variable {p q : V}

def vertices (D : MarkedDiamond G p) : Set V :=
  {v | v = p ∨ v = D.x ∨ v = D.a ∨ v = D.b}

@[simp]
theorem mem_vertices (D : MarkedDiamond G p) {v : V} :
    v ∈ D.vertices ↔ v = p ∨ v = D.x ∨ v = D.a ∨ v = D.b := Iff.rfl

def IsTip (D : MarkedDiamond G p) (v : V) : Prop := v = p ∨ v = D.x

def swapMiddle (D : MarkedDiamond G p) : MarkedDiamond G p :=
  ⟨D.x, D.b, D.a, D.p_b, D.p_a, D.x_b, D.x_a, G.adj_symm D.a_b, D.p_ne_x, D.no_tip_edge⟩

private theorem card_four [DecidableEq V] {u v w z : V}
    (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z)
    (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z) :
    ({u, v, w, z} : Finset V).card = 4 := by
  have hu : u ∉ ({v, w, z} : Finset V) := by simp [uv, uw, uz]
  have hv : v ∉ ({w, z} : Finset V) := by simp [vw, vz]
  rw [Finset.card_insert_of_notMem hu, Finset.card_insert_of_notMem hv, Finset.card_pair wz]

/-- The five required edges form an induced diamond in a (K_4)-free
graph, once the tips are known to be distinct. -/
theorem of_five_edges (free : G.CliqueFree 4) {x a b : V}
    (p_a : G.Adj p a) (p_b : G.Adj p b) (x_a : G.Adj x a) (x_b : G.Adj x b)
    (a_b : G.Adj a b) (p_ne_x : p ≠ x) :
    ∃ D : MarkedDiamond G p, D.x = x ∧ D.a = a ∧ D.b = b := by
  classical
  have nonedge : ¬ G.Adj p x := by
    intro px
    apply free {p, x, a, b}
    refine ⟨?_, card_four p_ne_x (G.ne_of_adj p_a) (G.ne_of_adj p_b)
      (G.ne_of_adj x_a) (G.ne_of_adj x_b) (G.ne_of_adj a_b)⟩
    intro i hi j hj ne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl <;>
      first | contradiction | assumption | exact G.adj_symm (by assumption)
  exact ⟨⟨x, a, b, p_a, p_b, x_a, x_b, a_b, p_ne_x, nonedge⟩, rfl, rfl, rfl⟩

theorem walk_to_vertex (D : MarkedDiamond G p) {v : V} (hv : v ∈ D.vertices) :
    ∃ w : G.Walk p v, w.length ≤ 2 := by
  rcases (mem_vertices D).mp hv with rfl | rfl | rfl | rfl
  · exact ⟨.nil, by change 0 ≤ 2; decide⟩
  · exact ⟨.cons D.p_a (.cons (G.adj_symm D.x_a) .nil), by change 2 ≤ 2; decide⟩
  · exact ⟨.cons D.p_a .nil, by change 1 ≤ 2; decide⟩
  · exact ⟨.cons D.p_b .nil, by change 1 ≤ 2; decide⟩

theorem walk_to_vertex_other_than_far (D : MarkedDiamond G p) {v : V}
    (hv : v ∈ D.vertices) (far : v ≠ D.x) :
    ∃ w : G.Walk p v, w.length ≤ 1 := by
  rcases (mem_vertices D).mp hv with rfl | rfl | rfl | rfl
  · exact ⟨.nil, by change 0 ≤ 1; decide⟩
  · exact False.elim (far rfl)
  · exact ⟨.cons D.p_a .nil, by change 1 ≤ 1; decide⟩
  · exact ⟨.cons D.p_b .nil, by change 1 ≤ 1; decide⟩

theorem only_mark (D : MarkedDiamond G p) {P : Set V} (sep : FourSeparated G P)
    (hp : p ∈ P) {v : V} (hv : v ∈ D.vertices) (hm : v ∈ P) :
    v = p := by
  obtain ⟨w, len⟩ := walk_to_vertex D hv
  exact (same_mark_of_short_walk sep hp hm w (by omega)).symm

/-- Any marked vertex adjacent to this diamond is its own marked tip. -/
theorem no_other_mark_adjacent (D : MarkedDiamond G p) {P : Set V} (sep : FourSeparated G P)
    (hp : p ∈ P) {v r : V} (hv : v ∈ D.vertices) (hr : r ∈ P) (e : G.Adj v r) :
    r = p := by
  obtain ⟨w, len⟩ := walk_to_vertex D hv
  let edge : G.Walk v r := .cons e .nil
  have short : (w.append edge).length < 4 := by
    rw [SimpleGraph.Walk.length_append]
    change w.length + 1 < 4
    omega
  exact (same_mark_of_short_walk sep hp hr (w.append edge) short).symm

private theorem shared_must_be_far {P : Set V} (sep : FourSeparated G P)
    (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    (D : MarkedDiamond G p) (E : MarkedDiamond G q)
    {v : V} (hd : v ∈ D.vertices) (he : v ∈ E.vertices) : v = D.x := by
  by_contra nf
  obtain ⟨wd, ld⟩ := walk_to_vertex_other_than_far D hd nf
  obtain ⟨we, le⟩ := walk_to_vertex E he
  have short : (wd.append we.reverse).length < 4 := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  exact ne (same_mark_of_short_walk sep hp hq (wd.append we.reverse) short)

section Subcubic

variable [Fintype V] [DecidableRel G.Adj]

theorem no_four_neighbors (low : Subcubic G) {c u v w z : V}
    (cu : G.Adj c u) (cv : G.Adj c v) (cw : G.Adj c w) (cz : G.Adj c z)
    (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z)
    (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z) : False := by
  classical
  have sub : ({u, v, w, z} : Finset V) ⊆ G.neighborFinset c := by
    intro t ht
    apply (G.mem_neighborFinset c t).mpr
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have count := Finset.card_le_card sub
  rw [card_four uv uw uz vw vz wz, G.card_neighborFinset_eq_degree] at count
  have bound := low c
  omega

theorem neighbors_of_three (low : Subcubic G) {c u v w z : V}
    (cu : G.Adj c u) (cv : G.Adj c v) (cw : G.Adj c w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (cz : G.Adj c z) :
    z = u ∨ z = v ∨ z = w := by
  by_contra none
  apply no_four_neighbors low cu cv cw cz uv uw (fun e => none (Or.inl e.symm)) vw
    (fun e => none (Or.inr (Or.inl e.symm))) (fun e => none (Or.inr (Or.inr e.symm)))

theorem middle_a_neighbors (D : MarkedDiamond G p) (low : Subcubic G) {v : V}
    (e : G.Adj D.a v) : v = p ∨ v = D.x ∨ v = D.b :=
  neighbors_of_three low (G.adj_symm D.p_a) (G.adj_symm D.x_a) D.a_b
    D.p_ne_x (G.ne_of_adj D.p_b) (G.ne_of_adj D.x_b) e

theorem middle_b_neighbors (D : MarkedDiamond G p) (low : Subcubic G) {v : V}
    (e : G.Adj D.b v) : v = p ∨ v = D.x ∨ v = D.a :=
  neighbors_of_three low (G.adj_symm D.p_b) (G.adj_symm D.x_b) (G.adj_symm D.a_b)
    D.p_ne_x (G.ne_of_adj D.p_a) (G.ne_of_adj D.x_a) e

theorem exterior_edge_is_tip (D : MarkedDiamond G p) (low : Subcubic G) {u v : V}
    (hu : u ∈ D.vertices) (hv : v ∉ D.vertices) (e : G.Adj u v) : D.IsTip u := by
  rcases (mem_vertices D).mp hu with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have possibilities := middle_a_neighbors D low e
    exact False.elim (hv (by rcases possibilities with rfl | rfl | rfl <;> simp))
  · have possibilities := middle_b_neighbors D low e
    exact False.elim (hv (by rcases possibilities with rfl | rfl | rfl <;> simp))

/-- Each tip has at most one outside neighbor. -/
theorem unique_exterior_neighbor (D : MarkedDiamond G p) (low : Subcubic G)
    {u v w : V} (tip : D.IsTip u) (hv : v ∉ D.vertices) (hw : w ∉ D.vertices)
    (uv : G.Adj u v) (uw : G.Adj u w) : v = w := by
  have extremal (e_a : G.Adj u D.a) (e_b : G.Adj u D.b) : v = w := by
    by_contra ne
    apply no_four_neighbors low e_a e_b uv uw (G.ne_of_adj D.a_b)
      (fun h => hv (by simp [← h])) (fun h => hw (by simp [← h]))
      (fun h => hv (by simp [← h])) (fun h => hw (by simp [← h])) ne
  rcases tip with rfl | rfl
  · exact extremal D.p_a D.p_b
  · exact extremal D.x_a D.x_b

private theorem same_a (D E : MarkedDiamond G p) (low : Subcubic G) (a_eq : D.a = E.a) :
    D.x = E.x ∧ D.b = E.b := by
  have b_adj : G.Adj D.a E.b := a_eq.symm ▸ E.a_b
  have b_eq : E.b = D.b := by
    rcases middle_a_neighbors D low b_adj with he | he | he
    · exact False.elim ((G.ne_of_adj E.p_b) he.symm)
    · exact False.elim (D.no_tip_edge (he ▸ E.p_b))
    · exact he
  have x_adj : G.Adj D.a E.x := a_eq.symm ▸ G.adj_symm E.x_a
  have x_eq : E.x = D.x := by
    rcases middle_a_neighbors D low x_adj with he | he | he
    · exact False.elim (E.p_ne_x he.symm)
    · exact he
    · exact False.elim ((G.ne_of_adj E.x_b) (he.trans b_eq.symm))
  exact ⟨x_eq.symm, b_eq.symm⟩

/-- A tip determines the diamond. The two middle vertices may be
interchanged. -/
theorem unique_parts (D E : MarkedDiamond G p) (low : Subcubic G) :
    D.x = E.x ∧ ((D.a = E.a ∧ D.b = E.b) ∨ (D.a = E.b ∧ D.b = E.a)) := by
  by_cases aa : D.a = E.a
  · exact ⟨(same_a D E low aa).1, Or.inl ⟨aa, (same_a D E low aa).2⟩⟩
  by_cases ab : D.a = E.b
  · obtain ⟨hx, hb⟩ := same_a D E.swapMiddle low ab
    exact ⟨hx, Or.inr ⟨ab, hb⟩⟩
  by_cases ba : D.b = E.a
  · obtain ⟨hx, ha⟩ := same_a D.swapMiddle E low ba
    exact ⟨hx, Or.inr ⟨ha, ba⟩⟩
  by_cases bb : D.b = E.b
  · obtain ⟨hx, ha⟩ := same_a D.swapMiddle E.swapMiddle low bb
    exact ⟨hx, Or.inl ⟨ha, bb⟩⟩
  exact False.elim (no_four_neighbors low D.p_a D.p_b E.p_a E.p_b
    (G.ne_of_adj D.a_b) aa ab ba bb (G.ne_of_adj E.a_b))

theorem unique_vertices (D E : MarkedDiamond G p) (low : Subcubic G) :
    D.vertices = E.vertices := by
  ext v
  obtain ⟨hx, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ := unique_parts D E low
  · simp [hx, ha, hb]
  · simp [hx, ha, hb, or_comm]

/-- Diamonds with distinct marked tips at distance at least four are
vertex-disjoint. An intersection cannot be a middle vertex, and a common
far tip would force four distinct neighbors. -/
theorem disjoint_of_marks (D : MarkedDiamond G p) (E : MarkedDiamond G q) (low : Subcubic G)
    {P : Set V} (sep : FourSeparated G P) (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) :
    Disjoint D.vertices E.vertices := by
  apply Set.disjoint_left.mpr
  intro v hd he
  have dx := shared_must_be_far sep hp hq ne D E hd he
  have ex := shared_must_be_far sep hq hp (Ne.symm ne) E D he hd
  have qq : D.x = E.x := dx.symm.trans ex
  have aa : D.a ≠ E.a := by
    intro h
    have bad := shared_must_be_far sep hp hq ne D E
      (v := D.a) (by simp) (by simp [h])
    exact (G.ne_of_adj D.x_a) bad.symm
  have ab : D.a ≠ E.b := by
    intro h
    have bad := shared_must_be_far sep hp hq ne D E
      (v := D.a) (by simp) (by simp [h])
    exact (G.ne_of_adj D.x_a) bad.symm
  have ba : D.b ≠ E.a := by
    intro h
    have bad := shared_must_be_far sep hp hq ne D E
      (v := D.b) (by simp) (by simp [h])
    exact (G.ne_of_adj D.x_b) bad.symm
  have bb : D.b ≠ E.b := by
    intro h
    have bad := shared_must_be_far sep hp hq ne D E
      (v := D.b) (by simp) (by simp [h])
    exact (G.ne_of_adj D.x_b) bad.symm
  exact no_four_neighbors low D.x_a D.x_b (qq.symm ▸ E.x_a) (qq.symm ▸ E.x_b)
    (G.ne_of_adj D.a_b) aa ab ba bb (G.ne_of_adj E.a_b)

/-- An edge between two different selected diamonds can only join the
two far tips. -/
theorem edge_between_diamonds (D : MarkedDiamond G p) (E : MarkedDiamond G q)
    (low : Subcubic G) {P : Set V} (sep : FourSeparated G P)
    (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    {u v : V} (hu : u ∈ D.vertices) (hv : v ∈ E.vertices) (e : G.Adj u v) :
    u = D.x ∧ v = E.x := by
  have disj := disjoint_of_marks D E low sep hp hq ne
  have first := exterior_edge_is_tip D low hu (Set.disjoint_left.mp disj.symm hv) e
  have second := exterior_edge_is_tip E low hv (Set.disjoint_left.mp disj hu) (G.adj_symm e)
  refine ⟨first.resolve_left ?_, second.resolve_left ?_⟩
  · intro hu'
    subst u
    exact ne (no_other_mark_adjacent E sep hq hv hp (G.adj_symm e))
  · intro hv'
    subst v
    exact ne (no_other_mark_adjacent D sep hp hu hq e).symm

end Subcubic

/-- A vertex outside this diamond that sees both tips. -/
def SharedOutside (D : MarkedDiamond G p) (w : V) : Prop :=
  w ∉ D.vertices ∧ G.Adj p w ∧ G.Adj D.x w

theorem shared_outside_unmarked (D : MarkedDiamond G p) {P : Set V} (sep : FourSeparated G P)
    (hp : p ∈ P) {w : V} (hw : D.SharedOutside w) : w ∉ P := by
  intro marked
  have e := same_mark_of_short_walk sep hp marked (.cons hw.2.1 .nil) (by change 1 < 4; decide)
  exact hw.1 (by simp [← e])

theorem shared_outside_not_in_other (D : MarkedDiamond G p) (E : MarkedDiamond G q)
    {P : Set V} (sep : FourSeparated G P) (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    {w : V} (hw : D.SharedOutside w) : w ∉ E.vertices := by
  intro he
  exact ne (no_other_mark_adjacent E sep hq he hp (G.adj_symm hw.2.1))

theorem shared_outside_no_other_mark_neighbor (D : MarkedDiamond G p) {P : Set V}
    (sep : FourSeparated G P) (hp : p ∈ P) {w q : V} (hw : D.SharedOutside w)
    (hq : q ∈ P) (e : G.Adj w q) : q = p :=
  (same_mark_of_shared_neighbor sep hp hq (G.adj_symm hw.2.1) e).symm

section Subcubic

variable [Fintype V] [DecidableRel G.Adj]

theorem unique_shared_outside (D : MarkedDiamond G p) (low : Subcubic G)
    {w z : V} (hw : D.SharedOutside w) (hz : D.SharedOutside z) :
    w = z :=
  unique_exterior_neighbor D low (Or.inl rfl) hw.1 hz.1 hw.2.1 hz.2.1

/-- When a pair of outside edges to the same neighbor has been excluded,
one ordinary vertex cannot use two different ports of the diamond. -/
theorem unique_tip_at_ordinary_neighbor (D : MarkedDiamond G p) (low : Subcubic G)
    (separate : ¬ ∃ w, D.SharedOutside w)
    {w u v : V} (outside : w ∉ D.vertices) (hu : u ∈ D.vertices) (hv : v ∈ D.vertices)
    (uw : G.Adj u w) (vw : G.Adj v w) :
    u = v := by
  have ht := exterior_edge_is_tip D low hu outside uw
  have ht' := exterior_edge_is_tip D low hv outside vw
  rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
  · rfl
  · exact False.elim (separate ⟨w, outside, uw, vw⟩)
  · exact False.elim (separate ⟨w, outside, vw, uw⟩)
  · rfl

/-- After both tip edges are removed, a shared outside vertex has at most
one remaining neighbor. -/
theorem shared_outside_unique_remaining_neighbor (D : MarkedDiamond G p) (low : Subcubic G)
    {w u v : V} (hw : D.SharedOutside w) (hu : u ∉ D.vertices) (hv : v ∉ D.vertices)
    (wu : G.Adj w u) (wv : G.Adj w v) :
    u = v := by
  by_contra ne
  apply no_four_neighbors low (G.adj_symm hw.2.1) (G.adj_symm hw.2.2) wu wv
    D.p_ne_x (fun h => hu (by simp [← h])) (fun h => hv (by simp [← h]))
    (fun h => hu (by simp [← h])) (fun h => hv (by simp [← h])) ne

end Subcubic

theorem shared_outside_distinct (D : MarkedDiamond G p) (E : MarkedDiamond G q)
    {P : Set V} (sep : FourSeparated G P) (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    {u v : V} (hu : D.SharedOutside u) (hv : E.SharedOutside v) :
    u ≠ v := by
  intro eq
  subst v
  exact ne (same_mark_of_shared_neighbor sep hp hq (G.adj_symm hu.2.1) (G.adj_symm hv.2.1))

theorem shared_outside_nonadjacent (D : MarkedDiamond G p) (E : MarkedDiamond G q)
    {P : Set V} (sep : FourSeparated G P) (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    {u v : V} (hu : D.SharedOutside u) (hv : E.SharedOutside v) :
    ¬ G.Adj u v :=
  fun e => ne (same_mark_of_three_edges sep hp hq hu.2.1 e (G.adj_symm hv.2.1))

end MarkedDiamond

end Casselgren
