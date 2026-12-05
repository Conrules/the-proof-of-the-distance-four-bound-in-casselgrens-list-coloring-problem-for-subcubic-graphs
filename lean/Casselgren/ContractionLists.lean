import Casselgren.ContractionDegree

namespace Casselgren.MarkedDiamond

universe u v

variable {V : Type u} {Color : Type v}
variable {G : SimpleGraph V} {p : V} {L : V → Finset Color}

abbrev LocalState (D : MarkedDiamond G p) (L : V → Finset Color) :=
  Diamond.State (L p) (L D.x) (L D.a) (L D.b)

/-- Evaluate a chosen diamond coloring. Values away from the four
vertices are irrelevant. -/
noncomputable def paint (D : MarkedDiamond G p) (s : D.LocalState L) (v : V) : Color := by
  classical
  exact if v = p then s.p else if v = D.x then s.x else if v = D.a then s.a else s.b

@[simp] theorem paint_mark (D : MarkedDiamond G p) (s : D.LocalState L) :
    D.paint s p = s.p := by simp [paint]

@[simp] theorem paint_far (D : MarkedDiamond G p) (s : D.LocalState L) :
    D.paint s D.x = s.x := by simp [paint, Ne.symm D.p_ne_x]

@[simp] theorem paint_middle_a (D : MarkedDiamond G p) (s : D.LocalState L) :
    D.paint s D.a = s.a := by
  simp [paint, Ne.symm (G.ne_of_adj D.p_a), Ne.symm (G.ne_of_adj D.x_a)]

@[simp] theorem paint_middle_b (D : MarkedDiamond G p) (s : D.LocalState L) :
    D.paint s D.b = s.b := by
  simp [paint, Ne.symm (G.ne_of_adj D.p_b), Ne.symm (G.ne_of_adj D.x_b),
    Ne.symm (G.ne_of_adj D.a_b)]

theorem paint_mem (D : MarkedDiamond G p) (s : D.LocalState L)
    {u : V} (hu : u ∈ D.vertices) : D.paint s u ∈ L u := by
  rcases (mem_vertices D).mp hu with rfl | rfl | rfl | rfl
  · simpa using s.mem_p
  · simpa using s.mem_x
  · simpa using s.mem_a
  · simpa using s.mem_b

theorem paint_proper (D : MarkedDiamond G p) (s : D.LocalState L)
    {u v : V} (hu : u ∈ D.vertices) (hv : v ∈ D.vertices) (e : G.Adj u v) :
    D.paint s u ≠ D.paint s v := by
  rcases (mem_vertices D).mp hu with rfl | rfl | rfl | rfl <;>
    rcases (mem_vertices D).mp hv with rfl | rfl | rfl | rfl
  · exact (G.loopless.irrefl _ e).elim
  · exact (D.no_tip_edge e).elim
  · simpa using Ne.symm s.a_ne_p
  · simpa using Ne.symm s.b_ne_p
  · exact (D.no_tip_edge (G.adj_symm e)).elim
  · exact (G.loopless.irrefl _ e).elim
  · simpa using Ne.symm s.a_ne_x
  · simpa using Ne.symm s.b_ne_x
  · simpa using s.a_ne_p
  · simpa using s.a_ne_x
  · exact (G.loopless.irrefl _ e).elim
  · simpa using s.a_ne_b
  · simpa using s.b_ne_p
  · simpa using s.b_ne_x
  · simpa using Ne.symm s.a_ne_b
  · exact (G.loopless.irrefl _ e).elim

end Casselgren.MarkedDiamond

namespace Casselgren.Contraction

universe u v

variable {V : Type u} {Color : Type v} [DecidableEq Color]
variable {G : SimpleGraph V} {P : Set V} {L : V → Finset Color}

structure TwoOptions (L : V → Finset Color) (i : Index G P) where
  first : (selected i).LocalState L
  second : (selected i).LocalState L
  distinct_p : first.p ≠ second.p
  distinct_x : first.x ≠ second.x
  shared_bound : (first.blocked ∩ second.blocked).card ≤ 1

namespace TwoOptions

variable {i : Index G P} (o : TwoOptions L i)

def ids : Finset Color := {o.first.p, o.second.p}

theorem ids_card : o.ids.card = 2 := Finset.card_pair o.distinct_p

noncomputable def common : Finset Color := o.first.blocked ∩ o.second.blocked

noncomputable def select (c : Color) : (selected i).LocalState L :=
  if c = o.first.p then o.first else o.second

theorem select_p {c : Color} (hc : c ∈ o.ids) : (o.select c).p = c := by
  rcases (show c = o.first.p ∨ c = o.second.p from by simpa [ids] using hc) with h | h
  · simp [select, h]
  · simp [select, h, Ne.symm o.distinct_p]

theorem select_x_injective {a b : Color} (ha : a ∈ o.ids) (hb : b ∈ o.ids)
    (eq : (o.select a).x = (o.select b).x) : a = b := by
  have ha' : a = o.first.p ∨ a = o.second.p := by simpa [ids] using ha
  have hb' : b = o.first.p ∨ b = o.second.p := by simpa [ids] using hb
  rcases ha' with h | h <;> rcases hb' with k | k
  · exact h.trans k.symm
  · simp [select, h, k, Ne.symm o.distinct_p, o.distinct_x] at eq
  · simp [select, h, k, Ne.symm o.distinct_p, Ne.symm o.distinct_x] at eq
  · exact h.trans k.symm

noncomputable def avoiding (c : Color) : (selected i).LocalState L :=
  if c ∈ o.first.blocked then o.second else o.first

theorem avoiding_proper {c : Color} (good : c ∉ o.common) :
    c ≠ (o.avoiding c).p ∧ c ≠ (o.avoiding c).x := by
  by_cases h : c ∈ o.first.blocked
  · have second : c ∉ o.second.blocked := fun e => good (Finset.mem_inter.mpr ⟨h, e⟩)
    rw [avoiding, if_pos h]
    simpa [Diamond.State.blocked] using second
  · rw [avoiding, if_neg h]
    simpa [Diamond.State.blocked] using h

end TwoOptions

structure Plan (G : SimpleGraph V) (P : Set V) (L : V → Finset Color) where
  sourceColor : Source G P → Color
  source_mem : ∀ q, sourceColor q ∈ L q.val
  pair : ∀ i : Index G P, TwoOptions L i

noncomputable def makePlan (sep : FourSeparated G P) (sizes : ExactListSizes P L) : Plan G P L := by
  classical
  have each_source (q : Source G P) : ∃ c, c ∈ L q.val := by
    have count := sizes.1 q.val q.property.1
    exact Finset.card_pos.mp (by omega)
  choose colors legal using each_source
  refine ⟨colors, legal, fun i => ?_⟩
  let D := selected i
  have not_x : D.x ∉ P := fun hx =>
    D.p_ne_x (D.only_mark sep i.property.1 (by simp) hx).symm
  have not_a : D.a ∉ P := fun ha =>
    G.ne_of_adj D.p_a (D.only_mark sep i.property.1 (by simp) ha).symm
  have not_b : D.b ∉ P := fun hb =>
    G.ne_of_adj D.p_b (D.only_mark sep i.property.1 (by simp) hb).symm
  have proof := Diamond.two_states (sizes.1 i.val i.property.1) (sizes.2 D.x not_x)
    (sizes.2 D.a not_a) (sizes.2 D.b not_b)
  exact ⟨proof.choose, proof.choose_spec.choose, proof.choose_spec.choose_spec.1,
    proof.choose_spec.choose_spec.2.1, proof.choose_spec.choose_spec.2.2⟩

def HasShared (v : V) : Prop := ∃ i : Index G P, (selected i).SharedOutside v

def HasSource (v : V) : Prop := ∃ q : Source G P, G.Adj v q.val

namespace Plan

variable (plan : Plan G P L)

/-- At a shared vertex remove the common blockers. At an ordinary vertex
with a source neighbor remove that neighbor's chosen color. -/
noncomputable def forbidden (v : V) : Finset Color := by
  classical
  exact if hs : HasShared (G := G) (P := P) v then (plan.pair hs.choose).common
    else if hq : HasSource (G := G) (P := P) v then {plan.sourceColor hq.choose}
    else ∅

theorem forbidden_shared (sep : FourSeparated G P) {v : V} {i : Index G P}
    (shared : (selected i).SharedOutside v) :
    plan.forbidden v = (plan.pair i).common := by
  classical
  have hs : HasShared (G := G) (P := P) v := ⟨i, shared⟩
  simp only [forbidden, dif_pos hs]
  rw [shared_index_unique sep hs.choose_spec shared]

theorem forbidden_source (sep : FourSeparated G P) {v : V} {q : Source G P}
    (source : G.Adj v q.val) : plan.forbidden v = {plan.sourceColor q} := by
  classical
  have notShared : ¬ HasShared (G := G) (P := P) v := by
    rintro ⟨i, shared⟩
    exact shared_no_source_edge sep shared q source
  have hasSource : HasSource (G := G) (P := P) v := ⟨q, source⟩
  simp only [forbidden, dif_neg notShared, dif_pos hasSource]
  rw [unique_source_neighbor sep hasSource.choose_spec source]

theorem forbidden_empty {v : V} (hs : ¬ HasShared (G := G) (P := P) v)
    (hq : ¬ HasSource (G := G) (P := P) v) : plan.forbidden v = ∅ := by
  classical
  simp [forbidden, hs, hq]

theorem forbidden_small (v : V) : (plan.forbidden v).card ≤ 1 := by
  classical
  by_cases shared : HasShared (G := G) (P := P) v
  · simpa only [forbidden, dif_pos shared, TwoOptions.common] using
      (plan.pair shared.choose).shared_bound
  · by_cases source : HasSource (G := G) (P := P) v <;> simp [forbidden, shared, source]

noncomputable def ordinaryList (v : Ordinary G P) : Finset Color := L v.val \ plan.forbidden v.val

theorem ordinaryList_card (sizes : ExactListSizes P L) (v : Ordinary G P) :
    2 ≤ (plan.ordinaryList v).card := by
  have hs := sizes.2 v.val v.property.1
  have few := plan.forbidden_small v.val
  have inter : (L v.val ∩ plan.forbidden v.val).card ≤ (plan.forbidden v.val).card :=
    Finset.card_le_card Finset.inter_subset_right
  have sum := Finset.card_sdiff_add_card_inter (L v.val) (plan.forbidden v.val)
  change 2 ≤ (L v.val \ plan.forbidden v.val).card
  omega

theorem ordinaryList_full (sizes : ExactListSizes P L) (v : Ordinary G P)
    (hs : ¬ HasShared (G := G) (P := P) v.val) (hq : ¬ HasSource (G := G) (P := P) v.val) :
    (plan.ordinaryList v).card = 3 := by
  simp [ordinaryList, plan.forbidden_empty hs hq, sizes.2 _ v.property.1]

theorem ordinaryList_mem {v : Ordinary G P} {c : Color} (h : c ∈ plan.ordinaryList v) :
    c ∈ L v.val := (Finset.mem_sdiff.mp h).1

theorem ordinaryList_source {v : Ordinary G P} {q : Source G P} {c : Color}
    (sep : FourSeparated G P) (adj : G.Adj v.val q.val) (h : c ∈ plan.ordinaryList v) :
    c ≠ plan.sourceColor q := by
  have avoid := (Finset.mem_sdiff.mp h).2
  rw [plan.forbidden_source sep adj] at avoid
  simpa using avoid

theorem ordinaryList_shared {v : Ordinary G P} {i : Index G P} {c : Color}
    (sep : FourSeparated G P) (shared : (selected i).SharedOutside v.val)
    (h : c ∈ plan.ordinaryList v) : c ∉ (plan.pair i).common := by
  have avoid := (Finset.mem_sdiff.mp h).2
  rwa [plan.forbidden_shared sep shared] at avoid

noncomputable def lists : Vertex G P → Finset Color
  | .inl v => plan.ordinaryList v
  | .inr i => (plan.pair i.val).ids

/-- Interpret a quotient color at a specific original representative.
At a contracted diamond the color ID is its marked-tip color. -/
noncomputable def value : Vertex G P → Color → V → Color
  | .inl _, c, _ => c
  | .inr i, c, u => (selected i.val).paint ((plan.pair i.val).select c) u

theorem value_injective_at_representative {r : Vertex G P} {u : V} {c d : Color}
    (hu : represents r u) (hc : c ∈ plan.lists r) (hd : d ∈ plan.lists r)
    (eq : plan.value r c u = plan.value r d u) : c = d := by
  cases r with
  | inl _ => exact eq
  | inr i =>
    change u = i.val.val ∨ u = (selected i.val).x at hu
    rcases hu with rfl | rfl
    · simpa only [value, MarkedDiamond.paint_mark, (plan.pair i.val).select_p hc,
        (plan.pair i.val).select_p hd] using eq
    · apply (plan.pair i.val).select_x_injective hc hd
      simpa only [value, MarkedDiamond.paint_far] using eq

end Plan

end Casselgren.Contraction
