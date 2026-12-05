import Casselgren.ContractionCover

/-! A proper coloring of the reduced correspondence cover extends to every
original vertex by choosing a full, list-respecting state in each diamond. -/

namespace Casselgren.Contraction

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq Color]
variable {G : SimpleGraph V} {P : Set V} {L : V → Finset Color}
variable [Fintype V] [DecidableRel G.Adj]

private theorem lifting_state (plan : Plan G P L) (lo : Subcubic G) (sep : FourSeparated G P)
    (q : Vertex G P → Color) (hq : ∀ v, q v ∈ plan.lists v) (i : Index G P) :
    ∃ t : (selected i).LocalState L,
      (∀ hi : active i, t = (plan.pair i).select (q (.inr ⟨i,hi⟩))) ∧
      ∀ w : Ordinary G P, (selected i).SharedOutside w.val →
        q (.inl w) ≠ t.p ∧ q (.inl w) ≠ t.x := by
  classical
  by_cases hi : active i
  · exact ⟨(plan.pair i).select (q (.inr ⟨i,hi⟩)),fun _ => rfl,
      fun w hw => False.elim (hi ⟨w.val,hw⟩)⟩
  · obtain ⟨v,hv⟩ : ∃ v, (selected i).SharedOutside v := Classical.not_not.mp hi
    let w : Ordinary G P := ⟨v,shared_ordinary sep hv⟩
    refine ⟨(plan.pair i).avoiding (q (.inl w)),fun h => (hi h).elim,?_⟩
    intro z hz
    have same : z = w := Subtype.ext ((selected i).unique_shared_outside lo hz hv)
    subst z
    exact (plan.pair i).avoiding_proper (plan.ordinaryList_shared sep hv (hq (.inl w)))

/-- Original vertex categories determine an unambiguous color. The values
    on a diamond agree across its four vertices because its owner is unique. -/
private theorem assemble (plan : Plan G P L) (lo : Subcubic G) (sep : FourSeparated G P)
    (q : Vertex G P → Color) (t : ∀ i : Index G P, (selected i).LocalState L) :
    ∃ f : V → Color,
      (∀ w : Ordinary G P, f w.val = q (.inl w)) ∧
      (∀ x : Source G P, f x.val = plan.sourceColor x) ∧
      (∀ i : Index G P, ∀ v ∈ (selected i).vertices, f v = (selected i).paint (t i) v) := by
  classical
  have existsAt (v : V) : ∃ a : Color,
      (∀ hv : v ∈ ordinary G P, a = q (.inl ⟨v,hv⟩)) ∧
      (∀ hv : v ∈ sources G P, a = plan.sourceColor ⟨v,hv⟩) ∧
      (∀ i : Index G P, v ∈ (selected i).vertices → a = (selected i).paint (t i) v) := by
    rcases vertex_cases (G := G) (P := P) v with hs | ⟨i,hi⟩ | ho
    · refine ⟨plan.sourceColor ⟨v,hs⟩,fun h => (h.1 hs.1).elim,fun _ => rfl,?_⟩
      exact fun i h => (source_not_on_diamond sep ⟨v,hs⟩ i h).elim
    · refine ⟨(selected i).paint (t i) v,fun h => (h.2 i hi).elim,
        fun h => (source_not_on_diamond sep ⟨v,h⟩ i hi).elim,?_⟩
      intro j hj
      obtain rfl := unique_diamond_member lo sep hi hj
      rfl
    · exact ⟨q (.inl ⟨v,ho⟩),fun _ => rfl,fun h => (ho.1 h.1).elim,
        fun i hi => (ho.2 i hi).elim⟩
  choose f spec using existsAt
  exact ⟨f,fun w => (spec w.val).1 w.property,
    fun x => (spec x.val).2.1 x.property,fun i v hv => (spec v).2.2 i hv⟩

/-- For a crossing edge, an endpoint not deleted with its diamond is
    represented in the reduced graph by an ordinary vertex or an active tip. -/
private theorem crossing_rep (lo : Subcubic G) {u v : V} (e : G.Adj u v)
    (hs : u ∉ sources G P)
    (exterior : ∀ i : Index G P, u ∈ (selected i).vertices → v ∉ (selected i).vertices)
    (keep : ∀ i : Index G P, u ∈ (selected i).vertices → active i) :
    ∃ r : Vertex G P, represents r u := by
  rcases vertex_cases (G := G) (P := P) u with h | ⟨i,hi⟩ | h
  · exact (hs h).elim
  · exact ⟨.inr ⟨i,keep i hi⟩,(selected i).exterior_edge_is_tip lo hi (exterior i hi) e⟩
  · exact ⟨.inl ⟨u,h⟩,rfl⟩

theorem lift (plan : Plan G P L) (lo : Subcubic G) (sep : FourSeparated G P)
    (good : (plan.cover lo sep).Colorable) : ListColorable G L := by
  classical
  obtain ⟨q,hql,hqp⟩ := good
  change ∀ r, q r ∈ plan.lists r at hql
  change ∀ r s, ¬ plan.conflict r (q r) s (q s) at hqp
  choose t tSpec using lifting_state plan lo sep q hql
  obtain ⟨f,ordinaryAt,sourceAt,diamondAt⟩ := assemble plan lo sep q t
  have sourceEdge (s : Source G P) {v : V} (e : G.Adj s.val v) : f s.val ≠ f v := by
    rcases vertex_cases (G := G) (P := P) v with hs | ⟨i,hi⟩ | ho
    · exact ((Casselgren.marked_independent sep) s.property.1 hs.1 e.ne e).elim
    · exact (source_no_diamond_edge sep s i hi e.symm).elim
    · let o : Ordinary G P := ⟨v,ho⟩
      change f s.val ≠ f o.val
      rw [sourceAt,ordinaryAt]
      exact (plan.ordinaryList_source sep e.symm (hql (.inl o))).symm
  have goneEdge {i : Index G P} (gone : ¬ active i) {u v : V}
      (hu : u ∈ (selected i).vertices) (hv : v ∉ (selected i).vertices) (e : G.Adj u v) :
      f u ≠ f v := by
    obtain ⟨s,hs⟩ : ∃ w, (selected i).SharedOutside w := Classical.not_not.mp gone
    have tip := (selected i).exterior_edge_is_tip lo hu hv e
    have us : G.Adj u s := tip.elim (fun eq => eq ▸ hs.2.1) (fun eq => eq ▸ hs.2.2)
    have eqv := (selected i).unique_exterior_neighbor lo tip hv hs.1 e us
    subst v
    let o : Ordinary G P := ⟨s,shared_ordinary sep hs⟩
    have hOrd : f s = q (.inl o) := ordinaryAt o
    rw [diamondAt i u hu,hOrd]
    obtain ⟨a,b⟩ := (tSpec i).2 o hs
    rcases tip with rfl | rfl
    · simpa using a.symm
    · simpa using b.symm
  have representedValue (r : Vertex G P) {v : V} (h : represents r v) :
      f v = plan.value r (q r) v := by
    cases r with
    | inl o =>
      change v=o.val at h
      subst v
      exact ordinaryAt o
    | inr d =>
      have hd : v ∈ (selected d.val).vertices :=
        (MarkedDiamond.mem_vertices _).mpr (h.imp_right Or.inl)
      rw [diamondAt d.val v hd, (tSpec d.val).1 d.property]
      rfl
  have proper {u v : V} (e : G.Adj u v) : f u ≠ f v := by
    by_cases su : u ∈ sources G P
    · exact sourceEdge ⟨u,su⟩ e
    by_cases sv : v ∈ sources G P
    · exact (sourceEdge ⟨v,sv⟩ e.symm).symm
    by_cases together : ∃ i : Index G P, u ∈ (selected i).vertices ∧ v ∈ (selected i).vertices
    · obtain ⟨i,hu,hv⟩ := together
      rw [diamondAt i u hu,diamondAt i v hv]
      exact (selected i).paint_proper _ hu hv e
    have outsideU (i : Index G P) (hu : u ∈ (selected i).vertices) : v ∉ (selected i).vertices :=
      fun hv => together ⟨i,hu,hv⟩
    have outsideV (i : Index G P) (hv : v ∈ (selected i).vertices) : u ∉ (selected i).vertices :=
      fun hu => together ⟨i,hu,hv⟩
    by_cases droppedU : ∃ i : Index G P, u ∈ (selected i).vertices ∧ ¬ active i
    · obtain ⟨i,hu,hi⟩ := droppedU
      exact goneEdge hi hu (outsideU i hu) e
    by_cases droppedV : ∃ i : Index G P, v ∈ (selected i).vertices ∧ ¬ active i
    · obtain ⟨i,hv,hi⟩ := droppedV
      exact (goneEdge hi hv (outsideV i hv) e.symm).symm
    obtain ⟨r,hr⟩ := crossing_rep lo e su outsideU (fun i hi => Classical.byContradiction
      (fun h => droppedU ⟨i,hi,h⟩))
    obtain ⟨s,hs⟩ := crossing_rep lo e.symm sv outsideV (fun i hi => Classical.byContradiction
      (fun h => droppedV ⟨i,hi,h⟩))
    intro eq
    exact hqp r s ⟨u,v,hr,hs,e,(representedValue r hr).symm.trans (eq.trans (representedValue s hs))⟩
  refine ⟨SimpleGraph.Coloring.mk f (fun e => proper e),?_⟩
  intro v
  change f v ∈ L v
  rcases vertex_cases (G := G) (P := P) v with hs | ⟨i,hi⟩ | ho
  · let s : Source G P := ⟨v,hs⟩
    change f s.val ∈ L s.val
    rw [sourceAt]
    exact plan.source_mem s
  · rw [diamondAt i v hi]
    exact (selected i).paint_mem _ hi
  · let o : Ordinary G P := ⟨v,ho⟩
    change f o.val ∈ L o.val
    rw [ordinaryAt]
    exact plan.ordinaryList_mem (hql (.inl o))

end Casselgren.Contraction

