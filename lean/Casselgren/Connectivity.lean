import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Embedding

/-!
The finite simple-graph structure used in the proof of the DP-degree
theorem of Bernshteyn, Kostochka and Pron (arXiv:1609.00763, Lemmas 15 and 18).
-/

namespace Casselgren.Connectivity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A weak map may collapse an edge, but still takes a walk to a reachability witness. -/
theorem reachable_of_edge_or_eq (f : V → W)
    (mapEdge : ∀ ⦃x y⦄, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    {x y : V} (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | cons hEdge _ ih =>
    rcases mapEdge hEdge with he | hAdj
    · rw [he]
      exact ih
    · exact hAdj.reachable.trans ih

private theorem induce_preconnected_of_retraction {T : Set V} (hConn : G.Preconnected)
    (f : V → T) (fixed : ∀ x : T, f x.val = x)
    (mapEdge : ∀ ⦃x y⦄, G.Adj x y → f x = f y ∨ (G.induce T).Adj (f x) (f y)) :
    (G.induce T).Preconnected := by
  intro x y
  have h := reachable_of_edge_or_eq f mapEdge (hConn x.val y.val)
  simpa only [fixed] using h

/-- Joining two connected induced pieces with a common point preserves reachability. -/
theorem induce_union_preconnected {S T : Set V}
    (hS : (G.induce S).Preconnected) (hT : (G.induce T).Preconnected)
    {w : V} (hwS : w ∈ S) (hwT : w ∈ T) : (G.induce (S ∪ T)).Preconnected := by
  have left : S ⊆ S ∪ T := fun _ h => Or.inl h
  have right : T ⊆ S ∪ T := fun _ h => Or.inr h
  let center : ↥(S ∪ T) := ⟨w, Or.inl hwS⟩
  have toCenter (x : ↥(S ∪ T)) : (G.induce (S ∪ T)).Reachable x center := by
    rcases x.property with hx | hx
    · exact (hS ⟨x.val, hx⟩ ⟨w, hwS⟩).map (G.induceHomOfLE left).toHom
    · exact (hT ⟨x.val, hx⟩ ⟨w, hwT⟩).map (G.induceHomOfLE right).toHom
  exact fun x y => (toCenter x).trans (toCenter y).symm

/-- The nonempty interior S meets its complement only through the boundary vertex w. -/
structure Side (G : SimpleGraph V) (w : V) (S : Set V) : Prop where
  nonempty : S.Nonempty
  boundary_not_mem : w ∉ S
  edge_ends : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S ∨ y = w

/-- The boundary and its interior form a block with no cut vertex. -/
structure LeafSide (G : SimpleGraph V) (w : V) (S : Set V) : Prop extends Side G w S where
  deletion_preconnected : ∀ x ∈ insert w S,
    (G.induce ((insert w S) \ ({x} : Set V))).Preconnected

theorem Side.block_connected {w : V} {S : Set V} (side : Side G w S)
    (hConn : G.Preconnected) : (G.induce (insert w S)).Connected := by
  classical
  let B : Set V := insert w S
  have hw : w ∈ B := Or.inl rfl
  let retract (x : V) : B := if hx : x ∈ B then ⟨x, hx⟩ else ⟨w, hw⟩
  refine { preconnected := ?_, nonempty := ⟨⟨w, hw⟩⟩ }
  apply induce_preconnected_of_retraction hConn retract
  · intro x
    simp [retract, x.property]
  · intro x y hAdj
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · exact Or.inr (by simpa only [retract, dif_pos hx, dif_pos hy, SimpleGraph.induce_adj] using hAdj)
    · rcases hx with hEq | hxS
      · subst x
        exact Or.inl (by simp [retract, hw, hy])
      · rcases side.edge_ends hxS hAdj with hYS | he
        · exact (hy (Or.inr hYS)).elim
        · exact (hy (Or.inl he)).elim
    · rcases hy with hEq | hyS
      · subst y
        exact Or.inl (by simp [retract, hw, hx])
      · rcases side.edge_ends hyS (G.adj_symm hAdj) with hXS | he
        · exact (hx (Or.inr hXS)).elim
        · exact (hx (Or.inl he)).elim
    · exact Or.inl (by simp [retract, hx, hy])

theorem Side.compl_connected {w : V} {S : Set V} (side : Side G w S)
    (hConn : G.Preconnected) : (G.induce Sᶜ).Connected := by
  classical
  let retract (x : V) : ↥(Sᶜ) :=
    if hx : x ∈ S then ⟨w, side.boundary_not_mem⟩ else ⟨x, hx⟩
  refine { preconnected := ?_, nonempty := ⟨⟨w, side.boundary_not_mem⟩⟩ }
  apply induce_preconnected_of_retraction hConn retract
  · intro x
    exact dif_neg x.property
  · intro x y hAdj
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact Or.inl (by simp [retract, hx, hy])
    · have he := (side.edge_ends hx hAdj).resolve_left hy
      subst y
      exact Or.inl (by simp [retract, hx, side.boundary_not_mem])
    · have he := (side.edge_ends hy (G.adj_symm hAdj)).resolve_left hx
      subst x
      exact Or.inl (by simp [retract, hy, side.boundary_not_mem])
    · exact Or.inr (by simpa only [retract, dif_neg hx, dif_neg hy, SimpleGraph.induce_adj] using hAdj)

/-- The ambient vertices of one component of an induced graph. -/
def reachableSet (T : Set V) (a : T) : Set V :=
  {x | ∃ hx : x ∈ T, (G.induce T).Reachable a ⟨x, hx⟩}

theorem reachableSet_subset {T : Set V} (a : T) : reachableSet (G := G) T a ⊆ T :=
  fun _ ⟨hx, _⟩ => hx

theorem self_mem_reachableSet {T : Set V} (a : T) : a.val ∈ reachableSet (G := G) T a :=
  ⟨a.property, .refl a⟩

theorem reachableSet_of_adj {T : Set V} {a : T} {x y : V}
    (hx : x ∈ reachableSet (G := G) T a) (hy : y ∈ T) (hAdj : G.Adj x y) :
    y ∈ reachableSet (G := G) T a := by
  obtain ⟨hx, hReach⟩ := hx
  have hEdge : (G.induce T).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hAdj
  exact ⟨hy, hReach.trans hEdge.reachable⟩

theorem not_mem_reachableSet {T : Set V} {a b : T}
    (h : ¬ (G.induce T).Reachable a b) : b.val ∉ reachableSet (G := G) T a :=
  fun ⟨_, hReach⟩ => h hReach

theorem sideOfComponent (w : V) (a : ↥(({w} : Set V)ᶜ)) :
    Side G w (reachableSet (G := G) (({w} : Set V)ᶜ) a) where
  nonempty := ⟨a.val, self_mem_reachableSet a⟩
  boundary_not_mem := fun h => (reachableSet_subset a h) rfl
  edge_ends := by
    intro x y hx hAdj
    classical
    by_cases h : y = w
    · exact Or.inr h
    · exact Or.inl (reachableSet_of_adj hx h hAdj)

private theorem disconnected_pair_avoiding {T : Set V}
    (hNot : ¬ (G.induce T).Preconnected) (w : V) :
    ∃ a b : T, ¬ (G.induce T).Reachable a b ∧ w ∉ reachableSet (G := G) T a := by
  classical
  obtain ⟨a, ha⟩ := not_forall.mp hNot
  obtain ⟨b, hab⟩ := not_forall.mp ha
  by_cases hw : w ∈ T
  · let p : T := ⟨w, hw⟩
    by_cases hap : (G.induce T).Reachable a p
    · have hbp : ¬ (G.induce T).Reachable b p := fun h => hab (hap.trans h.symm)
      exact ⟨b, p, hbp, not_mem_reachableSet hbp⟩
    · exact ⟨a, p, hap, not_mem_reachableSet hap⟩
  · exact ⟨a, b, hab, fun h => hw (reachableSet_subset a h)⟩

/- A cut inside a side separates off a strictly smaller side away from its old boundary. -/
private theorem shrinkSide {w : V} {S : Set V} (side : Side G w S)
    {cut : V} (hc : cut ∈ insert w S)
    (hNot : ¬ (G.induce ((insert w S) \ ({cut} : Set V))).Preconnected) :
    ∃ T : Set V, Side G cut T ∧ T ⊂ S ∧ insert cut T ⊆ insert w S := by
  classical
  let B : Set V := insert w S
  let P : Set V := B \ ({cut} : Set V)
  obtain ⟨a, b, hab, hw⟩ := disconnected_pair_avoiding hNot w
  let T := reachableSet (G := G) P a
  have hInside : T ⊆ S := by
    intro x hx
    rcases (reachableSet_subset a hx).1 with he | hxS
    · exact (hw (Eq.mp (congrArg (fun u => u ∈ T) he) hx)).elim
    · exact hxS
  have hStrict : T ⊂ S := by
    apply lt_of_le_of_ne hInside
    intro hEq
    by_cases he : cut = w
    · have bS : b.val ∈ S := b.property.1.resolve_left (fun e => b.property.2 (e.trans he.symm))
      have bT : b.val ∈ T := by rw [hEq]; exact bS
      exact not_mem_reachableSet hab bT
    · have cutS : cut ∈ S := hc.resolve_left he
      have cutT : cut ∈ T := hEq.symm ▸ cutS
      exact (reachableSet_subset a cutT).2 rfl
  refine ⟨T, ⟨⟨a.val, self_mem_reachableSet a⟩, ?_, ?_⟩, hStrict, ?_⟩
  · exact fun h => (reachableSet_subset a h).2 rfl
  · intro x y hx hAdj
    by_cases hy : y = cut
    · exact Or.inr hy
    · have hyB : y ∈ B := by
        rcases side.edge_ends (hInside hx) hAdj with hyS | he
        · exact Or.inr hyS
        · exact Or.inl he
      exact Or.inl (reachableSet_of_adj hx ⟨hyB, hy⟩ hAdj)
  · intro x hx
    exact hx.elim (fun he => he.symm ▸ hc) (fun h => Or.inr (hInside h))

/-- Refine any nonempty side to a leaf side whose full block stays in the original block. -/
theorem exists_leafSide_within [Finite V] {w : V} {S : Set V} (side : Side G w S) :
    ∃ (b : V) (T : Set V), LeafSide G b T ∧ T ⊆ S ∧ insert b T ⊆ insert w S := by
  classical
  have existsSize : ∃ n : Nat, ∃ (b : V) (T : Set V), Side G b T ∧ T ⊆ S ∧
      insert b T ⊆ insert w S ∧ T.ncard = n :=
    ⟨S.ncard, w, S, side, le_rfl, le_rfl, rfl⟩
  obtain ⟨b, T, hSide, hT, hBlock, hCard⟩ := Nat.find_spec existsSize
  refine ⟨b, T, ⟨hSide, ?_⟩, hT, hBlock⟩
  intro x hx
  by_contra hConn
  obtain ⟨P, hP, hStrict, hSub⟩ := shrinkSide hSide hx hConn
  have smaller : P.ncard < T.ncard := Set.ncard_lt_ncard hStrict
  have hLeast := Nat.find_min' existsSize ⟨x, P, hP, hStrict.le.trans hT, hSub.trans hBlock, rfl⟩
  omega

/-- Two distinct components on opposite sides of a cut contain leaf sides. -/
theorem exists_two_leafSides [Finite V] {w : V}
    (hNot : ¬ (G.induce (({w} : Set V)ᶜ)).Preconnected) :
    ∃ (b₁ b₂ : V) (S₁ S₂ : Set V),
      LeafSide G b₁ S₁ ∧ LeafSide G b₂ S₂ ∧ Disjoint S₁ S₂ ∧
      b₁ ∉ S₂ ∧ b₂ ∉ S₁ ∧ insert b₁ S₁ ≠ Set.univ ∧ insert b₂ S₂ ≠ Set.univ := by
  classical
  obtain ⟨a, ha⟩ := not_forall.mp hNot
  obtain ⟨b, hab⟩ := not_forall.mp ha
  let P := reachableSet (G := G) (({w} : Set V)ᶜ) a
  let Q := reachableSet (G := G) (({w} : Set V)ᶜ) b
  have hP : Side G w P := sideOfComponent w a
  have hQ : Side G w Q := sideOfComponent w b
  have hDisj : Disjoint P Q := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_, hA⟩ := hx
    obtain ⟨_, hB⟩ := hy
    exact hab (hA.trans hB.symm)
  obtain ⟨x, X, hX, hXP, hFullX⟩ := exists_leafSide_within hP
  obtain ⟨y, Y, hY, hYQ, hFullY⟩ := exists_leafSide_within hQ
  have hXno : x ∉ Q := by
    intro hx
    rcases hFullX (show x ∈ insert x X from Or.inl rfl) with he | hp
    · exact hQ.boundary_not_mem (he ▸ hx)
    · exact Set.disjoint_left.mp hDisj hp hx
  have hYno : y ∉ P := by
    intro hy
    rcases hFullY (show y ∈ insert y Y from Or.inl rfl) with he | hq
    · exact hP.boundary_not_mem (he ▸ hy)
    · exact Set.disjoint_left.mp hDisj hy hq
  refine ⟨x, y, X, Y, hX, hY, hDisj.mono hXP hYQ, fun h => hXno (hYQ h),
    fun h => hYno (hXP h), ?_, ?_⟩
  · intro hEq
    have hmem : b.val ∈ insert x X := hEq ▸ Set.mem_univ b.val
    exact (hFullX hmem).elim b.property (not_mem_reachableSet hab)
  · intro hEq
    have hmem : a.val ∈ insert y Y := hEq ▸ Set.mem_univ a.val
    exact (hFullY hmem).elim a.property (not_mem_reachableSet (fun h => hab h.symm))

/-- A finite connected graph with a cut has a proper connected leaf block. -/
theorem exists_leafSide [Finite V] (hConn : G.Preconnected) {w : V}
    (hNot : ¬ (G.induce (({w} : Set V)ᶜ)).Preconnected) :
    ∃ (b : V) (S : Set V), LeafSide G b S ∧ insert b S ≠ Set.univ ∧
      (G.induce (insert b S)).Connected ∧ (G.induce Sᶜ).Connected := by
  obtain ⟨b, _, S, _, hLeaf, _, _, _, _, hProper, _⟩ := exists_two_leafSides hNot
  exact ⟨b, S, hLeaf, hProper, hLeaf.toSide.block_connected hConn, hLeaf.toSide.compl_connected hConn⟩

private theorem core_of_two_sides_preconnected (hConn : G.Preconnected)
    {b₁ b₂ : V} {S₁ S₂ : Set V} (h₁ : Side G b₁ S₁) (h₂ : Side G b₂ S₂)
    (hDisj : Disjoint S₁ S₂) (hB₁ : b₁ ∉ S₂) (hB₂ : b₂ ∉ S₁) :
    (G.induce (S₁ ∪ S₂)ᶜ).Preconnected := by
  classical
  let C : Set V := (S₁ ∪ S₂)ᶜ
  have hb₁ : b₁ ∈ C := fun h => h.elim h₁.boundary_not_mem hB₁
  have hb₂ : b₂ ∈ C := fun h => h.elim hB₂ h₂.boundary_not_mem
  let retract (x : V) : C :=
    if hx₁ : x ∈ S₁ then ⟨b₁, hb₁⟩
    else if hx₂ : x ∈ S₂ then ⟨b₂, hb₂⟩
    else ⟨x, fun h => h.elim hx₁ hx₂⟩
  have fold₁ {x y : V} (hx : x ∈ S₁) (hAdj : G.Adj x y) : retract x = retract y := by
    rcases h₁.edge_ends hx hAdj with hy | he
    · simp [retract, hx, hy]
    · subst y
      simp [retract, hx, h₁.boundary_not_mem, hB₁]
  have fold₂ {x y : V} (hx : x ∈ S₂) (hAdj : G.Adj x y) : retract x = retract y := by
    have hx₁ : x ∉ S₁ := fun h => Set.disjoint_left.mp hDisj h hx
    rcases h₂.edge_ends hx hAdj with hy | he
    · have hy₁ : y ∉ S₁ := fun h => Set.disjoint_left.mp hDisj h hy
      simp [retract, hx₁, hx, hy₁, hy]
    · subst y
      simp [retract, hx₁, hx, hB₂, h₂.boundary_not_mem]
  apply induce_preconnected_of_retraction hConn retract
  · intro x
    have hn₁ : x.val ∉ S₁ := fun h => x.property (Or.inl h)
    have hn₂ : x.val ∉ S₂ := fun h => x.property (Or.inr h)
    simp [retract, hn₁, hn₂]
  · intro x y hAdj
    by_cases hx₁ : x ∈ S₁
    · exact Or.inl (fold₁ hx₁ hAdj)
    by_cases hy₁ : y ∈ S₁
    · exact Or.inl (fold₁ hy₁ (G.adj_symm hAdj)).symm
    by_cases hx₂ : x ∈ S₂
    · exact Or.inl (fold₂ hx₂ hAdj)
    by_cases hy₂ : y ∈ S₂
    · exact Or.inl (fold₂ hy₂ (G.adj_symm hAdj)).symm
    exact Or.inr (by simpa only [retract, dif_neg hx₁, dif_neg hy₁, dif_neg hx₂, dif_neg hy₂,
      SimpleGraph.induce_adj] using hAdj)

/-- One interior vertex can be removed from each of two separate leaf blocks. -/
theorem delete_two_leaf_interiors_connected (hConn : G.Preconnected)
    {b₁ b₂ : V} {S₁ S₂ : Set V} (h₁ : LeafSide G b₁ S₁) (h₂ : LeafSide G b₂ S₂)
    (hDisj : Disjoint S₁ S₂) (hB₁ : b₁ ∉ S₂) (hB₂ : b₂ ∉ S₁)
    {x y : V} (hx : x ∈ S₁) (hy : y ∈ S₂) :
    (G.induce (({x, y} : Set V)ᶜ)).Connected := by
  classical
  let C : Set V := (S₁ ∪ S₂)ᶜ
  let L : Set V := insert b₁ S₁ \ ({x} : Set V)
  let R : Set V := insert b₂ S₂ \ ({y} : Set V)
  have hCore : (G.induce C).Preconnected :=
    core_of_two_sides_preconnected hConn h₁.toSide h₂.toSide hDisj hB₁ hB₂
  have hL : (G.induce L).Preconnected := h₁.deletion_preconnected x (Or.inr hx)
  have hR : (G.induce R).Preconnected := h₂.deletion_preconnected y (Or.inr hy)
  have hb₁ : b₁ ∈ C := fun h => h.elim h₁.boundary_not_mem hB₁
  have hb₂ : b₂ ∈ C := fun h => h.elim hB₂ h₂.boundary_not_mem
  have hbL : b₁ ∈ L := ⟨Or.inl rfl, fun he => h₁.boundary_not_mem
    (Eq.mp (congrArg (fun u => u ∈ S₁) (Set.mem_singleton_iff.mp he).symm) hx)⟩
  have hbR : b₂ ∈ R := ⟨Or.inl rfl, fun he => h₂.boundary_not_mem
    (Eq.mp (congrArg (fun u => u ∈ S₂) (Set.mem_singleton_iff.mp he).symm) hy)⟩
  have hParts := induce_union_preconnected (induce_union_preconnected hCore hL hb₁ hbL)
    hR (show b₂ ∈ C ∪ L from Or.inl hb₂) hbR
  have hSet : (C ∪ L) ∪ R = (({x, y} : Set V)ᶜ) := by
    ext u
    constructor
    · intro h hDel
      rcases hDel with (he | he)
      · subst u
        rcases h with (h | h) | h
        · exact h (Or.inl hx)
        · exact h.2 rfl
        · rcases h.1 with hEq | hS
          · exact hB₂ (Eq.mp (congrArg (fun u => u ∈ S₁) hEq) hx)
          · exact Set.disjoint_left.mp hDisj hx hS
      · subst u
        rcases h with (h | h) | h
        · exact h (Or.inr hy)
        · rcases h.1 with hEq | hS
          · exact hB₁ (Eq.mp (congrArg (fun u => u ∈ S₂) hEq) hy)
          · exact Set.disjoint_left.mp hDisj hS hy
        · exact h.2 rfl
    · intro hu
      by_cases hs₁ : u ∈ S₁
      · exact Or.inl (Or.inr ⟨Or.inr hs₁, fun h => hu (Or.inl h)⟩)
      by_cases hs₂ : u ∈ S₂
      · exact Or.inr ⟨Or.inr hs₂, fun h => hu (Or.inr h)⟩
      · exact Or.inl (Or.inl (fun h => h.elim hs₁ hs₂))
  rw [hSet] at hParts
  exact { preconnected := hParts, nonempty := ⟨⟨b₁, hSet ▸ (Or.inl (Or.inl hb₁) :
    b₁ ∈ (C ∪ L) ∪ R)⟩⟩ }

/-- A walk cannot leave a set closed under taking neighbors. -/
theorem mem_of_reachable_of_closed {T : Set V}
    (closed : ∀ ⦃x y⦄, x ∈ T → G.Adj x y → y ∈ T) {x y : V}
    (h : G.Reachable x y) (hx : x ∈ T) : y ∈ T := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hAdj _ ih => exact ih (closed hx hAdj)

/-- If every single deletion is preconnected, the removed vertex must see the
interior of every side of its deletion graph. -/
theorem sees_side_in_deletion (hDelete : ∀ x : V, (G.induce (({x} : Set V)ᶜ)).Preconnected)
    (v : V) {b : ↥(({v} : Set V)ᶜ)} {S : Set ↥(({v} : Set V)ᶜ)}
    (side : Side (G.induce (({v} : Set V)ᶜ)) b S) :
    ∃ x ∈ S, G.Adj v x.val := by
  classical
  by_contra hn
  let D : Set V := ({b.val} : Set V)ᶜ
  let inner : Set D := {x | ∃ hx : x.val ≠ v, (⟨x.val, hx⟩ : ↥(({v} : Set V)ᶜ)) ∈ S}
  have closed ⦃x y : D⦄ (hx : x ∈ inner) (hAdj : (G.induce D).Adj x y) : y ∈ inner := by
    obtain ⟨hxv, hxS⟩ := hx
    by_cases hyv : y.val = v
    · have hEdge : G.Adj x.val y.val := hAdj
      rw [hyv] at hEdge
      exact (hn ⟨⟨x.val, hxv⟩, hxS, G.adj_symm hEdge⟩).elim
    · have hEdge : (G.induce (({v} : Set V)ᶜ)).Adj ⟨x.val, hxv⟩ ⟨y.val, hyv⟩ := hAdj
      rcases side.edge_ends hxS hEdge with hYS | hYS
      · exact ⟨hyv, hYS⟩
      · exact (y.property (congrArg Subtype.val hYS)).elim
  obtain ⟨x, hx⟩ := side.nonempty
  have xIn : x.val ∈ D := fun he => side.boundary_not_mem (Subtype.ext he ▸ hx)
  have vIn : v ∈ D := Ne.symm b.property
  have hReach := hDelete b.val ⟨x.val, xIn⟩ ⟨v, vIn⟩
  obtain ⟨hNe, _⟩ := mem_of_reachable_of_closed closed hReach ⟨x.property, hx⟩
  exact hNe rfl

/-- A non-universal vertex in a connected graph has a distance-two vertex. -/
theorem exists_distance_two (hConn : G.Preconnected) (v : V) (hNon : ¬ G.IsUniversal v) :
    ∃ z w : V, z ≠ v ∧ ¬ G.Adj v z ∧ G.Adj v w ∧ G.Adj w z := by
  classical
  by_contra hn
  let S : Set V := insert v (G.neighborSet v)
  have closed ⦃x y : V⦄ (hx : x ∈ S) (hAdj : G.Adj x y) : y ∈ S := by
    rcases hx with rfl | hx
    · exact Or.inr hAdj
    by_contra hY
    have hy₁ : y ≠ v := fun he => hY (Or.inl he)
    have hy₂ : ¬ G.Adj v y := fun he => hY (Or.inr he)
    exact hn ⟨y, x, hy₁, hy₂, hx, hAdj⟩
  apply hNon
  intro w hne
  exact (mem_of_reachable_of_closed closed (hConn v w) (Or.inl rfl)).resolve_left hne.symm

private theorem preconnected_of_nested_induce {D : Set V} {T : Set D} {U : Set V}
    (hConn : ((G.induce D).induce T).Preconnected)
    (same : ∀ x : V, x ∈ U ↔ ∃ hx : x ∈ D, (⟨x, hx⟩ : D) ∈ T) :
    (G.induce U).Preconnected := by
  let map : (G.induce D).induce T →g G.induce U :=
    { toFun := fun x => ⟨x.val.val, (same x.val.val).mpr ⟨x.val.property, x.property⟩⟩
      map_rel' := fun h => h }
  apply SimpleGraph.Preconnected.map map ?_ hConn
  intro x
  obtain ⟨hxD, hxT⟩ := (same x.val).mp x.property
  exact ⟨⟨⟨x.val, hxD⟩, hxT⟩, Subtype.ext rfl⟩

theorem induce_insert_connected {S : Set V} (hConn : (G.induce S).Preconnected)
    {v t : V} (ht : t ∈ S) (hAdj : G.Adj v t) :
    (G.induce (insert v S)).Connected := by
  let U : Set V := insert v S
  let a : U := ⟨t, Or.inr ht⟩
  let inc : G.induce S ↪g G.induce U := G.induceHomOfLE (fun _ h => Or.inr h)
  have reachCenter (x : U) : (G.induce U).Reachable x a := by
    rcases x.property with hx | hx
    · have hEdge : (G.induce U).Adj x a := by
        change G.Adj x.val t
        rw [hx]
        exact hAdj
      exact hEdge.reachable
    · exact (hConn ⟨x.val, hx⟩ ⟨t, ht⟩).map inc.toHom
  exact { preconnected := fun x y => (reachCenter x).trans (reachCenter y).symm
          nonempty := ⟨a⟩ }

private theorem third_neighbor [Finite V] {v x y : V} (hxy : x ≠ y)
    (hDegree : 3 ≤ (G.neighborSet v).ncard) : ∃ t, G.Adj v t ∧ t ≠ x ∧ t ≠ y := by
  classical
  by_contra hNone
  have hSub : G.neighborSet v ⊆ ({x, y} : Set V) := by
    intro t ht
    by_contra hNot
    exact hNone ⟨t, ht, fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩
  have hCard := Set.ncard_le_ncard hSub
  rw [Set.ncard_pair hxy] at hCard
  omega

private theorem nonedge_of_not_complete (hNotTop : G ≠ ⊤) :
    ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  by_contra hn
  apply hNotTop
  ext x y
  constructor
  · exact G.ne_of_adj
  · intro hne
    by_contra hAdj
    exact hn ⟨x, y, hne, hAdj⟩

/-- The graph-theoretic conclusion used by the simple-graph DP Brooks proof.
Any vertex of degree at least three serves for the cut decomposition. -/
theorem brooks_pair [Finite V] (hConn : G.Connected)
    (hDelete : ∀ x : V, (G.induce (({x} : Set V)ᶜ)).Preconnected)
    (hNotTop : G ≠ ⊤) (v : V) (hDegree : 3 ≤ (G.neighborSet v).ncard) :
    ∃ x z w : V, x ≠ z ∧ ¬ G.Adj x z ∧ G.Adj x w ∧ G.Adj z w ∧
      (G.induce (({x, z} : Set V)ᶜ)).Connected := by
  classical
  by_cases hvUniversal : G.IsUniversal v
  · obtain ⟨x, z, hNe, hNonEdge⟩ := nonedge_of_not_complete hNotTop
    have hvx : v ≠ x := by
      intro he
      subst x
      exact hNonEdge (hvUniversal hNe)
    have hvz : v ≠ z := by
      intro he
      subst z
      exact hNonEdge (G.adj_symm (hvUniversal hNe.symm))
    let center : ↥(({x, z} : Set V)ᶜ) := ⟨v, fun h => h.elim hvx hvz⟩
    have centerUniversal : (G.induce (({x, z} : Set V)ᶜ)).IsUniversal center :=
      fun _ hn => hvUniversal (fun e => hn (Subtype.ext e))
    exact ⟨x, z, v, hNe, hNonEdge, G.adj_symm (hvUniversal hvx),
      G.adj_symm (hvUniversal hvz), SimpleGraph.Connected.of_isUniversal centerUniversal⟩
  · let D : Set V := ({v} : Set V)ᶜ
    let K := G.induce D
    by_cases hNoCut : ∀ b : D, (K.induce (({b} : Set D)ᶜ)).Preconnected
    · obtain ⟨z, w, hzv, hNonEdge, hvw, hwz⟩ := exists_distance_two hConn.preconnected v hvUniversal
      let Z : D := ⟨z, hzv⟩
      have hPre : (G.induce (({v, z} : Set V)ᶜ)).Preconnected := by
        apply preconnected_of_nested_induce (hNoCut Z)
        intro x
        constructor
        · intro h
          exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr (congrArg Subtype.val e))⟩
        · rintro ⟨hv, hz⟩ he
          exact he.elim hv (fun e => hz (Subtype.ext e))
      have hw : w ∈ (({v, z} : Set V)ᶜ) :=
        fun h => h.elim (G.ne_of_adj hvw).symm (G.ne_of_adj hwz)
      exact ⟨v, z, w, hzv.symm, hNonEdge, hvw, G.adj_symm hwz,
        { preconnected := hPre, nonempty := ⟨⟨w, hw⟩⟩ }⟩
    · obtain ⟨cut, hCut⟩ := not_forall.mp hNoCut
      obtain ⟨b₁, b₂, S₁, S₂, leaf₁, leaf₂, hDisj, hB₁, hB₂, _, _⟩ :=
        exists_two_leafSides hCut
      obtain ⟨x, hx, hvx⟩ := sees_side_in_deletion hDelete v leaf₁.toSide
      obtain ⟨z, hz, hvz⟩ := sees_side_in_deletion hDelete v leaf₂.toSide
      have hNe : x.val ≠ z.val := fun he => Set.disjoint_left.mp hDisj (Subtype.ext he ▸ hx) hz
      have hNonEdge : ¬ G.Adj x.val z.val := by
        intro hEdge
        rcases leaf₁.edge_ends hx (show K.Adj x z from hEdge) with hIn | hEq
        · exact Set.disjoint_left.mp hDisj hIn hz
        · exact hB₁ (hEq ▸ hz)
      have hTwo := delete_two_leaf_interiors_connected (hDelete v) leaf₁ leaf₂ hDisj hB₁ hB₂ hx hz
      let U : Set V := {u | u ≠ v ∧ u ≠ x.val ∧ u ≠ z.val}
      have hPre : (G.induce U).Preconnected := by
        apply preconnected_of_nested_induce hTwo.preconnected
        intro u
        constructor
        · rintro ⟨hu, hx, hz⟩
          exact ⟨hu, fun h => h.elim (fun e => hx (congrArg Subtype.val e))
            (fun e => hz (congrArg Subtype.val e))⟩
        · rintro ⟨hu, ht⟩
          exact ⟨hu, fun e => ht (Or.inl (Subtype.ext e)), fun e => ht (Or.inr (Subtype.ext e))⟩
      obtain ⟨t, hvt, htx, htz⟩ := third_neighbor hNe hDegree
      have hJoin := induce_insert_connected hPre (show t ∈ U from ⟨(G.ne_of_adj hvt).symm, htx, htz⟩) hvt
      have hSets : insert v U = (({x.val, z.val} : Set V)ᶜ) := by
        ext u
        constructor
        · rintro (rfl | hU) hDel
          · exact hDel.elim (Ne.symm x.property) (Ne.symm z.property)
          · exact hDel.elim hU.2.1 hU.2.2
        · intro hu
          by_cases he : u = v
          · exact Or.inl he
          · exact Or.inr ⟨he, fun e => hu (Or.inl e), fun e => hu (Or.inr e)⟩
      rw [hSets] at hJoin
      exact ⟨x.val, z.val, v, hNe, hNonEdge, G.adj_symm hvx, G.adj_symm hvz, hJoin⟩

/-- In the K4-free special case, degree at least three already rules out
the complete graph. -/
theorem brooks_pair_of_cliqueFree [Finite V] (hConn : G.Connected)
    (hDelete : ∀ x : V, (G.induce (({x} : Set V)ᶜ)).Preconnected)
    (hFree : G.CliqueFree 4) (v : V) [Fintype (G.neighborSet v)]
    (hDegree : 3 ≤ G.degree v) :
    ∃ x z w : V, x ≠ z ∧ ¬ G.Adj x z ∧ G.Adj x w ∧ G.Adj z w ∧
      (G.induce (({x, z} : Set V)ᶜ)).Connected := by
  have degree : 3 ≤ (G.neighborSet v).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact hDegree
  apply brooks_pair hConn hDelete ?_ v degree
  intro hTop
  have hCard := Set.ncard_le_ncard (Set.subset_univ (insert v (G.neighborSet v)))
  rw [Set.ncard_insert_of_notMem (show v ∉ G.neighborSet v from G.irrefl),
    Set.ncard_univ] at hCard
  have hFour : 4 ≤ Nat.card V := by omega
  let f : Fin 4 ↪ V := (Fin.castLEEmb hFour).trans
    (Nat.equivFinOfCardPos (by omega : Nat.card V ≠ 0)).symm.toEmbedding
  apply ((SimpleGraph.not_cliqueFree_iff_top_isContained (G := G) 4).mpr ?_) hFree
  rw [hTop]
  exact (SimpleGraph.Embedding.completeGraph f).isContained

end Casselgren.Connectivity
