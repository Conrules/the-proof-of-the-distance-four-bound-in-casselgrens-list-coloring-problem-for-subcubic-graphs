import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Finite simple-graph form of the degree-cover lemmas of Bernshteyn,
Kostochka and Pron (arXiv:1609.00763, Lemmas 12--15). -/

namespace Casselgren.DP
open Finset

universe u v
variable {V : Type u} {Color : Type v} {G : SimpleGraph V} [DecidableEq Color]

/-- The matching between the two lists on an edge is represented by its
    symmetric conflict relation. Vertex lists need not be disjoint. -/
structure Cover (G : SimpleGraph V) (Color : Type v) [DecidableEq Color] where
  lists : V → Finset Color
  conflict : V → Color → V → Color → Prop
  symm : ∀ {u a v b}, conflict u a v b → conflict v b u a
  edge : ∀ {u a v b}, conflict u a v b → G.Adj u v
  matching : ∀ {u a v b c}, a ∈ lists u → b ∈ lists v → c ∈ lists v →
    conflict u a v b → conflict u a v c → b = c

namespace Cover

variable (K : Cover G Color)

def Colorable : Prop :=
  ∃ f : V → Color, (∀ v, f v ∈ K.lists v) ∧
    ∀ u v, ¬ K.conflict u (f u) v (f v)

def ProperOn (A : Finset V) (f : V → Color) : Prop :=
  (∀ v ∈ A, f v ∈ K.lists v) ∧ ∀ u ∈ A, ∀ v ∈ A, ¬ K.conflict u (f u) v (f v)

noncomputable def removed (A : Finset V) (f : V → Color) (v : V) : Finset Color := by
  classical
  exact (K.lists v).filter (fun b => ∃ u ∈ A, K.conflict u (f u) v b)

@[simp] theorem mem_removed {A : Finset V} {f : V → Color} {v : V} {b : Color} :
    b ∈ K.removed A f v ↔ b ∈ K.lists v ∧ ∃ u ∈ A, K.conflict u (f u) v b := by
  classical
  simp [removed]

theorem removed_subset (A : Finset V) (f : V → Color) (v : V) :
    K.removed A f v ⊆ K.lists v := fun _ h => (K.mem_removed.mp h).1

noncomputable def available (A : Finset V) (f : V → Color) (v : V) : Finset Color :=
  K.lists v \ K.removed A f v

@[simp] theorem mem_available {A : Finset V} {f : V → Color} {v : V} {b : Color} :
    b ∈ K.available A f v ↔ b ∈ K.lists v ∧ ∀ u ∈ A, ¬ K.conflict u (f u) v b := by
  classical
  simp [available]
  tauto

theorem available_add_removed (A : Finset V) (f : V → Color) (v : V) :
    (K.available A f v).card + (K.removed A f v).card = (K.lists v).card :=
  Finset.card_sdiff_add_card_eq_card (K.removed_subset A f v)

/-- Delete the precolored vertices and discard exactly the options they forbid. -/
noncomputable def residual (A : Finset V) (f : V → Color) :
    Cover (G.induce ((↑A : Set V)ᶜ)) Color where
  lists v := K.available A f v
  conflict u a v b := K.conflict u.val a v.val b
  symm := K.symm
  edge := K.edge
  matching ha hb hc h h' := K.matching (K.mem_available.mp ha).1
    (K.mem_available.mp hb).1 (K.mem_available.mp hc).1 h h'

theorem lift_residual (A : Finset V) (f : V → Color) (hf : K.ProperOn A f)
    (h : (K.residual A f).Colorable) : K.Colorable := by
  classical
  obtain ⟨g,hg,hp⟩ := h
  let c := fun x : V => if hx : x ∈ A then f x else g ⟨x,hx⟩
  refine ⟨c, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ A
    · simpa [c,hx] using hf.1 x hx
    · simpa [c,hx] using (K.mem_available.mp (hg ⟨x,hx⟩)).1
  · intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simpa [c,hx,hy] using hf.2 x hx y hy
    · simpa [c,hx,hy] using (K.mem_available.mp (hg ⟨y,hy⟩)).2 x hx
    · intro hxy
      have rev := K.symm hxy
      exact (K.mem_available.mp (hg ⟨x,hx⟩)).2 y hy (by simpa [c,hx,hy] using rev)
    · simpa [c,hx,hy,residual] using hp ⟨x,hx⟩ ⟨y,hy⟩

variable [Fintype V] [DecidableRel G.Adj]

def DegreeFeasible : Prop := ∀ v, G.degree v ≤ (K.lists v).card

theorem removed_card_le [DecidableEq V] (A : Finset V) (f : V → Color) (v : V)
    (hf : ∀ u ∈ A, f u ∈ K.lists u) :
    (K.removed A f v).card ≤ (G.neighborFinset v ∩ A).card := by
  classical
  let pick (b : Color) : V :=
    if h : ∃ u ∈ A, K.conflict u (f u) v b then h.choose else v
  have spec {b : Color} (hb : b ∈ K.removed A f v) :
      pick b ∈ A ∧ K.conflict (pick b) (f (pick b)) v b := by
    have h := (K.mem_removed.mp hb).2
    simpa [pick,dif_pos h] using h.choose_spec
  apply Finset.card_le_card_of_injOn pick
  · intro b hb
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr (K.edge (spec hb).2).symm,(spec hb).1⟩
  · intro b hb c hc he
    change pick b = pick c at he
    have hbc := (spec hc).2
    rw [← he] at hbc
    exact K.matching (hf _ (spec hb).1) (K.mem_removed.mp hb).1 (K.mem_removed.mp hc).1
      (spec hb).2 hbc

section ResidualDegree
variable [DecidableEq V]

theorem residual_degree_sum (A : Finset V) (v : ↥((↑A : Set V)ᶜ)) :
    (G.induce ((↑A : Set V)ᶜ)).degree v + (G.neighborFinset v ∩ A).card = G.degree v := by
  classical
  have hc := congrArg Finset.card (G.map_neighborFinset_induce (s := (↑A : Set V)ᶜ) v)
  simp only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
  rw [hc, ← G.card_neighborFinset_eq_degree]
  have he : G.neighborFinset v ∩ ((↑A : Set V)ᶜ).toFinset = G.neighborFinset v \ A := by
    ext
    simp
  rw [he]
  exact Finset.card_sdiff_add_card_inter _ _

theorem residual_feasible (hdeg : K.DegreeFeasible) (A : Finset V) (f : V → Color)
    (hf : ∀ u ∈ A, f u ∈ K.lists u) : (K.residual A f).DegreeFeasible := by
  intro v
  change _ ≤ (K.available A f v).card
  have h1 := residual_degree_sum (G := G) A v
  have h2 := K.removed_card_le A f v hf
  have h3 := K.available_add_removed A f v
  have h4 := hdeg v
  omega

end ResidualDegree
section Greedy
variable [DecidableEq V]

omit [Fintype V] [DecidableRel G.Adj] in
theorem add_available {A : Finset V} {f : V → Color} (hf : K.ProperOn A f)
    {v : V} (hv : v ∉ A) {c : Color} (hc : c ∈ K.available A f v) :
    K.ProperOn (insert v A) (Function.update f v c) := by
  classical
  obtain ⟨hc',hconf⟩ := K.mem_available.mp hc
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · simpa using hc'
    · have hne : x ≠ v := fun eq => hv (eq ▸ hxA)
      simpa [Function.update_of_ne hne] using hf.1 _ hxA
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hxA <;> rcases Finset.mem_insert.mp hy with rfl | hyA
    · intro h
      exact (K.edge h).ne rfl
    · have hne : y ≠ x := fun eq => hv (eq ▸ hyA)
      intro h
      exact hconf y hyA (by simpa [Function.update_of_ne hne] using K.symm h)
    · have hne : x ≠ y := fun eq => hv (eq ▸ hxA)
      simpa [Function.update_of_ne hne] using hconf x hxA
    · have hnx : x ≠ v := fun eq => hv (eq ▸ hxA)
      have hny : y ≠ v := fun eq => hv (eq ▸ hyA)
      simpa [Function.update_of_ne hnx,Function.update_of_ne hny] using hf.2 x hxA y hyA

/-- List degeneracy on a finite vertex set. At the induction step restore a
    removed vertex whose list is larger than its number of neighbors in T. -/
theorem greedy_on [Nonempty Color] (S : Finset V)
    (thin : ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, (G.neighborFinset v ∩ T).card < (K.lists v).card) :
    ∃ f, K.ProperOn S f := by
  classical
  have aux (T : Finset V) : T ⊆ S → ∃ f, K.ProperOn T f := by
    induction T using Finset.eraseInduction with
    | H T ih =>
      intro hsub
      by_cases hT : T.Nonempty
      · obtain ⟨v,hv,smaller⟩ := thin T hsub hT
        obtain ⟨f,hf⟩ := ih v hv (Finset.erase_subset _ _ |>.trans hsub)
        have b1 := K.removed_card_le (T.erase v) f v hf.1
        have b2 := Finset.card_le_card (Finset.inter_subset_inter_left (s := G.neighborFinset v)
          (Finset.erase_subset v T))
        have b3 := K.available_add_removed (T.erase v) f v
        obtain ⟨c,hc⟩ := Finset.card_pos.mp
          (show 0 < (K.available (T.erase v) f v).card by omega)
        exact ⟨_,by simpa [Finset.insert_erase hv] using K.add_available hf (T.notMem_erase v) hc⟩
      · have he := Finset.not_nonempty_iff_eq_empty.mp hT
        exact ⟨fun _ => Classical.choice ‹Nonempty Color›,by simp [he,ProperOn]⟩
  exact aux S (by rfl)

end Greedy

omit [Fintype V] [DecidableRel G.Adj] in
private theorem walk_closed {T : Set V} (hc : ∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T)
    {u v : V} (p : G.Walk u v) : u ∈ T → v ∈ T := by
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih (hc _ hu _ h)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Every nonempty proper vertex set of a preconnected graph has a boundary edge. -/
theorem boundary_edge (hcon : G.Preconnected) {T : Set V} (ht : T.Nonempty)
    {w : V} (hw : w ∉ T) : ∃ u ∈ T, ∃ v ∉ T, G.Adj u v := by
  classical
  by_contra! h
  obtain ⟨u,hu⟩ := ht
  obtain ⟨p⟩ := hcon u w
  apply hw (walk_closed (T := T) ?_ p hu)
  intro a ha b hab
  by_contra hb
  exact h a ha b hb hab

theorem colorable_of_slack (hcon : G.Preconnected) (hdeg : K.DegreeFeasible)
    {w : V} (hslack : G.degree w < (K.lists w).card) : K.Colorable := by
  classical
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (K.lists w).card by omega)
  let : Nonempty Color := ⟨c⟩
  obtain ⟨f,hf⟩ := K.greedy_on Finset.univ (by
    intro T _ ht
    by_cases hw : w ∈ T
    · refine ⟨w,hw,lt_of_le_of_lt ?_ hslack⟩
      simpa using Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset w) (s₂ := T))
    · obtain ⟨u,hu,v,hv,edge⟩ := boundary_edge hcon (T := (T : Set V)) ht hw
      refine ⟨u,hu,lt_of_lt_of_le ?_ (hdeg u)⟩
      rw [← G.card_neighborFinset_eq_degree]
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset Finset.inter_subset_left).mpr
      exact ⟨v,(G.mem_neighborFinset u v).mpr edge,fun h => hv (Finset.mem_inter.mp h).2⟩)
  exact ⟨f,fun v => hf.1 _ (Finset.mem_univ v),fun u v => hf.2 _ (Finset.mem_univ u) _ (Finset.mem_univ v)⟩

theorem tight_of_bad (hc : G.Preconnected) (hd : K.DegreeFeasible) (bad : ¬ K.Colorable)
    (v : V) : (K.lists v).card = G.degree v := by
  have h := hd v
  by_contra he
  exact bad (K.colorable_of_slack hc hd (by omega : G.degree v < (K.lists v).card))

/-- A strict saving on deleted options creates slack in the residual cover. -/
theorem residual_slack [DecidableEq V] (hdeg : K.DegreeFeasible)
    (A : Finset V) (f : V → Color) (v : ↥((↑A : Set V)ᶜ))
    (save : (K.removed A f v).card < (G.neighborFinset v ∩ A).card) :
    (G.induce ((↑A : Set V)ᶜ)).degree v < ((K.residual A f).lists v).card := by
  change _ < (K.available A f v).card
  have h1 := residual_degree_sum (G := G) A v
  have h2 := K.available_add_removed A f v
  have h3 := hdeg v
  omega

/-- BKP Lemma 13 for a simple graph. Prescribing an unmatched option creates
    slack at the indicated neighbor. -/
theorem colorable_of_unmatched (hd : K.DegreeFeasible) {u v : V} (huv : G.Adj u v)
    (hdel : (G.induce ({u}ᶜ : Set V)).Preconnected)
    {a : Color} (ha : a ∈ K.lists u)
    (miss : ∀ b ∈ K.lists v, ¬ K.conflict u a v b) : K.Colorable := by
  classical
  let A : Finset V := {u}
  let f : V → Color := fun _ => a
  let v' : ↥((↑A : Set V)ᶜ) := ⟨v,by simpa [A] using huv.ne.symm⟩
  have proper : K.ProperOn A f := by
    refine ⟨?_,?_⟩
    · simpa [A,f] using ha
    · simp only [A,Finset.mem_singleton,forall_eq,f]
      intro e
      exact (K.edge e).ne rfl
  have none : K.removed A f v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb',z,hz,hc⟩ := K.mem_removed.mp hb
    have hz' : z=u := by simpa [A] using hz
    subst z
    exact miss _ hb' hc
  apply K.lift_residual A f proper
  have eA : (↑A : Set V) = {u} := by ext x; simp [A]
  apply (K.residual A f).colorable_of_slack (w := v')
      (by rw [eA]; exact hdel) (K.residual_feasible hd A f proper.1)
  apply K.residual_slack hd
  change (K.removed A f v).card < (G.neighborFinset v ∩ A).card
  rw [none,Finset.card_empty]
  exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr huv.symm, by simp [A]⟩⟩

/-- Every option is paired to exactly one option across each edge of a bad
    cover if the graph remains preconnected after the source is deleted. -/
theorem partner_of_bad (hd : K.DegreeFeasible) (bad : ¬ K.Colorable)
    {u v : V} (huv : G.Adj u v) (del : (G.induce ({u}ᶜ : Set V)).Preconnected)
    {a : Color} (ha : a ∈ K.lists u) :
    ∃! b, b ∈ K.lists v ∧ K.conflict u a v b := by
  classical
  have existsMatch : ∃ b ∈ K.lists v, K.conflict u a v b := by
    by_contra! miss
    exact bad (K.colorable_of_unmatched hd huv del ha miss)
  obtain ⟨b,hb,hm⟩ := existsMatch
  exact ⟨b,⟨hb,hm⟩,fun c hc => K.matching ha hc.1 hb hc.2 hm⟩

/-- In both directions all the options on the edge belong to its matching. -/
def Perfect (u v : V) : Prop :=
  (∀ a ∈ K.lists u, ∃! b, b ∈ K.lists v ∧ K.conflict u a v b) ∧
  (∀ b ∈ K.lists v, ∃! a, a ∈ K.lists u ∧ K.conflict v b u a)

theorem perfect_of_bad (hd : K.DegreeFeasible) (bad : ¬ K.Colorable)
    (del : ∀ v, (G.induce ({v}ᶜ : Set V)).Preconnected) {u v : V} (huv : G.Adj u v) :
    K.Perfect u v :=
  ⟨fun _ ha => K.partner_of_bad hd bad huv (del _) ha,
   fun _ hb => K.partner_of_bad hd bad huv.symm (del _) hb⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem lists_card_le {u v : V}
    (total : ∀ a ∈ K.lists u, ∃! b, b ∈ K.lists v ∧ K.conflict u a v b) :
    (K.lists u).card ≤ (K.lists v).card := by
  classical
  let partner (a : Color) := if h : a ∈ K.lists u then (total a h).exists.choose else a
  have spec {a : Color} (ha : a ∈ K.lists u) :
      partner a ∈ K.lists v ∧ K.conflict u a v (partner a) := by
    simpa [partner,ha] using (total a ha).exists.choose_spec
  apply Finset.card_le_card_of_injOn partner
  · exact fun _ ha => (spec ha).1
  · intro a ha b hb he
    change partner a = partner b at he
    have hcb := K.symm (spec hb).2
    rw [← he] at hcb
    exact K.matching (spec ha).1 ha hb (K.symm (spec ha).2) hcb

/-- BKP Lemma 14 for simple graphs. -/
theorem regular_of_bad (hc : G.Preconnected) (hd : K.DegreeFeasible) (bad : ¬ K.Colorable)
    (del : ∀ v, (G.induce ({v}ᶜ : Set V)).Preconnected) (u v : V) : G.degree u = G.degree v := by
  have equal {x y : V} (hxy : G.Adj x y) : G.degree x = G.degree y := by
    have hp := K.perfect_of_bad hd bad del hxy
    rw [← K.tight_of_bad hc hd bad x, ← K.tight_of_bad hc hd bad y]
    exact Nat.le_antisymm (K.lists_card_le hp.1) (K.lists_card_le hp.2)
  obtain ⟨p⟩ := hc u v
  exact walk_closed (T := {z | G.degree u = G.degree z})
    (fun a (ha : G.degree u = G.degree a) b hb => ha.trans (equal hb)) p rfl

end Cover
end Casselgren.DP

