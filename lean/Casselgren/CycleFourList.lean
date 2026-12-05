import Casselgren.Contract
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

namespace Casselgren.CycleFourList

variable {Color : Type*} [DecidableEq Color]

abbrev C4 : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

private theorem neighbors : ∀ i j : Fin 4,
    C4.Adj i j ↔ i + 1 = j ∨ j + 1 = i := by decide

private theorem shift_adj : ∀ i a b : Fin 4, C4.Adj (a+i) (b+i) ↔ C4.Adj a b := by decide

def shift (i : Fin 4) : C4 ≃g C4 where
  toFun j := j + i
  invFun j := j - i
  left_inv j := add_sub_cancel_right j i
  right_inv j := sub_add_cancel j i
  map_rel_iff' := shift_adj i _ _

theorem exists_other {S : Finset Color} (h : 2 ≤ S.card) (x : Color) :
    ∃ y ∈ S, y ≠ x := by
  have hc : (S.erase x).Nonempty := by
    apply Finset.card_pos.mp
    by_cases hx' : x ∈ S
    · have he := Finset.card_erase_of_mem hx'
      omega
    · simpa [Finset.erase_eq_of_notMem hx'] using (show 0 < S.card by omega)
  obtain ⟨y, hy⟩ := hc
  have ht := Finset.mem_erase.mp hy
  exact ⟨y, ht.2, ht.1⟩

omit [DecidableEq Color] in
private theorem successive (f : Fin 4 → Color) (adj : ∀ i, f i ≠ f (i+1)) :
    ∀ {i j}, C4.Adj i j → f i ≠ f j := by
  intro i j he
  rcases (neighbors i j).mp he with h | h
  · exact h ▸ adj i
  · exact h ▸ (adj j).symm

private theorem no_wrap_conflict {L : Fin 4 → Finset Color} (h : ∀ i, 2 ≤ (L i).card)
    {a : Color} (ha : a ∈ L 0) (away : a ∉ L 3) : ListColorable C4 L := by
  obtain ⟨b, hb, hba⟩ := exists_other (h 1) a
  obtain ⟨c, hc, hcb⟩ := exists_other (h 2) b
  obtain ⟨d, hd, hdc⟩ := exists_other (h 3) c
  have hda : d ≠ a := fun he => away (he ▸ hd)
  let f : Fin 4 → Color := ![a,b,c,d]
  have ht (i : Fin 4) : f i ≠ f (i + 1) := by
    fin_cases i
    · exact hba.symm
    · exact hcb.symm
    · exact hdc.symm
    · exact hda
  refine ⟨SimpleGraph.Coloring.mk f (successive f ht), ?_⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- A four-cycle admits every assignment of lists of size at least two. -/
theorem cycle_four_two_lists (L : Fin 4 → Finset Color) (h : ∀ i, 2 ≤ (L i).card) :
    ListColorable C4 L := by
  classical
  obtain ⟨M, sub, size⟩ := exists_exact_sublists (P := (Set.univ : Set (Fin 4))) (L := L)
    ⟨fun i _ => h i, by simp⟩
  apply listColorable_mono sub
  have two (i : Fin 4) : (M i).card = 2 := size.1 i (Set.mem_univ i)
  by_cases hall : ∀ i : Fin 4, M i = M (i+3)
  · have e10 : M 1 = M 0 := hall 1
    have e21 : M 2 = M 1 := hall 2
    have e32 : M 3 = M 2 := hall 3
    obtain ⟨a, ha⟩ : (M 0).Nonempty := Finset.card_pos.mp (by simp [two 0])
    obtain ⟨b, hb, hba⟩ := exists_other (two 0).ge a
    let f : Fin 4 → Color := ![a,b,a,b]
    have ht (i : Fin 4) : f i ≠ f (i+1) := by
      fin_cases i
      · exact hba.symm
      · exact hba
      · exact hba.symm
      · exact hba
    refine ⟨SimpleGraph.Coloring.mk f (successive f ht), ?_⟩
    intro i
    fin_cases i
    · exact ha
    · exact e10.symm ▸ hb
    · exact (e21.trans e10).symm ▸ ha
    · exact (e32.trans (e21.trans e10)).symm ▸ hb
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hdiff : ∃ a ∈ M i, a ∉ M (i+3) := by
      by_contra! hin
      exact hi (Finset.eq_of_subset_of_card_le hin (by rw [two i, two (i+3)]))
    obtain ⟨a, ha, haway⟩ := hdiff
    let e := shift i
    have hAt0 : e (0 : Fin 4) = i := zero_add i
    have hAt3 : e (3 : Fin 4) = i+3 := add_comm 3 i
    obtain ⟨f, hf⟩ := no_wrap_conflict (L := fun j => M (e j))
      (fun j => (two (e j)).ge) (hAt0.symm ▸ ha) (hAt3.symm ▸ haway)
    refine ⟨f.comap e.symm.toHom, fun v => ?_⟩
    simpa using hf (e.symm v)

private def pair (i : Fin 6) : Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)] i

private def sixEdges (m : Fin 6 → Bool) (a b : Fin 4) : Bool :=
  match a.val, b.val with
  | 0, 1 | 1, 0 => m 0
  | 0, 2 | 2, 0 => m 1
  | 0, 3 | 3, 0 => m 2
  | 1, 2 | 2, 1 => m 3
  | 1, 3 | 3, 1 => m 4
  | 2, 3 | 3, 2 => m 5
  | _, _ => false

private def localDegree (m : Fin 6 → Bool) (u : Fin 4) : Nat :=
  (List.finRange 4).countP (sixEdges m u)

private theorem certificate :
    ∀ m : Fin 6 → Bool, (∀ v, localDegree m v = 2) →
      ∃ f : Fin 4 → Fin 4, (∀ a b, f a = f b → a = b) ∧
        ∀ a b, sixEdges m (f a) (f b) = true ↔ C4.Adj a b := by
  decide +kernel

private theorem equality_of_bits (A : SimpleGraph (Fin 4)) [DecidableRel A.Adj] :
    let m : Fin 6 → Bool := fun k => decide (A.Adj (pair k).1 (pair k).2)
    ∀ a b, sixEdges m a b = true ↔ A.Adj a b := by
  dsimp
  intro a b
  fin_cases a <;> fin_cases b <;> simp [sixEdges, pair]
  all_goals first
    | exact Iff.of_eq decide_eq_true_eq
    | exact (Iff.of_eq decide_eq_true_eq).trans (A.adj_comm _ _)

private theorem code_degree (A : SimpleGraph (Fin 4)) [DecidableRel A.Adj]
    (m : Fin 6 → Bool) (h : ∀ a b, sixEdges m a b = true ↔ A.Adj a b) (x : Fin 4) :
    localDegree m x = A.degree x := by
  rw [localDegree, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _),
    ← A.card_neighborFinset_eq_degree]
  congr 1
  ext z
  simp [h]

private theorem degree_two_four_iff_cycle (A : SimpleGraph (Fin 4)) [DecidableRel A.Adj]
    (degree : ∀ v, A.degree v = 2) : Nonempty (C4 ≃g A) := by
  let m : Fin 6 → Bool := fun k => decide (A.Adj (pair k).1 (pair k).2)
  have hM := equality_of_bits A
  obtain ⟨f, hf, adj⟩ := certificate m (fun x => (code_degree A m hM x).trans (degree x))
  have inj : Function.Injective f := fun {_ _} he => hf _ _ he
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩
           map_rel_iff' := by intro a b; exact (hM (f a) (f b)).symm.trans (adj a b) }⟩

/-- A four-vertex two-regular simple graph is two-list-colorable. -/
theorem four_vertices_two_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (n : Fintype.card V = 4) (degree : ∀ v, G.degree v = 2)
    (L : V → Finset Color) (h : ∀ v, 2 ≤ (L v).card) : ListColorable G L := by
  classical
  let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq n).symm
  let A := G.comap e
  let iso : A ≃g G := SimpleGraph.Iso.comap e G
  have tr (v : Fin 4) : A.degree v = 2 := (iso.degree_eq v).symm.trans (degree (e v))
  obtain ⟨ring⟩ := degree_two_four_iff_cycle A tr
  let labeling : C4 ≃g G := ring.trans iso
  obtain ⟨f, hf⟩ := cycle_four_two_lists (fun v => L (labeling v)) (fun v => h (labeling v))
  refine ⟨f.comap labeling.symm.toHom, fun v => ?_⟩
  simpa using hf (labeling.symm v)

end Casselgren.CycleFourList
