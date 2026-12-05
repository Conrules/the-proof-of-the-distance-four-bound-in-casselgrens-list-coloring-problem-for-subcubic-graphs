import Mathlib.Data.Finset.Card

/-!
The two-state list lemma for an induced diamond, with the two tips
prescribed. The color type is arbitrary and need not be finite.
-/

namespace Casselgren.Diamond

universe u

variable {Color : Type u} [DecidableEq Color]

/-- Remove the colors prescribed at the two nonadjacent tips. -/
def available (L : Finset Color) (s t : Color) : Finset Color := (L.erase s).erase t

theorem mem_available {L : Finset Color} {s t a : Color} :
    a ∈ available L s t ↔ a ∈ L ∧ a ≠ s ∧ a ≠ t := by
  simp only [available, Finset.mem_erase]
  tauto

/-- The middle edge can be colored after prescribing the two tips. -/
def Compatible (A B : Finset Color) (s t : Color) : Prop :=
  ∃ a ∈ available A s t, ∃ b ∈ available B s t, a ≠ b

private theorem upper_card_available (L : Finset Color) (s t : Color) :
    L.card ≤ (available L s t).card + 2 := by
  have sub : L ⊆ insert s (insert t (available L s t)) := by
    intro a ha
    by_cases hs : a = s
    · exact Finset.mem_insert.mpr (Or.inl hs)
    · by_cases ht : a = t
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl ht)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_available.mpr ⟨ha, hs, ht⟩))
  have inserted := Finset.card_insert_le s (insert t (available L s t))
  have inserted' := Finset.card_insert_le t (available L s t)
  have count := Finset.card_le_card sub
  omega

private theorem equals_triple {L : Finset Color} (hL : L.card = 3) {s t a : Color}
    (uniq : ∀ x ∈ available L s t, x = a) :
    L = {s, t, a} := by
  have sub : L ⊆ ({s, t, a} : Finset Color) := by
    intro b hb
    by_cases hs : b = s
    · simp [hs]
    · by_cases ht : b = t
      · simp [ht]
      · have e := uniq _ (mem_available.mpr ⟨hb, hs, ht⟩)
        simp [e]
  have htop := Finset.card_insert_le s ({t, a} : Finset Color)
  have hmid := Finset.card_insert_le t ({a} : Finset Color)
  simp only [Finset.card_singleton] at hmid
  exact Finset.eq_of_subset_of_card_le sub (by omega)

/-- This is the exact obstruction to extending the prescribed two tip
colors when both middle lists have size three. -/
theorem not_compatible_iff {A B : Finset Color} (hA : A.card = 3) (hB : B.card = 3)
    (s t : Color) : ¬ Compatible A B s t ↔
      A = B ∧ s ∈ A ∧ t ∈ A ∧ s ≠ t := by
  constructor
  · intro bad
    have uA := upper_card_available A s t
    have uB := upper_card_available B s t
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (available A s t).card by omega)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (available B s t).card by omega)
    have ab : a = b := by
      by_contra h
      exact bad ⟨a, ha, b, hb, h⟩
    have sameA : ∀ x ∈ available A s t, x = a := by
      intro x hx
      by_contra h
      exact bad ⟨x, hx, b, hb, ab ▸ h⟩
    have sameB : ∀ x ∈ available B s t, x = a := by
      intro x hx
      by_contra h
      exact bad ⟨a, ha, x, hx, Ne.symm h⟩
    have eqA := equals_triple hA sameA
    have eqB := equals_triple hB sameB
    refine ⟨eqA.trans eqB.symm, by simp [eqA], by simp [eqA], ?_⟩
    intro same
    subst t
    have hpair := Finset.card_insert_le s ({a} : Finset Color)
    have e : A = {s, a} := by simpa using eqA
    simp only [Finset.card_singleton] at hpair
    rw [← e] at hpair
    omega
  · rintro ⟨rfl, hs, ht, ne⟩ ⟨a, ha, b, hb, hab⟩
    have ht' : t ∈ A.erase s := Finset.mem_erase.mpr ⟨Ne.symm ne, ht⟩
    have count : (available A s t).card ≤ 1 := by
      rw [available, Finset.card_erase_of_mem ht', Finset.card_erase_of_mem hs, hA]
    exact hab (Finset.card_le_one.mp count a ha b hb)

theorem compatible_diagonal {A B : Finset Color} (hA : A.card = 3) (hB : B.card = 3)
    (s : Color) : Compatible A B s s := by
  by_contra h
  exact ((not_compatible_iff hA hB s s).mp h).2.2.2 rfl

private theorem exists_compatible {X A B : Finset Color} (hX : X.card = 3)
    (hA : A.card = 3) (hB : B.card = 3) (s : Color) :
    ∃ t ∈ X, Compatible A B s t := by
  by_contra bad
  have impossible (t : Color) (ht : t ∈ X) : ¬ Compatible A B s t :=
    fun h => bad ⟨t, ht, h⟩
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  have hs := ((not_compatible_iff hA hB s t).mp (impossible t ht)).2.1
  have sub : X ⊆ A.erase s := by
    intro c hc
    obtain ⟨_, _, hcA, sn⟩ := (not_compatible_iff hA hB s c).mp (impossible c hc)
    exact Finset.mem_erase.mpr ⟨Ne.symm sn, hcA⟩
  have count := Finset.card_le_card sub
  rw [hX, Finset.card_erase_of_mem hs, hA] at count
  omega

/-- Two distinct prescribed colors at the marked tip have distinct
compatible representatives at the other tip. -/
theorem distinct_compatible {X A B : Finset Color} (hX : X.card = 3)
    (hA : A.card = 3) (hB : B.card = 3)
    {s₁ s₂ : Color} (ne : s₁ ≠ s₂) :
    ∃ t₁ ∈ X, ∃ t₂ ∈ X, t₁ ≠ t₂ ∧ Compatible A B s₁ t₁ ∧ Compatible A B s₂ t₂ := by
  obtain ⟨t₁, ht₁, c₁⟩ := exists_compatible hX hA hB s₁
  obtain ⟨t₂, ht₂, c₂⟩ := exists_compatible hX hA hB s₂
  by_contra bad
  have eq : t₁ = t₂ := by
    by_contra ne'
    exact bad ⟨t₁, ht₁, t₂, ht₂, ne', c₁, c₂⟩
  subst t₂
  have countRest : (X.erase t₁).card = 2 := by rw [Finset.card_erase_of_mem ht₁, hX]
  have restrictions (t : Color) (ht : t ∈ X.erase t₁) :
      (s₁ ∈ A ∧ t ∈ A ∧ s₁ ≠ t) ∧ (s₂ ∈ A ∧ t ∈ A ∧ s₂ ≠ t) := by
    obtain ⟨nt, htx⟩ := Finset.mem_erase.mp ht
    have bad₁ : ¬ Compatible A B s₁ t :=
      fun h => bad ⟨t, htx, t₁, ht₁, nt, h, c₂⟩
    have bad₂ : ¬ Compatible A B s₂ t :=
      fun h => bad ⟨t₁, ht₁, t, htx, Ne.symm nt, c₁, h⟩
    exact ⟨((not_compatible_iff hA hB s₁ t).mp bad₁).2,
      ((not_compatible_iff hA hB s₂ t).mp bad₂).2⟩
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < (X.erase t₁).card by omega)
  have s₁A := (restrictions t ht).1.1
  have s₂A := (restrictions t ht).2.1
  have s₂A' : s₂ ∈ A.erase s₁ := Finset.mem_erase.mpr ⟨Ne.symm ne, s₂A⟩
  have sub : X.erase t₁ ⊆ (A.erase s₁).erase s₂ := by
    intro u hu
    obtain ⟨⟨_, uA, e₁⟩, ⟨_, _, e₂⟩⟩ := restrictions u hu
    exact Finset.mem_erase.mpr ⟨Ne.symm e₂, Finset.mem_erase.mpr ⟨Ne.symm e₁, uA⟩⟩
  have count := Finset.card_le_card sub
  rw [countRest, Finset.card_erase_of_mem s₂A', Finset.card_erase_of_mem s₁A, hA] at count
  omega

/-- A proper coloring of the four vertices of the diamond. -/
structure State (P X A B : Finset Color) where
  p : Color
  x : Color
  a : Color
  b : Color
  mem_p : p ∈ P
  mem_x : x ∈ X
  mem_a : a ∈ A
  mem_b : b ∈ B
  a_ne_p : a ≠ p
  a_ne_x : a ≠ x
  b_ne_p : b ≠ p
  b_ne_x : b ≠ x
  a_ne_b : a ≠ b

theorem state_from_compatible {P X A B : Finset Color} {s t : Color}
    (hs : s ∈ P) (ht : t ∈ X) (good : Compatible A B s t) :
    ∃ state : State P X A B, state.p = s ∧ state.x = t := by
  obtain ⟨a, ha, b, hb, ne⟩ := good
  obtain ⟨ha, ap, ax⟩ := mem_available.mp ha
  obtain ⟨hb, bp, bx⟩ := mem_available.mp hb
  exact ⟨⟨s, t, a, b, hs, ht, ha, hb, ap, ax, bp, bx, ne⟩, rfl, rfl⟩

def State.blocked {P X A B : Finset Color} (s : State P X A B) : Finset Color := {s.p, s.x}

private theorem small_intersection {P X A B : Finset Color} {s t : State P X A B}
    (p_ne : s.p ≠ t.p) (x_ne : s.x ≠ t.x) (no_swap : s.p ≠ t.x ∨ s.x ≠ t.p) :
    (s.blocked ∩ t.blocked).card ≤ 1 := by
  rcases no_swap with h | h
  · have sub : s.blocked ∩ t.blocked ⊆ {s.x} := by
      intro c hc
      obtain ⟨left, right⟩ := Finset.mem_inter.mp hc
      simp only [State.blocked, Finset.mem_insert, Finset.mem_singleton] at left right ⊢
      rcases left with e | e
      · rcases right with q | q
        · exact False.elim (p_ne (e.symm.trans q))
        · exact False.elim (h (e.symm.trans q))
      · exact e
    simpa using Finset.card_le_card sub
  · have sub : s.blocked ∩ t.blocked ⊆ {s.p} := by
      intro c hc
      obtain ⟨left, right⟩ := Finset.mem_inter.mp hc
      simp only [State.blocked, Finset.mem_insert, Finset.mem_singleton] at left right ⊢
      rcases left with e | e
      · exact e
      · rcases right with q | q
        · exact False.elim (h (e.symm.trans q))
        · exact False.elim (x_ne (e.symm.trans q))
    simpa using Finset.card_le_card sub

/-- The two state projections are injective at both tips. If both
outside edges meet one vertex, at most one color at that vertex blocks
both states. -/
theorem two_states {P X A B : Finset Color} (hP : P.card = 2) (hX : X.card = 3)
    (hA : A.card = 3) (hB : B.card = 3) :
    ∃ s t : State P X A B, s.p ≠ t.p ∧ s.x ≠ t.x ∧
      (s.blocked ∩ t.blocked).card ≤ 1 := by
  obtain ⟨s₁, s₂, np, p_eq⟩ := Finset.card_eq_two.mp hP
  have ps₁ : s₁ ∈ P := by simp [p_eq]
  have ps₂ : s₂ ∈ P := by simp [p_eq]
  obtain ⟨t₁, xt₁, t₂, xt₂, nx, c₁, c₂⟩ := distinct_compatible hX hA hB np
  obtain ⟨s, sp, sx⟩ := state_from_compatible ps₁ xt₁ c₁
  obtain ⟨t, tp, tx⟩ := state_from_compatible ps₂ xt₂ c₂
  have p_ne : s.p ≠ t.p := by simpa only [sp, tp] using np
  have x_ne : s.x ≠ t.x := by simpa only [sx, tx] using nx
  by_cases swap_p : s.p = t.x
  · by_cases swap_x : s.x = t.p
    · obtain ⟨s', sp', sx'⟩ := state_from_compatible s.mem_p (swap_p ▸ t.mem_x)
        (compatible_diagonal hA hB s.p)
      obtain ⟨t', tp', tx'⟩ := state_from_compatible t.mem_p (swap_x ▸ s.mem_x)
        (compatible_diagonal hA hB t.p)
      have hsp : s'.p ≠ t'.p := by simpa only [sp', tp'] using p_ne
      have hsx : s'.x ≠ t'.x := by simpa only [sx', tx'] using p_ne
      have cross : s'.p ≠ t'.x := by simpa only [sp', tx'] using p_ne
      exact ⟨s', t', hsp, hsx, small_intersection hsp hsx (Or.inl cross)⟩
    · exact ⟨s, t, p_ne, x_ne, small_intersection p_ne x_ne (Or.inr swap_x)⟩
  · exact ⟨s, t, p_ne, x_ne, small_intersection p_ne x_ne (Or.inl swap_p)⟩

/-- A shared outside neighbor has two remaining colors whenever its
original list has at least three. -/
theorem shared_list_card {P X A B L : Finset Color} {s t : State P X A B}
    (original : 3 ≤ L.card) (small : (s.blocked ∩ t.blocked).card ≤ 1) :
    2 ≤ (L \ (s.blocked ∩ t.blocked)).card := by
  let common := s.blocked ∩ t.blocked
  have parts := Finset.card_sdiff_add_card_inter L common
  have few : (L ∩ common).card ≤ common.card :=
    Finset.card_le_card Finset.inter_subset_right
  change common.card ≤ 1 at small
  change 2 ≤ (L \ common).card
  omega

theorem shared_color_extends {P X A B L : Finset Color} {s t : State P X A B}
    {c : Color} (permitted : c ∈ L \ (s.blocked ∩ t.blocked)) :
    (c ≠ s.p ∧ c ≠ s.x) ∨ (c ≠ t.p ∧ c ≠ t.x) := by
  have notBoth := (Finset.mem_sdiff.mp permitted).2
  by_cases seen : c ∈ s.blocked
  · right
    have miss : c ∉ t.blocked := fun h => notBoth (Finset.mem_inter.mpr ⟨seen, h⟩)
    simpa [State.blocked] using miss
  · left
    simpa [State.blocked] using seen

end Casselgren.Diamond
