import Nonstarred.Basic

namespace Erdos272.Nonstarred.Cutoff820

open Finset

theorem adjoin_transversal_pair {n : ℕ} {F : Finset (Finset ℕ)} {T : Finset ℕ}
    (hF : Admissible n F) (hT : InGround n T) (hcard : T.card = 2)
    (hmeets : ∀ A ∈ F, (T ∩ A).Nonempty) :
    Admissible n (insert T F) := by
  classical
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro A hA
    rcases mem_insert.mp hA with he | hA
    · subst A
      exact hT
    · exact hF.1.1.1 A hA
  · intro A hA B hB hne
    rcases mem_insert.mp hA with he | hAF
    · subst A
      rcases mem_insert.mp hB with he | hBF
      · exact (hne he.symm).elim
      · exact nonemptyAP_of_card_le_two (hmeets B hBF)
          ((card_le_card inter_subset_left).trans hcard.le)
    · rcases mem_insert.mp hB with he | hBF
      · subst B
        rw [inter_comm]
        exact nonemptyAP_of_card_le_two (hmeets A hAF)
          ((card_le_card inter_subset_left).trans hcard.le)
      · exact hF.1.1.2 A hAF B hBF hne
  · intro A hA
    rcases mem_insert.mp hA with he | hAF
    · subst A
      exact (card_pos.mp (by omega : 0 < T.card)).ne_empty
    · exact hF.1.2 A hAF
  · intro x
    obtain ⟨A,hA,hx⟩ := hF.2 x
    exact ⟨A,mem_insert_of_mem hA,hx⟩

noncomputable def shortCore (n : ℕ) (F : Finset (Finset ℕ)) (k : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter (fun x => ∀ A ∈ F, A.card ≤ k → x ∈ A)

theorem mem_shortCore {n k x : ℕ} {F : Finset (Finset ℕ)} :
    x ∈ shortCore n F k ↔ x ∈ Icc 1 n ∧ ∀ A ∈ F, A.card ≤ k → x ∈ A := by
  classical
  exact mem_filter

theorem shortCore_antitone {n : ℕ} {F : Finset (Finset ℕ)} :
    Antitone (shortCore n F) := by
  intro k l hkl x hx
  obtain ⟨hxg,hxF⟩ := mem_shortCore.mp hx
  exact mem_shortCore.mpr ⟨hxg,fun A hA hsmall => hxF A hA (hsmall.trans hkl)⟩

theorem shortCore_full_empty {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) : shortCore n F n = ∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨A,hA,hxA⟩ := hF.2 x
  have hs : A ⊆ Icc 1 n := fun y hy => mem_Icc.mpr (hF.1.1.1 A hA y hy)
  exact hxA ((mem_shortCore.mp hx).2 A hA (by simpa using card_le_card hs))

theorem exists_first_short_thresholds {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) :
    ∃ r s : ℕ, r ≤ s ∧ s ≤ n ∧ (shortCore n F r).card ≤ 1 ∧
      shortCore n F s = ∅ ∧
      (∀ j < r, 1 < (shortCore n F j).card) ∧
      (∀ j < s, (shortCore n F j).Nonempty) := by
  classical
  have hs : ∃ j, shortCore n F j = ∅ := ⟨n,shortCore_full_empty hF⟩
  let s := Nat.find hs
  have hs' : shortCore n F s = ∅ := Nat.find_spec hs
  have hr : ∃ j, (shortCore n F j).card ≤ 1 := ⟨s,by simp [hs']⟩
  let r := Nat.find hr
  refine ⟨r,s,Nat.find_min' hr (by simp [hs']),Nat.find_min' hs (shortCore_full_empty hF),
    Nat.find_spec hr,hs',?_,?_⟩
  · intro j hj
    exact lt_of_not_ge (Nat.find_min hr hj)
  · intro j hj
    exact nonempty_iff_ne_empty.mpr (Nat.find_min hs hj)

theorem shortCore_contact {n k x : ℕ} {F : Finset (Finset ℕ)}
    (hx : x ∈ Icc 1 n) (h : x ∉ shortCore n F k) :
    ∃ A ∈ F, x ∉ A ∧ A.card ≤ k := by
  classical
  by_contra! ha
  exact h (mem_shortCore.mpr ⟨hx,fun A hA hc => by
    by_contra hxA
    exact (not_lt_of_ge hc) (ha A hA hxA)⟩)

theorem shorter_core_contact_bound {n r s h x : ℕ} {F : Finset (Finset ℕ)}
    (hrs : r ≤ s) (hs : shortCore n F s = ∅)
    (hr : (shortCore n F r).card ≤ 1) (hh : h ∈ shortCore n F (s-1))
    (hx : x ∈ Icc 1 n) (hne : x ≠ h) :
    ∃ A ∈ F, x ∉ A ∧ A.card ≤ r := by
  classical
  apply shortCore_contact hx
  by_cases hEq : r = s
  · simp [hEq,hs]
  · have hh' := shortCore_antitone (by omega : r ≤ s-1) hh
    intro hx'
    have hp : ({x,h} : Finset ℕ) ⊆ shortCore n F r := by
      simp [insert_subset_iff, hx',hh']
    have hcount := card_le_card hp
    rw [card_pair hne] at hcount
    omega

theorem first_empty_contact_exact {n s h : ℕ} {F : Finset (Finset ℕ)}
    (hs : 0 < s) (hE : shortCore n F s = ∅) (hh : h ∈ shortCore n F (s-1)) :
    (∃ A ∈ F, h ∉ A ∧ A.card = s) ∧ (∀ A ∈ F, h ∉ A → s ≤ A.card) := by
  have hspec := mem_shortCore.mp hh
  have hmin : ∀ A ∈ F, h ∉ A → s ≤ A.card := by
    intro A hA hha
    by_contra! he
    exact hha (hspec.2 A hA (by omega))
  obtain ⟨A,hA,hha,hcard⟩ := shortCore_contact hspec.1 (by rw [hE]; exact not_mem_empty _)
  exact ⟨⟨A,hA,hha,le_antisymm hcard (hmin A hA hha)⟩,hmin⟩

theorem cutoff_lower_construction (n : ℕ) (hn : 820 ≤ n) :
    ∃ F, Admissible n F ∧ F.card = n.choose 2 + 1 :=
  lowerBound n (by omega)

theorem large_subfamily_admissible {n : ℕ} {F : Finset (Finset ℕ)} {h : ℕ}
    (hF : Admissible n F) (hh : h ∈ Icc 1 n)
    (hsmall : ∀ A ∈ F, A.card ≤ 3 → h ∈ A)
    (hne : (F.filter (fun A => 4 ≤ A.card)).Nonempty)
    (hpair : ∀ c ∈ Icc 1 n, c ≠ h → ¬ ∀ A ∈ F, ({c,h} ∩ A).Nonempty) :
    Admissible n (F.filter fun A => 4 ≤ A.card) := by
  classical
  let S := F.filter fun A => 4 ≤ A.card
  have hS : S ⊆ F := filter_subset _ _
  refine ⟨⟨⟨fun A hA => hF.1.1.1 A (hS hA),
    fun A hA B hB => hF.1.1.2 A (hS hA) B (hS hB)⟩,
    fun A hA => hF.1.2 A (hS hA)⟩,?_⟩
  intro c
  by_contra! hall
  obtain ⟨U,hU⟩ := hne
  have hc : c ∈ Icc 1 n := mem_Icc.mpr (hF.1.1.1 U (hS hU) c (hall U hU))
  by_cases he : c = h
  · obtain ⟨A,hA,hcA⟩ := hF.2 c
    by_cases hz : 4 ≤ A.card
    · exact hcA (hall A (mem_filter.mpr ⟨hA,hz⟩))
    · exact hcA (he ▸ hsmall A hA (by omega))
  · apply hpair c hc he
    intro A hA
    by_cases hz : 4 ≤ A.card
    · exact ⟨c,mem_inter.mpr ⟨by simp,hall A (mem_filter.mpr ⟨hA,hz⟩)⟩⟩
    · exact ⟨h,mem_inter.mpr ⟨by simp,hsmall A hA (by omega)⟩⟩

theorem exists_small_row_at_first_contact {n r : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hr : (shortCore n F r).card ≤ 1) :
    ∃ A ∈ F, A.card ≤ r := by
  classical
  by_contra! h
  have he : shortCore n F r = Icc 1 n := by
    ext x
    exact ⟨fun hx => (mem_shortCore.mp hx).1,fun hx =>
      mem_shortCore.mpr ⟨hx,fun A hA hcard => (not_lt_of_ge hcard (h A hA)).elim⟩⟩
  rw [he,Nat.card_Icc,Nat.add_sub_cancel] at hr
  omega

theorem large_card_after_at_most_one_small {n : ℕ} {F : Finset (Finset ℕ)}
    (hsize : n.choose 2+2 ≤ F.card) (hsmall : (F.filter (fun A => A.card ≤ 3)).card ≤ 1) :
    n.choose 2+1 ≤ (F.filter (fun A => 4 ≤ A.card)).card := by
  have hp := filter_card_add_filter_neg_card_eq_card (s := F) (fun A => A.card ≤ 3)
  have he : (F.filter fun A => ¬ A.card ≤ 3) = F.filter (fun A => 4 ≤ A.card) := by
    ext A
    simp only [mem_filter]
    exact and_congr_right (fun _ => by omega)
  rw [he] at hp
  omega

theorem admissible_embed_board {n N : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hn : n ≤ N) : Admissible N F := by
  refine ⟨⟨⟨?_,hF.1.1.2⟩,hF.1.2⟩,hF.2⟩
  intro A hA x hx
  obtain ⟨hl,hu⟩ := hF.1.1.1 A hA x hx
  exact ⟨hl,hu.trans hn⟩

theorem shortCore_embed_board_of_row {n N j : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hn : n ≤ N) {A : Finset ℕ}
    (hA : A ∈ F) (hj : A.card ≤ j) : shortCore N F j = shortCore n F j := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,h⟩ := mem_shortCore.mp hx
    exact mem_shortCore.mpr ⟨mem_Icc.mpr (hF.1.1.1 A hA x (h A hA hj)),h⟩
  · intro hx
    obtain ⟨hxg,h⟩ := mem_shortCore.mp hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hxg
    exact mem_shortCore.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans hn⟩,h⟩

theorem shortCore_thresholds_embed_board {n N j : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hn : n ≤ N) (h₂ : 2 ≤ n) :
    ((shortCore N F j).card ≤ 1 ↔ (shortCore n F j).card ≤ 1) ∧
      (shortCore N F j = ∅ ↔ shortCore n F j = ∅) := by
  classical
  by_cases h : ∃ A ∈ F, A.card ≤ j
  · obtain ⟨A,hA,hj⟩ := h
    rw [shortCore_embed_board_of_row hF hn hA hj]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · have he (k : ℕ) : shortCore k F j = Icc 1 k := by
      ext x
      exact ⟨fun hx => (mem_shortCore.mp hx).1,fun hx =>
        mem_shortCore.mpr ⟨hx,fun A hA hj => (h ⟨A,hA,hj⟩).elim⟩⟩
    have hN : 2 ≤ N := h₂.trans hn
    have hcard (k : ℕ) : (Icc 1 k).card = k := by simp
    have hnon (k : ℕ) (hk : 2 ≤ k) : Icc 1 k ≠ ∅ :=
      (show (Icc 1 k).Nonempty from ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩).ne_empty
    rw [he n, he N, hcard n,hcard N]
    exact ⟨⟨fun h' => by omega,fun h' => by omega⟩,
      ⟨fun h' => (hnon N hN h').elim,fun h' => (hnon n h₂ h').elim⟩⟩

#print axioms admissible_embed_board
#print axioms shortCore_thresholds_embed_board

#print axioms large_subfamily_admissible
#print axioms exists_small_row_at_first_contact
#print axioms large_card_after_at_most_one_small
#print axioms adjoin_transversal_pair
#print axioms exists_first_short_thresholds
#print axioms shorter_core_contact_bound
#print axioms first_empty_contact_exact
#print axioms cutoff_lower_construction

end Erdos272.Nonstarred.Cutoff820
