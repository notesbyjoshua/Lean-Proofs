import Nonstarred.Cutoff820.AllOrders.SmallBranches

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n r : ℕ} {F : Finset (Finset ℕ)} {K : Finset ℕ}

/-- Only two initial choices are necessary. After them every remaining
site of K has a short omitter meeting the deleted prefix, in any order. -/
theorem support_order (hF : Admissible n F) (hr : (shortCore n F r).card ≤ 1)
    (hk : K ∈ F) :
    ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
      (∃ A ∈ F, A.card ≤ r ∧ x ∈ A ∧ y ∉ A) ∧
      ∀ z ∈ K, z ≠ x → z ≠ y →
        ∃ A ∈ F, A.card ≤ r ∧ (x ∈ A ∨ y ∈ A) ∧ z ∉ A := by
  let S := fun x => F.filter (fun A => A.card ≤ r ∧ x ∈ A)
  obtain ⟨x,hx,hmax⟩ := exists_max_image K (fun z => (S z).card)
    (nonempty_iff_ne_empty.mpr (hF.1.2 K hk))
  have tie (z) (hz : z ∈ K) (h : ¬ ∃ A ∈ F, A.card ≤ r ∧ x ∈ A ∧ z ∉ A) : S x = S z := by
    apply eq_of_subset_of_card_le _ (hmax z hz)
    intro A ha
    obtain ⟨hf,hl,hxa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hf,hl,by
      by_contra hza
      exact h ⟨A,hf,hl,hxa,hza⟩⟩
  have hboard (z) (hz : z ∈ K) : z ∈ Icc 1 n := mem_Icc.mpr (hF.1.1.1 K hk z hz)
  refine ⟨x,hx,?_⟩
  by_cases ex : ∃ T ∈ F, T.card ≤ r ∧ x ∉ T
  · obtain ⟨T,ht,hl,ho⟩ := ex
    obtain ⟨y,hy⟩ := admissible_members_meet hF hk ht
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    refine ⟨y,hy,fun he => ho (he.symm ▸ hy'),?_,?_⟩
    · apply Classical.byContradiction
      intro h
      have hh : T ∈ S y := mem_filter.mpr ⟨ht,hl,hy'⟩
      rw [← tie y hy h] at hh
      exact ho (mem_filter.mp hh).2.2
    · intro z hz _ _
      by_cases h : ∃ A ∈ F, A.card ≤ r ∧ x ∈ A ∧ z ∉ A
      · obtain ⟨A,ha,h₁,h₂,h₃⟩ := h
        exact ⟨A,ha,h₁,Or.inl h₂,h₃⟩
      refine ⟨T,ht,hl,Or.inr hy',?_⟩
      intro hzt
      have hh : T ∈ S z := mem_filter.mpr ⟨ht,hl,hzt⟩
      rw [← tie z hz h] at hh
      exact ho (mem_filter.mp hh).2.2
  have hxc : x ∈ shortCore n F r :=
    mem_shortCore.mpr ⟨hboard x hx,fun A ha hl => by
      by_contra ho
      exact ex ⟨A,ha,hl,ho⟩⟩
  have miss (z) (hz : z ∈ K) (hne : z ≠ x) :
      ∃ A ∈ F, A.card ≤ r ∧ x ∈ A ∧ z ∉ A := by
    apply Classical.byContradiction
    intro h
    have hzc : z ∈ shortCore n F r := mem_shortCore.mpr ⟨hboard z hz,by
      intro A ha hl
      have hh : A ∈ S x := mem_filter.mpr ⟨ha,hl,(mem_shortCore.mp hxc).2 A ha hl⟩
      rw [tie z hz h] at hh
      exact (mem_filter.mp hh).2.2⟩
    exact (not_lt_of_ge hr) (one_lt_card.mpr ⟨z,hzc,x,hxc,hne⟩)
  have hk₂ := row_min hF K hk
  have hne : (K.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨y,hy⟩ := hne
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  refine ⟨y,hy,hne.symm,miss y hy hne,?_⟩
  intro z hz hzx _
  obtain ⟨A,ha,hl,hxa,hza⟩ := miss z hz hzx
  exact ⟨A,ha,hl,Or.inl hxa,hza⟩

#print axioms support_order
end Erdos272.Nonstarred.Cutoff820.AllOrders
