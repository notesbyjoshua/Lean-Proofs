import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {α : Type} {C : Finset α} {w D : ℕ}

noncomputable def coreHits (C : Finset α) (P : α → Finset ℕ) :=
  (C ×ˢ C).filter fun p => (P p.1 ∩ P p.2).Nonempty

/-- Count ordered pairs including the diagonal. Deleting a row with
last start costs at most 2w−1, down to the base case of w rows. -/
theorem ordered_overlap (P : α → Finset ℕ) (a : α → ℕ)
    (ha : ∀ A ∈ C, a A ∈ P A)
    (hm : ∀ A ∈ C, ∀ B ∈ C, a B ≤ a A → (P A ∩ P B).Nonempty → a A ∈ P B)
    (hs : ∀ x, (C.filter fun A => x ∈ P A).card ≤ w) (hw : w ≤ C.card) :
    (coreHits C P).card+C.card+w^2 ≤ 2*w*C.card+w := by
  classical
  induction C using Finset.induction_on_max_value a with
  | h0 => simp at hw; simp [coreHits,hw]
  | step A C hn hl ih =>
    rw [card_insert_of_not_mem hn] at hw ⊢
    have sub : C ⊆ insert A C := subset_insert _ _
    let S := C.filter fun B => a A ∈ P B
    have hS : S.card+1 ≤ w := by
      have h := hs (a A)
      rw [filter_insert,if_pos (ha A (mem_insert_self _ _)),
        card_insert_of_not_mem (fun h => hn (mem_filter.mp h).1)] at h
      exact h
    by_cases e : w = C.card+1
    · have h := card_le_card (show coreHits (insert A C) P ⊆ insert A C ×ˢ insert A C
        from filter_subset _ _)
      rw [card_product,card_insert_of_not_mem hn] at h
      rw [e]
      nlinarith only [h]
    have hi := ih (fun B hb => ha B (sub hb))
      (fun B hb E he => hm B (sub hb) E (sub he))
      (fun x => (card_le_card (filter_subset_filter _ sub)).trans (hs x)) (by omega)
    have add (B) (hb : B ∈ C) (h : (P A ∩ P B).Nonempty) : B ∈ S :=
      mem_filter.mpr ⟨hb,hm A (mem_insert_self _ _) B (sub hb) (hl B hb) h⟩
    have cov : coreHits (insert A C) P ⊆
        insert (A,A) (coreHits C P ∪ ({A} ×ˢ S) ∪ (S ×ˢ {A})) := by
      rintro ⟨B,E⟩ h0
      obtain ⟨hp,h⟩ := mem_filter.mp h0
      obtain ⟨hb,he⟩ := mem_product.mp hp
      change B ∈ insert A C at hb
      change E ∈ insert A C at he
      change (P B ∩ P E).Nonempty at h
      rcases mem_insert.mp hb with rfl|hbC
      · rcases mem_insert.mp he with rfl|heC
        · exact mem_insert_self _ _
        exact mem_insert_of_mem (mem_union_left _ (mem_union_right _
          (mem_product.mpr ⟨mem_singleton_self _,add _ heC h⟩)))
      rcases mem_insert.mp he with rfl|heC
      · rw [inter_comm] at h
        exact mem_insert_of_mem (mem_union_right _ (mem_product.mpr
          ⟨add _ hbC h,mem_singleton_self _⟩))
      exact mem_insert_of_mem (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_product.mpr ⟨hbC,heC⟩,h⟩)))
    have hh := (card_le_card cov).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) 1))
    simp only [card_product,card_singleton,one_mul,mul_one] at hh
    nlinarith only [hi,hh,hS]

/-- A bound on ordered pairs not meeting in the cores gives the
quadratic used in the finite comparison, with no square roots. -/
theorem finite_quadratic [DecidableEq α] (P : α → Finset ℕ) (a : α → ℕ)
    (ha : ∀ A ∈ C, a A ∈ P A)
    (hm : ∀ A ∈ C, ∀ B ∈ C, a B ≤ a A → (P A ∩ P B).Nonempty → a A ∈ P B)
    (hs : ∀ x, (C.filter fun A => x ∈ P A).card ≤ w) (hw : w ≤ C.card)
    (hd : ((C ×ˢ C) \ coreHits C P).card ≤ D*C.card) :
    C.card^2+C.card+w^2 ≤ (2*w+D)*C.card+w := by
  have he := card_sdiff_add_card_eq_card (show coreHits C P ⊆ C ×ˢ C from filter_subset _ _)
  rw [card_product] at he
  nlinarith only [he,hd,ordered_overlap P a ha hm hs hw]

#print axioms ordered_overlap
#print axioms finite_quadratic
end Erdos272.Nonstarred.Cutoff820.AllOrders
