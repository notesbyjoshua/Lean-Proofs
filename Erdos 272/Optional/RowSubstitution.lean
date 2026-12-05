import Optional.SignedIncidence
import Mathlib.Data.Finset.Max

open scoped BigOperators

namespace Erdos272

theorem incidence_coordinates_unique (B : Finset Nat) (w : Nat → ℝ)
    (h : ∀ t ∈ B, ∑ s ∈ B, w s * incidenceRow s t = 0) :
    ∀ s ∈ B, w s = 0 := by
  induction B using Finset.induction_on_max with
  | h0 => simp
  | step a S hlt ih =>
    have ha : a ∉ S := fun ha => (lt_irrefl a) (hlt a ha)
    have hdiag : incidenceRow a a = 1 := by simp [incidenceRow, contained]
    have hzero : ∀ s ∈ S, incidenceRow s a = 0 := by
      intro s hs
      have hne : a &&& s ≠ a := fun he =>
        (not_le_of_gt (hlt s hs)) (he ▸ Nat.and_le_right)
      simp [incidenceRow, contained, hne]
    have hwa : w a = 0 := by
      have he := h a (Finset.mem_insert_self a S)
      rw [Finset.sum_insert ha, hdiag, mul_one,
        Finset.sum_eq_zero (fun s hs => by rw [hzero s hs, mul_zero]), add_zero] at he
      exact he
    have hw := ih (fun t ht => by
      have he := h t (Finset.mem_insert_of_mem ht)
      rwa [Finset.sum_insert ha, hwa, zero_mul, zero_add] at he)
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hwa
    · exact hw s hs

theorem substituted_dependence_iff (F B : Finset Nat) (w : Nat → ℝ) (e : Nat → Nat → ℝ)
    (he : ∀ s ∈ F, ∀ t ∈ B, incidenceRow s t = ∑ b ∈ B, e s b * incidenceRow b t) :
    (∀ t ∈ B, ∑ s ∈ F, w s * incidenceRow s t = 0) ↔
      ∀ b ∈ B, ∑ s ∈ F, w s * e s b = 0 := by
  have hsum (t : Nat) (ht : t ∈ B) :
      ∑ s ∈ F, w s * incidenceRow s t =
        ∑ b ∈ B, (∑ s ∈ F, w s * e s b) * incidenceRow b t := by
    calc
      _ = ∑ s ∈ F, ∑ b ∈ B, (w s * e s b) * incidenceRow b t := by
        apply Finset.sum_congr rfl
        intro s hs
        simp only [he s hs t ht, Finset.mul_sum, mul_assoc]
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  constructor
  · intro h
    apply incidence_coordinates_unique
    exact fun t ht => (hsum t ht).symm.trans (h t ht)
  · intro h t ht
    rw [hsum t ht]
    exact Finset.sum_eq_zero (fun b hb => by rw [h b hb, zero_mul])

end Erdos272

#print axioms Erdos272.substituted_dependence_iff
