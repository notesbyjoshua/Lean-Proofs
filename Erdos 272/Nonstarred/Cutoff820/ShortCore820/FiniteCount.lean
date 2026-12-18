import Nonstarred.Cutoff820.LargeExclusiveSplit
import Nonstarred.Cutoff820.ShortCore820.ReducedException

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem admissible_members_meet_for_window {n : ℕ} {F : Finset (Finset ℕ)}
    {A B : Finset ℕ} (hF : Admissible n F) (hA : A ∈ F) (hB : B ∈ F) :
    (A ∩ B).Nonempty := by
  by_cases h : A = B
  · simpa [h] using nonempty_iff_ne_empty.mpr (hF.1.2 B hB)
  · exact nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty (hF.1.1.2 A hA B hB h))

theorem singleton_short_core_finite_count {n c t loss : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ} (hn : n < 1350)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (ht : t = 2 ∨ t = 3) (hWF : W ∈ F) (hW : W.card ≤ t) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hBF : B ∈ F) (hcB : c ∉ B)
    (hstock : ∀ S ⊆ F, (∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) →
      S.card+loss ≤ genuineStock n) :
    F.card+loss ≤ genuineStock n+(B.card+3*t-2)*n+t*reducedExceptionBound n := by
  let E := reducedExceptionBound n
  have hslots x (hx : x ∈ Icc 1 n) :
      ((exceptionSlots n x n).card : ℝ) ≤ (E : ℝ) := by
    exact_mod_cast (exception_slots_floor_bound hx).trans
      (floor_exception_le_reduced (show n ≤ 1349 by omega))
  have hcrooked := singleton_short_core_crooked_count hF hc hWF hshort hBF hcB hslots
  have hk : (crookedMembers F).card ≤ B.card*n+(W.erase c).card*(2*n+E)+E := by
    exact_mod_cast hcrooked
  have he : (W.erase c).card ≤ t-1 := by
    rw [card_erase_of_mem hcW]
    omega
  have hwood := family_count_with_stock_loss hF
    (fun A hA => admissible_members_meet_for_window hF hA hWF) hstock
  have hcalc : B.card*n+(t-1)*(2*n+E)+E+genuineStock n+t*n =
      genuineStock n+(B.card+3*t-2)*n+t*reducedExceptionBound n := by
    have hsub : B.card+3*t-2 = B.card+(3*t-2) :=
      Nat.add_sub_assoc (by rcases ht with rfl | rfl <;> decide) _
    rw [hsub]
    rcases ht with rfl | rfl <;> dsimp [E] <;> norm_num <;> ring
  rw [← hcalc]
  exact hwood.trans (Nat.add_le_add (Nat.add_le_add (hk.trans
    (Nat.add_le_add_right (Nat.add_le_add (le_refl _)
      (Nat.mul_le_mul_right _ he)) _)) (le_refl _)) (Nat.mul_le_mul_right n hW))

#print axioms singleton_short_core_finite_count

end Erdos272.Nonstarred.Cutoff820
