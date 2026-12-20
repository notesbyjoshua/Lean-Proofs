import Nonstarred.Cutoff820.LargeOmitter.Bounds

namespace Erdos272.Nonstarred.Cutoff820
open Finset

/-- Every actual rooted triple uses a different exterior pair hitting B. -/
theorem missing_edges {n c : ℕ} {F T : Finset (Finset ℕ)} {B : Finset ℕ}
    (hc : c ∈ Icc 1 n) (hF : Admissible n F) (hb : B ∈ F) (hbc : c ∉ B)
    (ht : ∀ A ∈ T, A ∈ F ∧ c ∈ A ∧ A.card = 3) :
    T.card + (n-1-B.card).choose 2 ≤ (n-1).choose 2 := by
  have hsub : B ⊆ noncentralGround n c :=
    fun x hx => mem_erase.mpr ⟨fun he => hbc (he ▸ hx),mem_Icc.mpr (hF.1.1.1 B hb x hx)⟩
  refine rooted_hit_slot_count (e := 0) hc hsub (Subset.refl T) (by simp)
    (fun A => A.erase c) ?_ ?_
  · intro A ha
    obtain ⟨hf,hca,h3⟩ := ht A ha
    obtain ⟨x,hx⟩ := admissible_members_meet hF hf hb
    obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
    refine ⟨mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hca,h3]⟩,
      x,mem_inter.mpr ⟨mem_erase.mpr ⟨fun he => hbc (he ▸ hxb),hxa⟩,hxb⟩⟩
    intro y hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1,
      mem_Icc.mpr (hF.1.1.1 A hf y (mem_erase.mp hy).2)⟩
  · intro A ha D hd he
    exact (insert_erase (ht A ha).2.1).symm.trans
      ((congrArg (insert c) he).trans (insert_erase (ht D hd).2.1))

/-- Minimize the two lower bounds outside the common interval of the
ordinary omitters. All lengths and counts are in board units. -/
theorem wing_minimum {L t y N M : ℝ} (hl : 0 ≤ L) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hbase : y^2/2-N/2-t^2/4 ≤ M)
    (hwings : (L+t)^2/2-N/2-t^2/4 ≤ M) :
    y^2/2-N/2-(max 0 (y-L))^2/4 ≤ M := by
  by_cases h : t ≤ max 0 (y-L)
  · nlinarith only [hbase,mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ max 0 (y-L)+t by positivity)]
  · by_cases he : y ≤ L
    · rw [max_eq_left (by linarith : y-L ≤ 0)]
      nlinarith only [hwings,mul_nonneg hl ht,sq_nonneg t,
          mul_nonneg (sub_nonneg.mpr he) (add_nonneg hl hy)]
    · rw [max_eq_right (by linarith : 0 ≤ y-L)] at h ⊢
      push_neg at h
      have hd : 0 ≤ L+t-y := by linarith
      nlinarith only [hwings,mul_nonneg hd (show 0 ≤ 3*L+t+y by linarith)]

#print axioms missing_edges
#print axioms wing_minimum
end Erdos272.Nonstarred.Cutoff820
