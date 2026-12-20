import Nonstarred.Cutoff820.AllOrders.FamilyPitch

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

variable {n c Z s : ℕ} {F : Finset (Finset ℕ)}

private theorem area_choose (a : ℕ) : 2*a.choose 2 + a = a^2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.choose_succ_succ' a 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

set_option maxHeartbeats 700000 in
/-- Replace the larger endpoint y by y−s. The compressed pair cannot
lie entirely in either of the two end intervals of the shortened board. -/
theorem enclosure_area (hp : Pivot F (c+Z)) (hz : c+Z ≤ n)
    (hs : ∀ A ∈ F, c ∉ A → s ≤ A.card) :
    2*(positiveQ n c F).card + (Z-s)^2 + (n-c-Z-s)^2 ≤ (n-c-s)^2 := by
  let U := Icc (c+1) (n-s)
  let A := Icc (c+1) (c+Z-s)
  let B := Icc (c+Z+1) (n-s)
  let D := A.powersetCard 2 ∪ B.powersetCard 2
  let f := fun p : Finset ℕ => p.image (fun x => if x = p.sup id then x+s else x)
  have sub : positiveQ n c F ⊆ (U.powersetCard 2 \ D).image f := by
    intro e he
    obtain ⟨x,y,l,r,rfl,hi,hcx,hxl,hl,hr,hry⟩ := positive_spec hp e he
    have hy := (mem_Icc.mp (mem_erase.mp ((mem_powersetCard.mp
      (mem_filter.mp (mem_filter.mp he).1).1).1 (show y ∈ ({x,y} : Finset ℕ) by simp))).2).2
    have hh := hs _ hi (by rw [mem_Icc]; omega)
    rw [Nat.card_Icc] at hh
    have hxy : x < y-s := by omega
    refine mem_image.mpr ⟨{x,y-s},mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨?_,card_pair hxy.ne⟩,?_⟩,?_⟩
    · simp only [U,insert_subset_iff,singleton_subset_iff,mem_Icc]
      omega
    · intro h
      rcases mem_union.mp h with h|h
      · have := mem_Icc.mp ((mem_powersetCard.mp h).1 (show y-s ∈ ({x,y-s} : Finset ℕ) by simp))
        omega
      · have := mem_Icc.mp ((mem_powersetCard.mp h).1 (mem_insert_self _ _))
        omega
    · have hmax : ({x,y-s} : Finset ℕ).sup id = y-s := by
        rw [sup_insert,sup_singleton]
        exact sup_eq_right.mpr hxy.le
      unfold f
      rw [hmax,image_insert,image_singleton,if_neg hxy.ne,if_pos rfl,Nat.sub_add_cancel (by omega)]
  have dis : Disjoint (A.powersetCard 2) (B.powersetCard 2) := by
    apply disjoint_left.mpr
    intro e ha hb
    obtain ⟨hu,hcard⟩ := mem_powersetCard.mp ha
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    have := mem_Icc.mp (hu hx)
    have := mem_Icc.mp ((mem_powersetCard.mp hb).1 hx)
    omega
  have hdu : D ⊆ U.powersetCard 2 := by
    apply union_subset
    · exact powersetCard_mono (show A ⊆ U by
        intro x hx; have := mem_Icc.mp hx; exact mem_Icc.mpr (by omega))
    · exact powersetCard_mono (show B ⊆ U by
        intro x hx; have := mem_Icc.mp hx; exact mem_Icc.mpr (by omega))
  have h := Nat.add_le_add_right ((card_le_card sub).trans card_image_le) D.card
  rw [card_sdiff_add_card_eq_card hdu] at h
  unfold D at h
  rw [card_union_of_disjoint dis,card_powersetCard,card_powersetCard,card_powersetCard] at h
  have hA : A.card = Z-s := by unfold A; rw [Nat.card_Icc]; omega
  have hB : B.card = n-c-Z-s := by unfold B; rw [Nat.card_Icc]; omega
  have hU : U.card = n-c-s := by unfold U; rw [Nat.card_Icc]; omega
  rw [hA,hB,hU] at h
  have := area_choose (Z-s)
  have := area_choose (n-c-Z-s)
  have := area_choose (n-c-s)
  omega

#print axioms enclosure_area
end Erdos272.Nonstarred.Cutoff820.AllOrders
