import Nonstarred.Cutoff820.AllOrders.MixedSlots
import Nonstarred.Cutoff820.AllOrders.StockArea
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

private theorem twice_choose (m : ℕ) : 2*m.choose 2 + m = m^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

private theorem clipped_length {b w s : ℕ} (hs : 1 ≤ s) (hw : w ≤ b+1-s) :
    2*(lengthSlots w (b-w+1) s).card + w^2 + (w+1-s)^2 ≤ 2*w*(b+1-s+1) := by
  by_cases h : w = 0
  · subst w
    simp [lengthSlots,show 0+1-s=0 by omega]
  let a := b-w+1+1-s
  have he := length_count w (b-w+1) s hs
  rw [show w+(b-w+1)+1-s = a+w by unfold a; omega] at he
  have hb : b+1-s+1 = a+w := by unfold a; omega
  rw [hb]
  change _ + _ + a.choose 2 ≤ _ at he
  have h₁ := twice_choose a
  have h₂ := twice_choose (w+1-s)
  have h₃ := twice_choose (a+w)
  nlinarith only [h₁,h₂,h₃,he,show w+1-s ≤ w by omega]

/-- Shift the pivot back to the latest possible start of an omitting
interval. Even when the pivot is farther away, all such intervals cover
the shifted pivot. The clipped displacement can be zero. -/
theorem ordinary_off {n c s Z : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hs : 1 ≤ s)
    (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card) :
    let w := min Z (n-c+1-s)
    2*(ordinaryRows F).card + w^2 + (w+1-s)^2 ≤
      2*(rootIntervals F c).card + 2*w*(n-c+1-s+1) := by
  intro w
  let row := fun e : ℕ × ℕ => Icc (c+w-e.1) (c+w+e.2)
  let S := lengthSlots w (n-c-w+1) s
  have hw : w ≤ Z := min_le_left _ _
  have sub : ordinaryRows F ⊆ rootIntervals F c ∪ S.image row := by
    intro A ha
    by_cases ho : c ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,ho⟩)
    obtain ⟨hf,x,y,rfl⟩ := mem_filter.mp ha
    obtain ⟨i,hi,j,hj,hi',hj'⟩ := hp _ hf
    have hx := (mem_Icc.mp hi).1
    have hy := (mem_Icc.mp hj).2
    have hy' := (hF.1.1.1 _ hf y (mem_Icc.mpr ⟨by omega,le_rfl⟩)).2
    have hl := hmin _ hf ho
    rw [Nat.card_Icc] at hl
    rw [mem_Icc] at ho
    have hx' : x ≤ c+w := by unfold w; omega
    let e := (c+w-x,y-(c+w))
    have he : e ∈ S := by
      simp only [S,lengthSlots,e,mem_filter,mem_product,mem_range]
      omega
    have heq : row e = Icc x y := by
      change Icc (c+w-(c+w-x)) (c+w+(y-(c+w))) = _
      rw [show c+w-(c+w-x)=x by omega,show c+w+(y-(c+w))=y by omega]
    exact mem_union_right _ (mem_image.mpr ⟨e,he,heq⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have he : 2*S.card + w^2 + (w+1-s)^2 ≤ 2*w*(n-c+1-s+1) :=
    clipped_length hs (min_le_right _ _)
  omega

#print axioms ordinary_off
end Erdos272.Nonstarred.Cutoff820.AllOrders
