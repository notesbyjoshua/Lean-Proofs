import Nonstarred.Cutoff820.AllOrders.LargeCase
import Nonstarred.Cutoff820.AllOrders.FirstWeight

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n r s : ℕ} {F : Finset (Finset ℕ)}

theorem scaled_size (hn : 14400 ≤ n) (hs : 400*s^2 < 729*n) :
    2400*s ≤ 27*n := by
  by_contra! hh
  have h := Nat.pow_le_pow_left hh.le 2
  nlinarith only [h,hs,Nat.mul_le_mul_right n hn]

/-- A violation forces a lower bound on every row, with the same two
core thresholds and the original omitter. No row is removed. -/
theorem small_obstruction (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2 + 1 < F.card) :
    ∃ r s c W, 6 < r ∧ r ≤ s ∧ 400*s^2 < 729*n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      W ∈ F ∧ c ∉ W ∧ W.card = s ∧ (∀ A ∈ F, 3 ≤ A.card) ∧
      (shortRows F).card ≤ 1 ∧
      PriceTests n r (n-2) F ∧ PriceTests n s (contactBudget n s) F ∧
      (crookedMembers F).card ≤ contactTotal contactBudget n r s ∧
      81*n^2 < 1000*(crookedMembers F).card ∧
      (∀ A ∈ F, 81*n < 1000*(s+(A.card-1)*(r-1))) ∧
      33*n < 1000*(r-1)^2 ∧
      (2500 ≤ n → ∀ A ∈ F, 4 ≤ A.card) ∧
      (14400 ≤ n → n < 16*(r-1)^2 ∧ ∀ A ∈ F, 69*n < 1000*((A.card-1)*(r-1))) := by
  obtain ⟨r,s,c,W,h6,hrs,hs,hr,hfirst,he,hc,hw,ho,hsize,hmin,hfew,hp,hq⟩ :=
    small_only hn hF hbig
  have hK : ∃ K ∈ F, K.card ≤ r := by
    by_contra! h
    have hsub : Icc 1 n ⊆ shortCore n F r := by
      intro t ht
      exact mem_shortCore.mpr ⟨ht,fun A ha hl => (not_le_of_gt (h A ha) hl).elim⟩
    have := (card_le_card hsub).trans hr
    rw [Nat.card_Icc,Nat.add_sub_cancel] at this
    omega
  obtain ⟨K,hk,hl⟩ := hK
  have hsm := small_ratio hn hs
  have hb := contact_total_bound hF hr he (by omega) (by omega) hk hl
  have ht (A) (ha : A ∈ F) : 81*n < 1000*(s+(A.card-1)*(r-1)) := by
    rcases le_total A.card r with h|h
    · exact size_product hn hF hbig hmin hr he hrs hs ha h
    exact (size_product hn hF hbig hmin hr he hrs hs hk hl).trans_le
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hl.trans h) 1)) _))
  have hh : 81*n < 1000*(s+(r-1)^2) := by
    rw [sq]
    exact (ht K hk).trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hl 1)) _))
  refine ⟨r,s,c,W,h6,hrs,hs,hr,hfirst,he,hc,hw,ho,hsize,hmin,hfew,hp,hq,hb,
    crooked_floor hn hF hbig hmin,ht,by omega,?_,?_⟩
  · intro hn' A ha
    have hh' : 1000*s ≤ 27*n := by
      by_contra! h
      nlinarith only [Nat.pow_le_pow_left h.le 2,hs,Nat.mul_le_mul_right n hn']
    by_contra! h
    have := ht A ha
    have := Nat.mul_le_mul (show A.card-1 ≤ 2 by omega) (show r-1 ≤ s by omega)
    omega
  · intro hn'
    have hsmall := scaled_size hn' hs
    refine ⟨by omega,?_⟩
    intro A ha
    have := ht A ha
    omega

#print axioms scaled_size
#print axioms small_obstruction
end Erdos272.Nonstarred.Cutoff820.AllOrders
