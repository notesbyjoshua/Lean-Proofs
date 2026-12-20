import Nonstarred.Cutoff820.AllOrders.FewRange
import Nonstarred.Cutoff820.AllOrders.MiddlePrice

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical
variable {n s c Z : ℕ} {F : Finset (Finset ℕ)}

theorem high_charge_count (hn : 820 ≤ n) (hF : Admissible n F)
    (hs : 3*n ≤ 10*s) (hy : OmitterCharge n s c F) :
    (crookedOff F c).card ≤ 5*n := by
  have hc : crookedOff F c ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have hi := Nat.le_of_add_right_le (disjoint_stock hF hc)
  have hw := Nat.pow_le_pow_left hs 2
  have hh := Nat.mul_le_mul_right n hw
  have ht : 0 < s := by omega
  unfold OmitterCharge at hy
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*s^2 by positivity)
  nlinarith only [hi,hy,hh,choose3_eq n,Nat.mul_le_mul_right n hn,hn]

private theorem high_numbers {M Q D Y J : ℕ}
    (hn : 820 ≤ n) (hs : 3*n ≤ 10*s) (hy : Y ≤ 5*n)
    (hq : 2*Q ≤ (n-s)^2)
    (hd : 2*D ≤ ((n-1)/2+3-s)^2 + ((n-1)/3+3-s)^2)
    (hj : J ≤ n.choose 2)
    (hm : 100*M ≤ 86*J + 14*Q + 100*D + 100*Y + 331*n+100) :
    M ≤ n.choose 2 := by
  have h₁ := Nat.pow_le_pow_left (show 10*(n-s) ≤ 7*n by omega) 2
  have h₂ := Nat.pow_le_pow_left (show 1000*((n-1)/2+3-s) ≤ 204*n by omega) 2
  have h₃ := Nat.pow_le_pow_left (show 1000*((n-1)/3+3-s) ≤ 37*n by omega) 2
  have hh : n^2 ≤ 2*n.choose 2+n+1 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_right n hn
    rw [Nat.mul_sub,mul_one,sq]
    omega
  nlinarith only [h₁,h₂,h₃,hh,hn,Nat.mul_le_mul_right n hn,hq,hd,hj,hm,hy]

set_option maxHeartbeats 1000000 in
theorem few_high_oriented (hn : 820 ≤ n) (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hc : c ∈ Icc 1 n)
    (hs : 3*n ≤ 10*s) (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card)
    (hfew : (shortRows F).card ≤ n-1) (hy : OmitterCharge n s c F) :
    F.card ≤ n.choose 2 := by
  have h₁ := dense_cover hF hp
  have h₂ := interval_budget (n := n) hp
  have h₃ := slot_budget (t := 14) (by decide) hF hp hc (E := ∅) (Or.inl rfl)
  have h₄ := First.slots86 (by omega : 1 ≤ n) hF hp
  have he := enclosure_area hp hz hmin
  have hq : 2*(positiveQ n c F).card ≤ (n-s)^2 :=
    (show 2*(positiveQ n c F).card ≤ (n-c-s)^2 by omega).trans
      (Nat.pow_le_pow_left (by omega) 2)
  have hj : (outsideQ n c F).card + (positiveQ n c F).card ≤ n.choose 2 := by
    let V := noncentralGround n c
    have hsub : positiveQ n c F ⊆ enclosures F V c := filter_subset _ _
    unfold outsideQ
    rw [card_sdiff_add_card_eq_card (hsub.trans (enclosure_missing hF))]
    have hh : V.card ≤ n := (card_le_card (erase_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
    exact (card_le_card (show missing V (edges F V c) ⊆ V.powersetCard 2 from sdiff_subset)).trans
      ((card_powersetCard _ _).trans_le (Nat.choose_le_choose 2 hh))
  apply high_numbers hn hs (high_charge_count hn hF hs hy) hq
    (two_three_stock hn hF (by omega) hmin) hj
  norm_num at h₃
  omega

#print axioms high_charge_count
#print axioms few_high_oriented
end Erdos272.Nonstarred.Cutoff820.AllOrders
