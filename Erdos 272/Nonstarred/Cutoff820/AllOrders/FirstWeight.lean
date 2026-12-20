import Nonstarred.Cutoff820.AllOrders.ContactSeries
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n s r : ℕ} {F : Finset (Finset ℕ)} {K : Finset ℕ}

theorem jain_price (hF : Admissible n F) :
    ContactPrice F (fun _ => 1) contactBudget := by
  intro S U B x t hs hu hx hr hb ho hle ht
  have h := enlarge_contacts (omitter_contact hF hs hu hx hr hb ho) hle ht
  simpa using h

theorem first_weight (hF : Admissible n F)
    (hr : (shortCore n F r).card ≤ 1) (he : shortCore n F s = ∅)
    (hs : s < n) (hn : 2*r ≤ n) (hk : K ∈ F) (hl : K.card ≤ r) :
    (crookedMembers F).card ≤ contactBudget n s +
      contactSum contactBudget (n-1) (r-1) (K.card-1) := by
  simpa using ordered_contacts hF (jain_price hF) hr he hs hn hk hl

theorem contact_total_bound (hF : Admissible n F)
    (hr : (shortCore n F r).card ≤ 1) (he : shortCore n F s = ∅)
    (hs : s < n) (hn : 2*r ≤ n) (hk : K ∈ F) (hl : K.card ≤ r) :
    (crookedMembers F).card ≤ contactTotal contactBudget n r s := by
  refine (first_weight hF hr he hs hn hk hl).trans (Nat.add_le_add_left ?_ _)
  exact sum_le_sum_of_subset (range_mono (Nat.sub_le_sub_right hl 1))

theorem weight_coarse (hF : Admissible n F)
    (hr : (shortCore n F r).card ≤ 1) (he : shortCore n F s = ∅)
    (hs : s < n) (hn : 2*r ≤ n) (hk : K ∈ F) (hl : K.card ≤ r) :
    (crookedMembers F).card ≤ (s+(K.card-1)*(r-1))*n := by
  rw [Nat.add_mul,mul_assoc (K.card-1)]
  refine (first_weight hF hr he hs hn hk hl).trans (Nat.add_le_add ?_ ?_)
  · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · have h (i) (_ : i ∈ range (K.card-1)) :
        contactBudget (n-1-i) (r-1) ≤ (r-1)*n :=
      (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
    simpa [contactSum] using sum_le_sum h

theorem crooked_floor (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2+1 < F.card) (hmin : ∀ A ∈ F, 3 ≤ A.card) :
    81*n^2 < 1000*(crookedMembers F).card := by
  let S := F.filter NonemptyAP
  have hg : S.card ≤ genuineStock n := genuine_ap_stock_bound hF (filter_subset _ _)
    (fun A ha => ⟨hmin A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
  have hsub : F ⊆ S ∪ crookedMembers F := by
    intro A ha
    rcases Classical.em (NonemptyAP A) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
  have ht := (card_le_card hsub).trans (card_union_le _ _)
  have he : n^2 ≤ 2*(genuineStock n+(crookedMembers F).card)+n := by
    have h₀ : 2*n.choose 2+n=n^2 := by
      clear * - n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
        nlinarith
    omega
  have hR := (Nat.cast_le (α := ℝ)).mpr he
  push_cast at hR
  have hstock := sharp_stock_bound hn
  have hbase : Real.log (410 : ℝ) ≤ 13/2 := by
    have h : (410 : ℚ) ≤ ∑ i ∈ range 17, (13/2 : ℚ)^i/i.factorial := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 13/2) (by norm_num) 17)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 410),Real.exp_le_exp] at he
    exact he
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog : Real.log ((n : ℝ)/2) ≤ 11/2+(n : ℝ)/820 := by
    rw [show (n : ℝ)/2 = 410*((n : ℝ)/820) by ring,
      Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
    linarith only [hbase,Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/820 by positivity)]
  have hl := mul_le_mul_of_nonneg_left hlog hn0.le

  have h' : 81*(n:ℝ)^2 < 1000*(crookedMembers F).card := by
    nlinarith only [hR,hstock,hl,hnR,mul_le_mul_of_nonneg_left hnR hn0.le]
  exact_mod_cast h'

theorem size_product (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2+1 < F.card) (hmin : ∀ A ∈ F, 3 ≤ A.card)
    (hr : (shortCore n F r).card ≤ 1) (he : shortCore n F s = ∅)
    (hrs : r ≤ s) (hs : 400*s^2 < 729*n) (hk : K ∈ F) (hl : K.card ≤ r) :
    81*n < 1000*(s+(K.card-1)*(r-1)) := by
  have := small_ratio hn hs
  have h := weight_coarse hF hr he (by omega) (by omega) hk hl
  have ht := (crooked_floor hn hF hbig hmin).trans_le (Nat.mul_le_mul_left 1000 h)
  have ht' : 81*n*n < 1000*(s+(K.card-1)*(r-1))*n := by linarith only [ht]
  exact Nat.lt_of_mul_lt_mul_right ht'

#print axioms first_weight
#print axioms contact_total_bound
#print axioms crooked_floor
#print axioms size_product
end Erdos272.Nonstarred.Cutoff820.AllOrders
