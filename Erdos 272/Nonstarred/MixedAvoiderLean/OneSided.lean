import Nonstarred.MixedAvoiderLean.Assembly
import Nonstarred.RefinedCountingLean.OneSidedEndpoints

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem mixed_one_sided_subprobability_loss {ι : Type*} (K : Finset ι) (w s : ι → ℝ)
    {n L x r c α family M : ℝ}
    (hn : n = L+x+r) (hL : 0 ≤ L) (hx : 0 ≤ x) (hr : 0 ≤ r) (hc₀ : 0 ≤ c) (hc : c ≤ L)
    (hs : ∀ d ∈ K, s d ≤ r) (hα : 0 ≤ α) (hα' : α ≤ 1645/1000)
    (hw : ∀ d ∈ K, 0 ≤ w d) (hw₁ : (∑ d ∈ K, w d) ≤ 1)
    (hcount : family ≤ α*L*x+r*x +
      (∑ d ∈ K, w d*(α*c*(r-s d)+s d*(L+r)-(s d)^2/2))+n*M)
    (hsize : n^2/2-n/2 ≤ family) :
    (119/1000 : ℝ)*L*x ≤ n*(M+1/2) := by
  let slack := n^2/2-α*L*x-r*x-(119/1000)*L*x
  have hslack : 0 ≤ slack := by
    have h := mixed_one_sided_product_loss (s := 0) hn hL hx hc hr hα hα'
    have hp := mul_nonneg (mul_nonneg hα hc₀) hr
    dsimp [slack]
    nlinarith only [h,hp]
  have hterm : ∀ d ∈ K, w d*(α*c*(r-s d)+s d*(L+r)-(s d)^2/2) ≤ w d*slack := by
    intro d hd
    have h := mixed_one_sided_product_loss hn hL hx hc (hs d hd) hα hα'
    apply mul_le_mul_of_nonneg_left _ (hw d hd)
    dsimp [slack]
    linarith only [h]
  have h := sum_le_sum hterm
  rw [← sum_mul] at h
  have hb := mul_le_mul_of_nonneg_right hw₁ hslack
  dsimp [slack] at h hb
  nlinarith only [h,hb,hsize,hcount]

theorem one_sided_mixed_error_from_sums {n H e gap classSix harmonic weightedHarmonic : ℝ}
    (hn : 0 ≤ n)
    (hHarm : harmonic ≤ H) (hWeighted : weightedHarmonic ≤ H^2/2+H-1/2)
    (hSix : classSix ≤ n*(3*weightedHarmonic+7*harmonic))
    (hgap : gap ≤ 105*n+3*n*H+2*n+n*e+4*n+2*n*H+classSix) :
    gap ≤ n*(111+12*H+3*(H^2/2+H-1/2)+e) := by
  have h₁ := mul_le_mul_of_nonneg_left hHarm (show 0 ≤ 7*n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hWeighted (show 0 ≤ 3*n by positivity)
  nlinarith only [hgap,hSix,h₁,h₂]

noncomputable def apAvoiders (F : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (F.filter fun A => c ∉ A).filter NonemptyAP

noncomputable def nonAPAvoiders (F : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (F.filter fun A => c ∉ A).filter (fun A => ¬ NonemptyAP A)

private theorem avoider_card_partition (F : Finset (Finset ℕ)) (c : ℕ) :
    (apAvoiders F c).card+(nonAPAvoiders F c).card = (F.filter fun A => c ∉ A).card := by
  classical
  unfold apAvoiders nonAPAvoiders
  exact filter_card_add_filter_neg_card_eq_card _

theorem one_sided_mixed_avoider_budget {n c L R : ℕ} {F : Finset (Finset ℕ)}
    {ι : Type*} (K : Finset ι) (w s : ι → ℝ) {α : ℝ}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hsize : n.choose 2+2 ≤ F.card)
    (hcL : c ≤ L) (hLR : L ≤ R) (hRn : R ≤ n)
    (hlarge : ∀ A ∈ F, c ∉ A → (n : ℝ)/12 < (A.card : ℝ))
    (hmin : ∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, x ≤ y) → x ∈ Icc 1 L)
    (hmax : ∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, y ≤ x) → x ∈ Icc R n)
    (hcrooked : ((nonAPAvoiders F c).card : ℝ) ≤ 105*n)
    (hs : ∀ d ∈ K, s d ≤ ((R-L : ℕ) : ℝ))
    (hα : 0 ≤ α) (hα' : α ≤ 1645/1000)
    (hw : ∀ d ∈ K, 0 ≤ w d) (hw₁ : (∑ d ∈ K, w d) ≤ 1)
    (hcount : (F.card : ℝ) ≤ α*L*(n-R : ℕ)+(R-L : ℕ)*(n-R : ℕ) +
      (∑ d ∈ K, w d*(α*c*((R-L : ℕ)-s d)+s d*(L+(R-L : ℕ))-(s d)^2/2))+
        n*tailMixedError (Real.log n)) :
    ((F.filter fun A => c ∉ A).card : ℝ) ≤ n*tailAvoiderRatio n (Real.log n) := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hS : apAvoiders F c ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have ha := large_avoiding_ap_endpoint_count (a := 1) (b := L) (u := R) (v := n)
    (by omega) hF hS hlarge
    (fun A hA => ⟨(mem_filter.mp (mem_filter.mp hA).1).2,(mem_filter.mp hA).2⟩)
    hmin hmax
  let x : ℝ := (n-R : ℕ)
  let r : ℝ := (R-L : ℕ)
  have hN : (n : ℝ) = (L : ℝ)+x+r := by
    dsimp [x,r]
    rw [Nat.cast_sub hLR,Nat.cast_sub hRn]
    ring
  have hs' : (n : ℝ)^2/2-n/2 ≤ F.card := by
    have hs₀ : (n.choose 2 : ℝ) ≤ F.card := by exact_mod_cast (show n.choose 2 ≤ F.card by omega)
    rw [Nat.cast_choose_two] at hs₀
    linarith only [hs₀]
  have hprod := mixed_one_sided_subprobability_loss K w s hN (Nat.cast_nonneg L)
    (show 0 ≤ x by positivity) (show 0 ≤ r by positivity) (Nat.cast_nonneg c)
    (by exact_mod_cast hcL) hs hα hα' hw hw₁ hcount hs'
  have hap : ((apAvoiders F c).card : ℝ) ≤
      (1565/1000 : ℝ)*L*(x+1)+(3104/1000 : ℝ)*(L+x+1)+12 := by
    have hL : ((L-1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    have hm := mul_le_mul_of_nonneg_right hL (show 0 ≤ x by positivity)
    change _ ≤ (1565/1000 : ℝ)*((L-1 : ℕ) : ℝ)*x+
      (3104/1000 : ℝ)*(((L-1 : ℕ) : ℝ)+x)+12 at ha
    nlinarith only [ha,hm,hL,Nat.cast_nonneg (α := ℝ) L]
  have hb := mixed_endpoint_budget (Nat.cast_nonneg L) (show 0 ≤ x by positivity)
    (by linarith [show 0 ≤ r by positivity]) hprod hap hcrooked hn'
  have hp := avoider_card_partition F c
  exact (show ((F.filter fun A => c ∉ A).card : ℝ) =
    ((apAvoiders F c).card : ℝ)+((nonAPAvoiders F c).card : ℝ) by exact_mod_cast hp.symm) ▸ hb

theorem actual_mixed_avoidance_no_ap {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hAP : apAvoiders F c = ∅)
    (hcrooked : ((nonAPAvoiders F c).card : ℝ) ≤ 105*n) :
    ((F.filter fun A => c ∉ A).card : ℝ) ≤ n*tailAvoiderRatio n (Real.log n) := by
  have hp := avoider_card_partition F c
  rw [hAP, card_empty, zero_add] at hp
  rw [← hp]
  exact mixed_avoidance_no_ap_budget (by exact_mod_cast hn) hcrooked

#print axioms actual_mixed_avoidance_no_ap
#print axioms mixed_one_sided_subprobability_loss
#print axioms one_sided_mixed_avoider_budget

end Erdos272.Nonstarred
