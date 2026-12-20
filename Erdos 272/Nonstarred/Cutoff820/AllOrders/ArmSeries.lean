import Nonstarred.Cutoff820.AllOrders.StockSeries

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

theorem arm_series {n : ℕ} (hn : 820 ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    (∑ d ∈ Icc 2 ((n-1)/2), (A/(d:ℝ)^2 + (n:ℝ)/d + 1)) ≤
      129/200*A + 11/1352*(n:ℝ)^2 := by
  let m := (n-1)/2
  let D := Icc 2 m
  let T := Icc 1 m
  have he : T = insert 1 D := by
    ext d
    simp only [T,D,m,mem_Icc,mem_insert]
    omega
  have hd : 1 ∉ D := by simp [D]
  have hm : 1 ≤ m := by unfold m; omega
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hm' : 2*(m:ℝ) ≤ n := by exact_mod_cast (show 2*m ≤ n by unfold m; omega)
  have h₁ : (∑ d ∈ D, 1/(d:ℝ)^2) ≤ 129/200 := by
    have hz := hasSum_zeta_two
    have ht : (∑ d ∈ T, 1/(d:ℝ)^2) ≤ Real.pi^2/6 := by
      rw [← hz.tsum_eq]
      exact hz.summable.sum_le_tsum T (fun _ _ => by positivity)
    rw [he,sum_insert hd] at ht
    norm_num at ht
    have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
    simp only [one_div]
    linarith only [ht,hp]
  have h₂ : (∑ d ∈ D, (d:ℝ)⁻¹) ≤ Real.log m := by
    have ht : (∑ d ∈ T, (d:ℝ)⁻¹) ≤ 1+Real.log m := by
      have heq : (harmonic m : ℝ) = ∑ d ∈ T, (d:ℝ)⁻¹ := by
        simp only [T,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      rw [← heq]
      exact harmonic_le_one_add_log m
    rw [he,sum_insert hd] at ht
    norm_num at ht
    linarith
  have hbase : Real.log (410 : ℝ) ≤ 61/10 := by
    have h : (410 : ℚ) ≤ ∑ i ∈ range 17, (61/10 : ℚ)^i/i.factorial := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    have ht := hr.trans (Real.sum_le_exp_of_nonneg (x := 61/10) (by norm_num) 17)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 410),Real.exp_le_exp] at ht
    exact ht
  have hnR : (820:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hlog : Real.log m ≤ 51/10+(n:ℝ)/820 := by
    have ht := Real.log_le_log hm₀ (show (m:ℝ) ≤ 410*((n:ℝ)/820) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at ht
    linarith only [ht,hbase,Real.log_le_sub_one_of_pos (show (0:ℝ) < n/820 by positivity)]
  have hcard : (D.card:ℝ) ≤ m := by
    exact_mod_cast (show D.card ≤ m by unfold D; rw [Nat.card_Icc]; omega)
  have hsum : (∑ d ∈ D, (A/(d:ℝ)^2+(n:ℝ)/d+1)) =
      A*(∑ d ∈ D, 1/(d:ℝ)^2) + n*(∑ d ∈ D, (d:ℝ)⁻¹) + D.card := by
    simp only [div_eq_mul_inv,one_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  change (∑ d ∈ D, (A/(d:ℝ)^2+(n:ℝ)/d+1)) ≤ _
  rw [hsum]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hA,
    mul_le_mul_of_nonneg_left (h₂.trans hlog) hn₀.le,hm',hcard,hnR,
    mul_le_mul_of_nonneg_left hnR hn₀.le]

#print axioms arm_series
end Erdos272.Nonstarred.Cutoff820.AllOrders
