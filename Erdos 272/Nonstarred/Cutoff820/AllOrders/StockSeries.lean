import Nonstarred.Cutoff820.AllOrders.RootedStock
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
variable {n c Z : ℕ}

/-- A uniform bound on the linear and constant terms from the rooted
rectangles. The quadratic error is expressed at reference size 819. -/
theorem root_series (hn : 820 ≤ n) (c Z : ℕ) :
    let N := n-1
    (∑ d ∈ Icc 1 (N/2), rootAllowance n c Z d) ≤
      329/200*(pivotProduct n c Z:ℝ) + N + 8/819*(N:ℝ)^2 := by
  intro N
  let m := N/2
  let T := Icc 1 m
  have hN : (819:ℝ) ≤ N := by exact_mod_cast (show 819 ≤ N by unfold N; omega)
  have hm : 1 ≤ m := by unfold m N; omega
  have hcard : T.card = m := by simp [T,Nat.card_Icc]
  have hz := hasSum_zeta_two
  have hzeta : (∑ d ∈ T, 1/(d : ℝ)^2) ≤ Real.pi^2/6 := by
    rw [← hz.tsum_eq]
    exact hz.summable.sum_le_tsum T (fun _ _ => by positivity)
  have hpi : Real.pi^2/6 ≤ (329/200 : ℝ) := by
    have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
    linarith only [hp]
  have hh : (∑ d ∈ T, (d : ℝ)⁻¹) ≤ 1+Real.log m := by
    have he : (harmonic m : ℝ) = ∑ d ∈ T, (d : ℝ)⁻¹ := by
      simp only [T,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    rw [← he]
    exact harmonic_le_one_add_log m
  have hbase : Real.log (410 : ℝ) ≤ 13/2 := by
    have h : (410 : ℚ) ≤ ∑ i ∈ range 17, (13/2 : ℚ)^i/i.factorial := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 13/2) (by norm_num) 17)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 410),Real.exp_le_exp] at he
    exact he
  have hm' : 2*(m:ℝ) ≤ N := by exact_mod_cast (show 2*m ≤ N by unfold m; omega)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hl : Real.log m ≤ 11/2+(N:ℝ)/819 := by
    have h := Real.log_le_log hm0 (show (m:ℝ) ≤ 410*((N:ℝ)/819) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    linarith only [h,hbase,Real.log_le_sub_one_of_pos (show (0:ℝ) < N/819 by positivity)]
  have hb := mul_le_mul_of_nonneg_left (hzeta.trans hpi)
    (Nat.cast_nonneg (α := ℝ) (pivotProduct n c Z))
  have he := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)
  have hsum : (∑ d ∈ T, rootAllowance n c Z d) =
      (pivotProduct n c Z:ℝ)*(∑ d ∈ T, 1/(d:ℝ)^2) +
      N*(∑ d ∈ T, (d:ℝ)⁻¹) + m := by
    unfold rootAllowance
    simp only [div_eq_mul_inv,one_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      mul_one,hcard,N]
  change (∑ d ∈ T, rootAllowance n c Z d) ≤ _
  rw [hsum]
  nlinarith only [hb,he,hm',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) N)]

#print axioms root_series
end Erdos272.Nonstarred.Cutoff820.AllOrders
