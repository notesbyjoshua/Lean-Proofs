import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Erdos272.Nonstarred.Cutoff820

open Finset

theorem rectangle_pivot_envelope (a b w : ℝ) :
    (a+1)*(b-w+1)-(a+b)*(a+b-1)/4 ≤
      ((a+b)*(5-2*w)+(w-2)^2)/4 := by
  nlinarith only [sq_nonneg (a-b+w)]

theorem two_missing_cliques_envelope {t₁ t₂ u₁ u₂ τ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (h₁ : u₁ ≤ t₁) (h₂ : u₂ ≤ t₂)
    (hτ : u₁+u₂ ≤ τ) (hpos : 0 ≤ t₁+t₂-τ/4) :
    t₁*(t₁-1)/2-u₁^2/4+(t₂*(t₂-1)/2-u₂^2/4) ≥
      (t₁+t₂-τ/4)^2/4-τ^2/32-(t₁+t₂)/2 := by
  have hτ₀ : 0 ≤ τ := by linarith
  have hsum : (u₁+u₂)^2 ≤ τ^2 :=
    pow_le_pow_left₀ (add_nonneg hu₁ hu₂) hτ 2
  have hcross := mul_nonneg hu₁ hu₂
  have hsub : t₁+t₂-τ/4 ≤ (t₁-u₁/4)+(t₂-u₂/4) := by linarith
  have hs := pow_le_pow_left₀ hpos hsub 2
  nlinarith only [mul_nonneg hu₁ (sub_nonneg.mpr h₁),
    mul_nonneg hu₂ (sub_nonneg.mpr h₂),hs,hsum,hcross,
    sq_nonneg ((t₁-u₁/4)-(t₂-u₂/4))]

private theorem log_590_upper : Real.log (590 : ℝ) ≤ 32/5 := by
  have h : (590 : ℚ) ≤ ∑ i ∈ range 26, (32/5 : ℚ)^i/i.factorial := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hr
  have hE := hr.trans (Real.sum_le_exp_of_nonneg (x := 32/5) (by norm_num) 26)
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 590),Real.exp_le_exp] at hE
  exact hE

theorem tail_scalar_envelope {n : ℝ} (hn : 1180 ≤ n) :
    329/800+(27/10)/Real.sqrt n+(2+Real.log (n/2))/n < (n-1)/(2*n) := by
  have hn₀ : 0 < n := by linarith
  have hb : (687/20 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn₀.le]
    linarith only [hn]
  have hs := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (27/10 : ℝ))
    (by norm_num : 0 < (687/20 : ℝ)) hb
  have hl : Real.log (n/2) ≤ 32/5+(n/1180-1) := by
    rw [show n/2 = 590*(n/1180) by ring,Real.log_mul (by norm_num)
      (ne_of_gt (div_pos hn₀ (by norm_num)))]
    linarith only [log_590_upper,Real.log_le_sub_one_of_pos (div_pos hn₀ (by norm_num : (0 : ℝ) < 1180))]
  have hln : (2+Real.log (n/2))/n ≤ (2+32/5)/1180 := by
    apply (div_le_iff₀ hn₀).mpr
    linarith only [hl,hn]
  have ht : (1179/2360 : ℝ) ≤ (n-1)/(2*n) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*n)).mpr
    linarith only [hn]
  linarith only [hs,hln,ht]

theorem large_omitter_margin {n : ℝ} (hn : 820 ≤ n) :
    (497/1000 : ℝ)*n^2 < n*(n-1)/2+1-(n-1) := by
  have hp := mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ n-820 by linarith)
  linarith only [hp,hn]

private theorem log_bound_from_rational_series {x y : ℚ}
    (hx : 0 < x) (hy : 0 ≤ y)
    (h : x ≤ ∑ i ∈ range 26, y^i/i.factorial) : Real.log (x : ℝ) ≤ y := by
  have hr := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hr
  have hE := hr.trans (Real.sum_le_exp_of_nonneg (x := (y : ℝ)) (by exact_mod_cast hy) 26)
  have hp : (0 : ℝ) < x := by exact_mod_cast hx
  rwa [← Real.exp_log hp,Real.exp_le_exp] at hE

theorem large_omitter_rounding_uniform {n : ℝ} (hn : 820 ≤ n) :
    (Real.log ((2*n+1)/9)+1/3+9/4)/n ≤ 8/820 := by
  have hn₀ : 0 < n := by linarith
  have hb := log_bound_from_rational_series (x := 1641/9) (y := 65/12)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hb
  have hlog : Real.log ((2*n+1)/9) ≤ 65/12+((2*n+1)/1641-1) := by
    rw [show (2*n+1)/9 = (1641/9)*((2*n+1)/1641) by ring,
      Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
    have hh := Real.log_le_sub_one_of_pos (show 0 < (2*n+1)/1641 by positivity)
    linarith only [hb,hh]
  apply (div_le_iff₀ hn₀).mpr
  linarith only [hlog,hn]

theorem two_point_large_exclusive_scalar_tail {n : ℝ} (hn : 2500 ≤ n) :
    329/800+1/12+(5+Real.log (n/2))/n+96/n^2 < 1/2 := by
  have hn₀ : 0 < n := by linarith
  have hb := log_bound_from_rational_series (x := 1250) (y := 8)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hb
  have hlog : Real.log (n/2) ≤ 8+(n/2500-1) := by
    rw [show n/2 = 1250*(n/2500) by ring,Real.log_mul (by norm_num)
      (ne_of_gt (by positivity))]
    linarith only [hb,Real.log_le_sub_one_of_pos (show 0 < n/2500 by positivity)]
  have h₁ : (5+Real.log (n/2))/n ≤ 13/2500 := by
    apply (div_le_iff₀ hn₀).mpr
    linarith only [hlog,hn]
  have h₂ : (96 : ℝ)/n^2 ≤ 96/2500^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hn 2)
  linarith only [h₁,h₂]

#print axioms large_omitter_rounding_uniform
#print axioms two_point_large_exclusive_scalar_tail
#print axioms rectangle_pivot_envelope
#print axioms two_missing_cliques_envelope
#print axioms tail_scalar_envelope
#print axioms large_omitter_margin

end Erdos272.Nonstarred.Cutoff820
