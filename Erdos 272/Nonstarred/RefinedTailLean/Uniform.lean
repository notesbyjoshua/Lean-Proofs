import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

noncomputable def tailExceptions (x : ℝ) : ℝ :=
  (82/100 + (4/15)*x)^2/2 + 2*x

noncomputable def tailMixedError (x : ℝ) : ℝ :=
  126 + 18*x + (3/2)*x^2 + tailExceptions x

noncomputable def tailAvoiderRatio (n x : ℝ) : ℝ :=
  (1565/119)*(tailMixedError x+1/2) + 106565/1000 +
    (3104/1000)*(1+1/n)+12/n

theorem refined_log_at_base : Real.log (1220000 : ℝ) ≤ 14015/1000 := by
  have hq : (1220000 : ℚ) ≤ ∑ i ∈ range 36, (14015/1000 : ℚ)^i / i.factorial := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at hr
  have hs := Real.sum_le_exp_of_nonneg (x := 14015/1000) (by norm_num) 36
  rw [← Real.exp_log (show (0 : ℝ) < 1220000 by norm_num)] at hr
  exact Real.exp_le_exp.mp (hr.trans hs)

private theorem scaled_log_envelope {n : ℝ} (hn : 1220000 ≤ n) :
    ∃ s : ℝ, 1 ≤ s ∧ n = 1220000*s^2 ∧ 0 ≤ Real.log n ∧
      Real.log n ≤ (14015/1000)*s := by
  let s := Real.sqrt (n/1220000)
  have hs₂ : s^2 = n/1220000 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 1 ≤ s := by
    by_contra! h
    have hprod := mul_nonneg hs0 (show 0 ≤ 1-s by linarith)
    nlinarith [show 1 ≤ n/1220000 by linarith]
  have hn' : n = 1220000*s^2 := by linarith
  have hlog : Real.log n = Real.log (1220000 : ℝ) + 2*Real.log s := by
    conv_lhs => rw [hn',Real.log_mul (by norm_num) (pow_ne_zero _ (by linarith)),Real.log_pow]
    norm_num
  refine ⟨s,hs,hn',Real.log_nonneg (by linarith),?_⟩
  rw [hlog]
  have hx := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
  linarith [refined_log_at_base]

theorem refined_uniform_budgets {n : ℝ} (hn : 1220000 ≤ n) :
    (200 + tailExceptions (Real.log n) + 4*(1+Real.log n) +
      36*(1+Real.log n)^2 + 1/2 < n/80) ∧
    (1+1/(212/1000 : ℝ))*tailAvoiderRatio n (Real.log n) +
      (1/(212/1000 : ℝ))*((354/100 : ℝ)*(1+Real.log n)+1) +
      (1+Real.log n)+tailExceptions (Real.log n) ≤ (4464/100000 : ℝ)*n := by
  obtain ⟨s,hs,hsq,hlog0,hlog⟩ := scaled_log_envelope hn
  let x := Real.log n
  let L : ℝ := 14015/1000
  have hs1 : 1 ≤ s^2 := by nlinarith
  have hss : s ≤ s^2 := by nlinarith
  have hx : x ≤ L*s := hlog
  have hx0 : 0 ≤ x := hlog0
  have hH : 1+x ≤ (1+L)*s := by linarith
  have hH2 : (1+x)^2 ≤ (1+L)^2*s^2 := by
    have := mul_le_mul hH hH (by linarith : 0 ≤ 1+x)
      (by positivity : 0 ≤ (1+L)*s)
    nlinarith
  have hx2 : x^2 ≤ L^2*s^2 := by
    have := mul_le_mul hx hx hx0 (by positivity : 0 ≤ L*s)
    nlinarith
  have hxS : x ≤ L*s^2 := hx.trans (mul_le_mul_of_nonneg_left hss (by positivity))
  have he : tailExceptions x ≤ tailExceptions L*s^2 := by
    unfold tailExceptions
    dsimp [L] at hx2 hxS ⊢
    nlinarith
  have hm : tailMixedError x ≤ tailMixedError L*s^2 := by
    unfold tailMixedError
    norm_num [L,tailExceptions] at he ⊢
    norm_num [L] at hx2 hxS
    nlinarith only [he,hx2,hxS,hs1]
  have hn0 : 0 < n := by linarith
  have hinv : 1/n ≤ (1/1220000 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hn
  have hR : tailAvoiderRatio n x ≤ tailAvoiderRatio 1220000 L*s^2 := by
    unfold tailAvoiderRatio
    norm_num [L,tailMixedError,tailExceptions] at hm ⊢
    have h12 : 12/n = 12*(1/n) := by ring
    rw [h12]
    simp only [one_div] at hinv ⊢
    nlinarith only [hm,hinv,hs1]
  have hH' : 1+x ≤ (1+L)*s^2 := by linarith
  have hbase₁ : 200+tailExceptions L+4*(1+L)+36*(1+L)^2+1/2 < (1220000 : ℝ)/80 := by
    norm_num [L,tailExceptions]
  have hbase₂ :
      (1+1/(212/1000 : ℝ))*tailAvoiderRatio 1220000 L +
      (1/(212/1000 : ℝ))*((354/100 : ℝ)*(1+L)+1) +
      (1+L)+tailExceptions L < (4464/100000 : ℝ)*1220000 := by
    norm_num [L,tailAvoiderRatio,tailMixedError,tailExceptions]
  have hb₁ := mul_lt_mul_of_pos_right hbase₁ (show 0 < s^2 by linarith)
  have hb₂ := mul_lt_mul_of_pos_right hbase₂ (show 0 < s^2 by linarith)
  change 200 + tailExceptions x + 4*(1+x) + 36*(1+x)^2 + 1/2 < n/80 ∧ _
  norm_num [L,tailAvoiderRatio,tailMixedError,tailExceptions] at hb₁ hb₂
  norm_num [L] at hH2 hH'
  norm_num [L,tailExceptions] at he
  constructor
  · norm_num [tailExceptions]
    nlinarith only [hb₁,hsq,he,hH2,hH',hs1]
  · change (1+1/(212/1000 : ℝ))*tailAvoiderRatio n x +
        (1/(212/1000 : ℝ))*((354/100 : ℝ)*(1+x)+1)+(1+x)+tailExceptions x ≤
        (4464/100000 : ℝ)*n
    norm_num [L,tailAvoiderRatio,tailMixedError,tailExceptions] at hR ⊢
    nlinarith only [hb₂,hsq,he,hH',hR,hs1]

#print axioms refined_log_at_base
#print axioms refined_uniform_budgets

end Erdos272.Nonstarred
