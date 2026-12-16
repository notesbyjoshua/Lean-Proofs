import Nonstarred.MixedAvoiderLean.HigherSteps
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

noncomputable def mixedAlpha : ℝ := ∑' d : ℕ, 1/(d : ℝ)^2

private theorem mixed_series_summable : Summable fun d : ℕ => 1/(d : ℝ)^2 := by
  simpa only [one_div] using (Real.summable_nat_pow_inv (p := 2)).2 (by decide)

theorem mixed_alpha_pos : 0 < mixedAlpha := by
  have h := mixed_series_summable.sum_le_tsum ({1} : Finset ℕ)
    (fun (d : ℕ) _ => by positivity)
  norm_num at h
  exact zero_lt_one.trans_le (by simpa only [mixedAlpha,one_div] using h)

theorem mixed_alpha_le_1645 : mixedAlpha ≤ 1645/1000 := by
  rw [mixedAlpha, hasSum_zeta_two.tsum_eq]
  have hs := mul_nonneg (sub_nonneg.mpr Real.pi_lt_d4.le)
    (show 0 ≤ (3.1416 : ℝ) + Real.pi by linarith [Real.pi_pos])
  nlinarith only [hs]

theorem mixed_alpha_le_five_thirds : mixedAlpha ≤ 5/3 :=
  mixed_alpha_le_1645.trans (by norm_num)

theorem mixed_finite_weights (K : Finset ℕ) :
    (∑ d ∈ K, 1/(mixedAlpha*(d : ℝ)^2)) ≤ 1 := by
  have h := mixed_series_summable.sum_le_tsum K (fun (d : ℕ) _ => by positivity)
  have he (d : ℕ) : 1/(mixedAlpha*(d : ℝ)^2) = (1/(d : ℝ)^2)/mixedAlpha := by
    rw [div_mul_eq_div_div_swap]
  simp only [he,← sum_div]
  exact (div_le_iff₀ mixed_alpha_pos).mpr (by simpa [mixedAlpha] using h)

theorem mixed_finite_weights_without_two {K : Finset ℕ} (h₂ : 2 ∉ K) :
    (∑ d ∈ K, 1/(mixedAlpha*(d : ℝ)^2)) ≤ 1-1/(4*mixedAlpha) := by
  have h := mixed_finite_weights (insert 2 K)
  rw [sum_insert h₂] at h
  have he : 1/(mixedAlpha*(↑(2 : ℕ) : ℝ)^2) = 1/(4*mixedAlpha) := by
    norm_num
    ring
  rw [he] at h
  linarith only [h]

#print axioms mixed_alpha_le_five_thirds
#print axioms mixed_finite_weights_without_two

end Erdos272.Nonstarred
