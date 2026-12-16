import Nonstarred.RefinedTailLean.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem mixed_one_sided_product_loss {n L x r c s α : ℝ}
    (hN : n = L+x+r) (hL : 0 ≤ L) (hx : 0 ≤ x) (hc : c ≤ L)
    (hs : s ≤ r) (hα : 0 ≤ α) (ha : α ≤ 1645/1000) :
    α*L*x+r*x + α*c*(r-s)+s*(L+r)-s^2/2+(119/1000)*L*x ≤ n^2/2 := by
  let z := r-s
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have h₁ := mul_le_mul_of_nonneg_right ha (mul_nonneg hL hx)
  have h₂ := mul_le_mul_of_nonneg_right ha (mul_nonneg hL hz)
  have h₃ := mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hc)) hz
  have h₄ := sq_nonneg (z-(645/1000 : ℝ)*L)
  have h₅ := sq_nonneg (x-(764/1000 : ℝ)*L)
  dsimp [z] at h₂ h₃ h₄
  rw [hN]
  nlinarith only [h₁,h₂,h₃,h₄,h₅,sq_nonneg L]

theorem mixed_one_sided_weighted_loss {ι : Type*} {K : Finset ι} {w s : ι → ℝ}
    {n L x r c α family M : ℝ}
    (hN : n = L+x+r) (hL : 0 ≤ L) (hx : 0 ≤ x) (hc : c ≤ L)
    (hs : ∀ d ∈ K, s d ≤ r) (hα : 0 ≤ α) (ha : α ≤ 1645/1000)
    (hw : ∀ d ∈ K, 0 ≤ w d) (hw₁ : (∑ d ∈ K, w d) = 1)
    (hmixed : family ≤ α*L*x+r*x +
      (∑ d ∈ K, w d*(α*c*(r-s d)+s d*(L+r)-(s d)^2/2))+n*M)
    (hsize : n^2/2-n/2 ≤ family) :
    (119/1000 : ℝ)*L*x ≤ n*(M+1/2) := by
  have hpoint : ∀ d ∈ K, w d*(α*L*x+r*x+α*c*(r-s d)+s d*(L+r)-(s d)^2/2+
      (119/1000 : ℝ)*L*x) ≤ w d*(n^2/2) := by
    intro d hd
    have h := mixed_one_sided_product_loss hN hL hx hc (hs d hd) hα ha
    apply mul_le_mul_of_nonneg_left _ (hw d hd)
    linarith
  have h := sum_le_sum hpoint
  have hrew (d : ι) : w d*(α*L*x+r*x+α*c*(r-s d)+s d*(L+r)-(s d)^2/2+
      (119/1000 : ℝ)*L*x) =
      w d*(α*L*x+r*x+(119/1000 : ℝ)*L*x) +
       w d*(α*c*(r-s d)+s d*(L+r)-(s d)^2/2) := by ring
  simp only [hrew,sum_add_distrib,← sum_mul,hw₁,one_mul] at h
  nlinarith only [h,hmixed,hsize]

theorem mixed_endpoint_budget {n L x AP nonAP u : ℝ}
    (hL : 0 ≤ L) (hx : 0 ≤ x) (hn : L+x ≤ n)
    (hLx : (119/1000 : ℝ)*L*x ≤ n*(tailMixedError u+1/2))
    (hAP : AP ≤ (1565/1000 : ℝ)*L*(x+1)+(3104/1000 : ℝ)*(L+x+1)+12)
    (hcrooked : nonAP ≤ 105*n) (hnpos : 0 < n) :
    AP+nonAP ≤ n*tailAvoiderRatio n u := by
  unfold tailAvoiderRatio
  have hn' : n*(1/n) = 1 := by field_simp <;> ring
  have hn'' : n*(12/n)=12 := by field_simp <;> ring
  have hLle : L ≤ n := by linarith
  have he : n * ((1565 / 119 : ℝ) * (tailMixedError u + 1 / 2) + 106565 / 1000 +
      3104 / 1000 * (1 + 1 / n) + 12 / n) =
      (1565/119)* (n*(tailMixedError u+1/2)) + (109669/1000)*n + (3104/1000) +12 := by
    calc
      _ = (1565/119)* (n*(tailMixedError u+1/2)) + (109669/1000)*n +
        (3104/1000)*(n*(1/n)) + n*(12/n) := by ring
      _ = _ := by rw [hn',hn'']; ring
  rw [he]
  nlinarith only [hAP,hcrooked,hLx,hLle,hn]

theorem straddling_step_at_least_three {T U k n α : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hN : T+U ≤ n) (hk : 3 ≤ k)
    (ha : α ≤ 5/3) :
    T^2/4 + (1/k-1/(2*k^2))*(2*T*U+U^2) + (α-1)*n^2/4 ≤ (4/9 : ℝ)*n^2 := by
  have hk0 : 0 < k := by linarith
  have hm : 1/k-1/(2*k^2) ≤ 5/18 := by
    have hpoly : k-1/2 ≤ (5/18 : ℝ)*k^2 := by
      nlinarith only [hk,sq_nonneg (k-3)]
    have he : (1/k-1/(2*k^2))*k^2 = k-1/2 := by field_simp <;> ring
    apply le_of_mul_le_mul_right _ (show 0 < k^2 by positivity)
    rw [he]
    exact hpoly
  have hu : 0 ≤ 2*T*U+U^2 := by positivity
  have ha' := mul_le_mul_of_nonneg_right ha (sq_nonneg n)
  have hm' := mul_le_mul_of_nonneg_right hm hu
  have hs := mul_le_mul hN hN (add_nonneg hT hU) (by linarith : 0 ≤ n)
  nlinarith only [ha',hm',hs,sq_nonneg T]


theorem straddling_only_step_two {T U α n : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hTU : T+U ≤ n) (ha : 0 < α) (ha' : α ≤ 5/3) :
    T^2/4+(T*U+U^2/2)/α ≤ n^2/(2*α) := by
  have hv := mul_le_mul hTU hTU (add_nonneg hT hU) (by linarith : 0 ≤ n)
  have h := mul_le_mul_of_nonneg_right (show α ≤ 2 by linarith) (sq_nonneg T)
  apply (le_div_iff₀ (show 0 < 2*α by positivity)).2
  have he : (T^2/4+(T*U+U^2/2)/α)*(2*α) = α*T^2/2+2*T*U+U^2 := by
    field_simp
    <;> ring
  rw [he]
  nlinarith only [h,hv]

theorem straddling_step_two_leading_deficit {α n : ℝ} (hα : 0 < α) (ha : α ≤ 5/3) :
    (1/2-1/(8*α)+1/16)*n^2 ≤ (1/2-1/80)*n^2 := by
  have hb : (3/40 : ℝ) ≤ 1/(8*α) := by
    apply (le_div_iff₀ (by positivity : 0 < 8*α)).2
    linarith
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg n)

theorem straddling_excluded_from_count {n family : ℝ} (hn : 1220000 ≤ n)
    (hsize : n^2/2-n/2 ≤ family)
    (hmixed : family ≤ (1/2-1/80)*n^2 +
      n*(200+tailExceptions (Real.log n)+4*(1+Real.log n)+36*(1+Real.log n)^2)) :
    False := by
  have h := mul_lt_mul_of_pos_left (refined_uniform_budgets hn).1
    (show 0 < n by linarith)
  nlinarith only [h,hsize,hmixed]

#print axioms straddling_only_step_two
#print axioms straddling_step_two_leading_deficit
#print axioms straddling_excluded_from_count
#print axioms mixed_one_sided_weighted_loss
#print axioms mixed_endpoint_budget
#print axioms straddling_step_at_least_three

end Erdos272.Nonstarred
