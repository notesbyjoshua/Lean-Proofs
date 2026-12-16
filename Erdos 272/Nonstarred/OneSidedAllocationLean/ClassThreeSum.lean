import Nonstarred.OneSidedAllocationLean.CrossSlots
import Nonstarred.MixedAvoiderLean.Weights

namespace Erdos272.Nonstarred

open Finset

theorem class_three_sum_of_endpoint_rectangles {n L R : ℕ}
    {F : Finset (Finset ℕ)} (hF : Admissible n F) (hLR : L ≤ R)
    (S : ℕ → Finset (Finset ℕ)) (hS : ∀ d ∈ Icc 2 n, S d ⊆ F)
    (hends : ∀ d ∈ Icc 2 n, ∀ A ∈ S d,
      ∃ a k : ℕ, 0 < k ∧ a ∈ Icc 1 L ∧ a+(k-1)*d ∈ Ioc R n ∧
        ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d) :
    (∑ d ∈ Icc 2 n, ((S d).card : ℝ)) ≤
      (mixedAlpha-1)*(L : ℝ)*(n-R : ℕ)+2*(n : ℝ)*(1+Real.log n) := by
  let K := Icc 2 n
  let C := (L : ℝ)*(n-R : ℕ)
  have h : (∑ d ∈ K, ((S d).card : ℝ)) ≤
      ∑ d ∈ K, (C*(1/(d : ℝ)^2)+2*((n : ℝ)/d)) := by
    apply sum_le_sum
    intro d hd
    have hstep := mem_Icc.mp hd
    have h := class_three_at_fixed_step hF (hS d hd) (by omega) hstep.2 hLR (hends d hd)
    convert h using 1
    dsimp [C]
    ring
  have hsq : (∑ d ∈ K, 1/(d : ℝ)^2) ≤ mixedAlpha-1 := by
    have hs : Summable fun d : ℕ => 1/(d : ℝ)^2 := by
      simpa only [one_div] using (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
    have h := hs.sum_le_tsum (insert 1 K) (fun _ _ => by positivity)
    have hne : 1 ∉ K := by simp [K]
    rw [sum_insert hne] at h
    change _ ≤ mixedAlpha at h
    norm_num at h
    simpa only [one_div] using (show (∑ d ∈ K, ((d : ℝ)^2)⁻¹) ≤ mixedAlpha-1 by
      linarith only [h])
  have hh := rooted_window_span_bound K (fun d => (n : ℝ)/d)
    (fun d hd => mem_Icc.mpr ⟨by have := (mem_Icc.mp hd).1; omega,(mem_Icc.mp hd).2⟩)
    (fun _ _ => le_rfl)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have hc := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C by positivity)
  have hhh := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)
  dsimp [C,K] at *
  nlinarith only [h,hc,hhh]

#print axioms class_three_sum_of_endpoint_rectangles

end Erdos272.Nonstarred
