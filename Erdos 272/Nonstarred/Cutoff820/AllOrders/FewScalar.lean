import Mathlib.Tactic

namespace Erdos272.Nonstarred.Cutoff820.AllOrders

/-- Scalar comparison for the few-short-row case with 2s² ≤ 5n. -/
theorem few_scalar {z : ℝ} (ha : 27/20 ≤ z) (hb : z ≤ 8/5) :
    5/(12*z^2) + z^4/75 + z/28 + 129/800 + 11/1352 + 11/(4*820) < 1/2 := by
  let a : ℝ := 27/20
  let b : ℝ := 8/5
  have hz : 0 < z := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have hc : 5/(12*z^2) ≤ 4*((b-z)*(5/(12*a^2))+(z-a)*(5/(12*b^2))) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 12*z^2)).mpr
    have hh := mul_nonneg hprod (show 0 ≤ (a+b)*z+a*b by unfold a b; positivity)
    unfold a b at *
    nlinarith only [hh]
  have hd : z^4 ≤ 4*((b-z)*a^4+(z-a)*b^4) := by
    have hh := mul_nonneg hprod
      (show 0 ≤ z^2+(a+b)*z+a^2+a*b+b^2 by unfold a b; positivity)
    unfold a b at *
    nlinarith only [hh]
  unfold a b at *
  linarith only [hc,hd,ha]

#print axioms few_scalar
end Erdos272.Nonstarred.Cutoff820.AllOrders
