import Nonstarred.RefinedTailLean.Mixed

namespace Erdos272.Nonstarred

theorem rectangle_floor_product_error {a b u v ea eb : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : |a-u| ≤ ea) (hb : |b-v| ≤ eb) :
    |a*b-u*v| ≤ v*ea+u*eb+ea*eb := by
  have he : a*b-u*v = (a-u)*v+u*(b-v)+(a-u)*(b-v) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h₁ := abs_add_le ((a-u)*v) (u*(b-v))
  have h₂ := mul_le_mul_of_nonneg_left ha hv
  have h₃ := mul_le_mul_of_nonneg_left hb hu
  have h₄ := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg hu] at h₁
  rw [abs_mul]
  linarith only [h₁,h₂,h₃,h₄]

theorem mixed_class_six_aggregate_rounding {n R s z c y d H m : ℝ}
    {first cross inside endpoint : ℝ}
    (hs : 0 ≤ s) (hz : 0 ≤ z) (hcy : 0 ≤ c-y) (hcz : c+z ≤ R-s)
    (hy : 0 ≤ y) (hR : R ≤ n) (hd : 0 < d)
    (hH : 1 ≤ H) (hm : 0 < m) (hm' : n ≤ 2*d*m)
    (hfirst : first ≤ ((c-y)+z)*H/d+m+(c-y)*z/(d^2*m))
    (hcross : cross ≤ ((R-s)+2*s)*H/d+2*m+s*(R-s)/(d^2*m))
    (hinside : inside ≤ s*H/d+m/2+s^2/(2*d^2*m))
    (hendpoint : endpoint ≤ 2*n/d)
    (hmUpper : m ≤ n/d) :
    first+cross+inside+endpoint ≤ n/d*(3*H+7) := by
  have hns : s ≤ n := by linarith
  have hcoef : (c-y)+z+(R-s)+2*s+s ≤ 3*n := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ H/d by positivity)
  have hprod : (c-y)*z ≤ (R-s)^2/2 := by
    have hsz : 0 ≤ R-s := by linarith
    have h := mul_le_mul (show c-y+z ≤ R-s by linarith)
      (show c-y+z ≤ R-s by linarith) (add_nonneg hcy hz) hsz
    nlinarith only [h,sq_nonneg (c-y-z),sq_nonneg (R-s)]
  have hvol : (c-y)*z+s*(R-s)+s^2/2 ≤ n^2/2 := by
    have hRn := mul_le_mul hR hR (show 0 ≤ R by linarith) (show 0 ≤ n by linarith)
    nlinarith only [hprod,hRn]
  have ht : (c-y)*z/(d^2*m)+s*(R-s)/(d^2*m)+s^2/(2*d^2*m) ≤ n/d := by
    have pos : 0 < d^2*m := by positivity
    have he : (c-y)*z/(d^2*m)+s*(R-s)/(d^2*m)+s^2/(2*d^2*m) =
        ((c-y)*z+s*(R-s)+s^2/2)/(d^2*m) := by ring
    rw [he]
    apply (div_le_iff₀ pos).mpr
    have h := mul_le_mul_of_nonneg_left hm' (show 0 ≤ n/2 by linarith)
    have he' : n/d*(d^2*m) = n*d*m := by field_simp; ring
    rw [he']
    nlinarith only [h,hvol]
  have hn' : 0 ≤ n/d := div_nonneg (hs.trans hns) hd.le
  have hall := add_le_add (add_le_add (add_le_add hfirst hcross) hinside) hendpoint
  calc
    _ ≤ _ := hall
    _ = ((c-y)+z+(R-s)+2*s+s)*(H/d) + (7/2)*m +
        ((c-y)*z/(d^2*m)+s*(R-s)/(d^2*m)+s^2/(2*d^2*m)) + 2*n/d := by ring
    _ ≤ 3*n*(H/d)+(7/2)*(n/d)+n/d+2*n/d :=
      add_le_add_right (add_le_add (add_le_add h₁
        (mul_le_mul_of_nonneg_left hmUpper (by norm_num))) ht) _
    _ ≤ _ := by
      calc
        _ = n/d*(3*H+13/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hn'

#print axioms rectangle_floor_product_error
#print axioms mixed_class_six_aggregate_rounding

end Erdos272.Nonstarred
