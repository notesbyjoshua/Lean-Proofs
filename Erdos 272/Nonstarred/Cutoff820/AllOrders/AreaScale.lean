import Nonstarred.Cutoff820.AllOrders.StockLengths

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
variable {x y a b q s t : ℝ}

private def gain (d x : ℝ) := squarePos x - squarePos (x-d)

private theorem gain_increases (hd : 0 ≤ t) (h : x ≤ y) : gain t x ≤ gain t y := by
  have hh := stock_mono_right (s := (1:ℝ)/2) hd (sub_le_sub_right h t)
  unfold stockArea at hh
  rw [show t+(x-t)-1/2+1/2 = x by ring,show x-t-1/2+1/2 = x-t by ring,
    show t+(y-t)-1/2+1/2 = y by ring,show y-t-1/2+1/2 = y-t by ring] at hh
  unfold gain
  linarith only [hh]

private theorem gain_add (_hd : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gain t x + gain t y ≤ gain t (x+y) := by
  unfold gain squarePos
  rw [max_eq_left hx,max_eq_left hy,max_eq_left (add_nonneg hx hy)]
  by_cases hu : t ≤ x+y
  · rw [max_eq_left (sub_nonneg.mpr hu)]
    rcases le_total t x with h|h <;> rcases le_total t y with k|k
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr k)]
      nlinarith only [sq_nonneg t]
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr k)]
      nlinarith only [mul_le_mul_of_nonneg_left k hy,sq_nonneg y]
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr k)]
      nlinarith only [mul_le_mul_of_nonneg_left h hx,sq_nonneg x]
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr k)]
      nlinarith only [mul_le_mul (show x+y-t ≤ x by linarith) (show x+y-t ≤ y by linarith)
        (sub_nonneg.mpr hu) hx,mul_nonneg hx hy]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hu))]
    nlinarith only [mul_nonneg hx hy,sq_nonneg (max (x-t) 0),sq_nonneg (max (y-t) 0)]

theorem stock_antitone (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1/2 ≤ s) (ht : s ≤ t) :
    stockArea a b t ≤ stockArea a b s := by
  let u := a-s+1/2
  let v := b-s+1/2
  let w := a+b-s+1/2
  have clip (x : ℝ) : gain (t-s) x = gain (t-s) (max x 0) := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h]
      unfold gain squarePos
      rw [max_eq_right h,max_eq_right (show x-(t-s) ≤ 0 by linarith),
        max_eq_right (show 0-(t-s) ≤ 0 by linarith),max_self]
  have h : gain (t-s) u + gain (t-s) v ≤ gain (t-s) w := by
    by_cases hw : 0 ≤ w
    · rw [clip u,clip v]
      refine (gain_add (sub_nonneg.mpr ht) (le_max_right _ _) (le_max_right _ _)).trans
        (gain_increases (sub_nonneg.mpr ht) ?_)
      unfold w at hw
      unfold u v w
      cases le_total 0 (a-s+1/2) with
      | inl h =>
        rw [max_eq_left h]
        rcases le_total 0 (b-s+1/2) with k|k
        · rw [max_eq_left k]; linarith
        · rw [max_eq_right k]; linarith
      | inr h =>
        rw [max_eq_right h,zero_add]
        exact max_le (by linarith) hw
    · have h₁ : u ≤ w := by unfold u w; linarith
      have h₂ : v ≤ w := by unfold v w; linarith
      have hz (x : ℝ) (hx : x ≤ w) : gain (t-s) x = 0 := by
        unfold gain squarePos
        rw [max_eq_right (show x ≤ 0 by linarith),max_eq_right (show x-(t-s) ≤ 0 by linarith)]
        ring
      rw [hz _ h₁,hz _ h₂,hz _ le_rfl,zero_add]
  unfold gain u v w at h
  rw [show a-s+1/2-(t-s) = a-t+1/2 by ring,show b-s+1/2-(t-s) = b-t+1/2 by ring,
    show a+b-s+1/2-(t-s) = a+b-t+1/2 by ring] at h
  unfold stockArea
  linarith only [h]

theorem squarePos_scale (hq : 0 ≤ q) (x : ℝ) : squarePos (q*x) = q^2*squarePos x := by
  unfold squarePos
  rw [← mul_pow, mul_max_of_nonneg _ _ hq,mul_zero]

theorem stock_scale (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hs : 1/2 ≤ q*s) : q^2 * stockArea a b s ≤ stockArea (q*a) (q*b) (q*s) := by
  have h := stock_antitone (mul_nonneg hq ha) (mul_nonneg hq hb) hs
    (show q*s ≤ q*s+(1-q)/2 by linarith)
  refine le_trans ?_ h
  unfold stockArea
  rw [show q*a+q*b-(q*s+(1-q)/2)+1/2 = q*(a+b-s+1/2) by ring,
      show q*a-(q*s+(1-q)/2)+1/2 = q*(a-s+1/2) by ring,
      show q*b-(q*s+(1-q)/2)+1/2 = q*(b-s+1/2) by ring,
      squarePos_scale hq,squarePos_scale hq,squarePos_scale hq]
  nlinarith only [mul_le_mul hu hu hq zero_le_one]

#print axioms stock_antitone
#print axioms stock_scale
end Erdos272.Nonstarred.Cutoff820.AllOrders
