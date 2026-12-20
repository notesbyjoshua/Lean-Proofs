import Nonstarred.Cutoff820.AllOrders.ScaleCosts

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
variable {a b i j M x y s t q : ℝ}

theorem pitch_limit {n s : ℕ} (hn : 820 ≤ n) (hl : 17*(n-1) < 200*s) :
    (n-1)/(s-1) ≤ 11 := by
  by_contra! h
  have := (Nat.le_div_iff_mul_le (by omega : 0 < s-1)).mp
    (show 12 ≤ (n-1)/(s-1) by omega)
  omega

noncomputable def projectHalf (M i j : ℝ) := min j (max i (M/2))

/-- Hold the total fixed, and use its nearest feasible midpoint. -/
theorem stock_clamp (ha : 0 ≤ a) (h : a+b ≤ M) (hi : i ≤ a) (hj : a ≤ j) (s : ℝ) :
    stockArea a b s ≤ stockArea (projectHalf M i j) (M-projectHalf M i j) s := by
  refine (stock_mono_right ha (show b ≤ M-a by linarith)).trans ?_
  unfold projectHalf
  rcases le_total j (M/2) with hl|hl
  · rw [min_eq_left (hl.trans (le_max_right _ _))]
    exact stock_toward_middle (by ring) hj (by linarith)
  rcases le_total (M/2) i with hu|hu
  · rw [max_eq_left hu,min_eq_right (hi.trans hj),stock_swap a,stock_swap i]
    exact stock_toward_middle (by ring) (by linarith) (by linarith)
  · rw [max_eq_right hu,min_eq_right hl,show M-M/2 = M/2 by ring]
    exact stock_balanced ha (by linarith)

theorem stock_box (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hs : 1/2 ≤ s) (ht : s ≤ q*t)
    (h : q*a+q*b ≤ M) (hi : i ≤ q*a) (hj : q*a ≤ j) :
    q^2*stockArea a b t ≤ stockArea (projectHalf M i j) (M-projectHalf M i j) s :=
  (stock_scale ha hb hq hu (hs.trans ht)).trans
    ((stock_antitone (mul_nonneg hq ha) (mul_nonneg hq hb) hs ht).trans
      (stock_clamp (mul_nonneg hq ha) h hi hj s))

theorem product_clamp (ha : 0 ≤ a) (h : a+b ≤ M) (hi : i ≤ a) (hj : a ≤ j) :
    a*b ≤ projectHalf M i j * (M-projectHalf M i j) := by
  refine (mul_le_mul_of_nonneg_left (show b ≤ M-a by linarith) ha).trans ?_
  unfold projectHalf
  rcases le_total j (M/2) with hl|hl
  · rw [min_eq_left (hl.trans (le_max_right _ _))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ M-a-j by linarith)]
  rcases le_total (M/2) i with hu|hu
  · rw [max_eq_left hu,min_eq_right (hi.trans hj)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ a+i-M by linarith)]
  · rw [max_eq_right hu,min_eq_right hl]
    nlinarith only [sq_nonneg (a-M/2)]

/-- In the first comparison, a larger pivot product reduces some of the
off-centre terms. Charge the possible decrease before substituting its
upper bound. -/
theorem joint_product_mono (D : Finset ℕ) (hd : D ⊆ Icc 2 11) (hxy : x ≤ y)
    (A S : ℕ → ℝ) :
    329/200*x + ∑ d ∈ D, max (A d) (S d - x/(d:ℝ)^2) ≤
    329/200*y + ∑ d ∈ D, max (A d) (S d - y/(d:ℝ)^2) := by
  have hb : ∑ d ∈ D, 1/(d:ℝ)^2 ≤ (329:ℝ)/200 := by
    refine (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity)).trans ?_
    rw [show Icc 2 11 = ({2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
    norm_num [sum_insert]
  have h (d : ℕ) : max (A d) (S d - x/(d:ℝ)^2) ≤
      max (A d) (S d - y/(d:ℝ)^2) + (y-x)*(1/(d:ℝ)^2) := by
    apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hxy) (by positivity)))
    · refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
      exact le_of_eq (by ring)
  have hs := sum_le_sum (s := D) (fun d _ => h d)
  rw [sum_add_distrib,← mul_sum] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hxy)]

#print axioms pitch_limit
#print axioms stock_box
#print axioms product_clamp
#print axioms joint_product_mono
end Erdos272.Nonstarred.Cutoff820.AllOrders
