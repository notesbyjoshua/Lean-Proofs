import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos272.Nonstarred.Cutoff820.AllOrders

noncomputable def armPhi (q y : ℝ) :=
  (max 0 (y-q))^2/2 - (max 0 (y-2*q))^2/4

theorem phi_nonneg {q : ℝ} (hq : 0 ≤ q) (y : ℝ) : 0 ≤ armPhi q y := by
  unfold armPhi
  have h : max 0 (y-2*q) ≤ max 0 (y-q) := max_le_max le_rfl (by linarith)
  nlinarith only [pow_le_pow_left₀ (le_max_left _ _) h 2,sq_nonneg (max 0 (y-q))]

private theorem phi_optimum {t q y : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) :
    t*y-t^2 - (q^2-(max 0 (q-t))^2)/2 ≤ armPhi q y := by
  unfold armPhi
  by_cases hl : y ≤ q
  · rw [max_eq_left (by linarith : y-q ≤ 0),max_eq_left (by linarith : y-2*q ≤ 0)]
    rcases le_total t q with h|h
    · rw [max_eq_right (by linarith : 0 ≤ q-t)]
      nlinarith only [sq_nonneg t,mul_le_mul_of_nonneg_left hl ht]
    · rw [max_eq_left (by linarith : q-t ≤ 0)]
      nlinarith only [sq_nonneg q,mul_le_mul_of_nonneg_left (hl.trans h) ht]
  rw [max_eq_right (by linarith : 0 ≤ y-q)]
  rcases le_total y (2*q) with hu|hu
  · rw [max_eq_left (by linarith : y-2*q ≤ 0)]
    rcases le_total t q with h|h
    · rw [max_eq_right (by linarith : 0 ≤ q-t)]
      nlinarith only [sq_nonneg (t-(y-q))]
    · rw [max_eq_left (by linarith : q-t ≤ 0)]
      nlinarith only [sq_nonneg (t-y/2),sq_nonneg (y-2*q)]
  rw [max_eq_right (by linarith : 0 ≤ y-2*q)]
  rcases le_total t q with h|h
  · rw [max_eq_right (by linarith : 0 ≤ q-t)]
    nlinarith only [sq_nonneg (t-q),sq_nonneg (y-2*q),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
  · rw [max_eq_left (by linarith : q-t ≤ 0)]
    nlinarith only [sq_nonneg (t-y/2)]

/-- L and R are the capacities in steps on either side of a shared site.
At least h steps on one side are necessary to reach the center. -/
theorem arm_rectangle {L R a b h q : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hs : L+R ≤ a+b) (hq : 0 ≤ q)
    (hh : 0 ≤ h) (hc : min L R ≤ a+h) :
    L*R - (q^2-(max 0 (q-h))^2)/2 ≤ a*b + armPhi q (b-a) := by
  let m := min L R
  have he : L*R ≤ m*(a+b-m) := by
    rcases le_total L R with h|h
    · unfold m
      rw [min_eq_left h]
      exact mul_le_mul_of_nonneg_left (by linarith) hl
    · unfold m
      rw [min_eq_right h,mul_comm L R]
      exact mul_le_mul_of_nonneg_left (by linarith) hr
  by_cases low : m ≤ a
  · have hu : max 0 (q-h) ≤ q := max_le hq (by linarith)
    nlinarith only [he,phi_nonneg hq (b-a),pow_le_pow_left₀ (le_max_left _ _) hu 2,
      mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr (low.trans hab))]
  have ht : m-a ≤ h := by change m ≤ a+h at hc; linarith
  have hu : max 0 (q-h) ≤ max 0 (q-(m-a)) := max_le_max le_rfl (by linarith)
  nlinarith only [he,phi_optimum (y := b-a) (by linarith : 0 ≤ m-a) hq,
    pow_le_pow_left₀ (le_max_left _ _) hu 2]

#print axioms arm_rectangle
end Erdos272.Nonstarred.Cutoff820.AllOrders
