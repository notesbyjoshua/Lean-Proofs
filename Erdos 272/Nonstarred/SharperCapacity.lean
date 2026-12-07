import Nonstarred.TotientTail

namespace Erdos272.Nonstarred

private noncomputable def capacityPolynomial (t l M : ℝ) : ℝ :=
  (83/180)*l*M - (97/360)*(l^2+M^2) + l+M-1 + t*(t+1)/2

private theorem capacityPolynomial_nonpos {t l M : ℝ} (ht : 2 ≤ t)
    (hl : l ≤ t) (hM : 7*t/3 ≤ M) (htail : 24 ≤ t ∨ (t ≤ 23 ∧ 55 ≤ M)) :
    capacityPolynomial t l M ≤ 0 := by
  have hleft : capacityPolynomial t l M ≤ capacityPolynomial t t M := by
    have h := mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 166*M-97*(l+t)+360 by linarith)
    unfold capacityPolynomial
    nlinarith
  apply hleft.trans
  rcases htail with h24 | h55
  · have hright := mul_nonneg (sub_nonneg.mpr hM)
      (show 0 ≤ 97*(M+7*t/3)-166*t-360 by linarith)
    have htail := mul_nonneg (sub_nonneg.mpr h24)
      (show 0 ≤ (13/81)*(t+24)-23/6 by linarith)
    unfold capacityPolynomial
    nlinarith
  · obtain ⟨h23,h55⟩ := h55
    have hright := mul_nonneg (sub_nonneg.mpr h55)
      (show 0 ≤ 97*(M+55)-166*t-360 by linarith)
    have htail := mul_nonneg (sub_nonneg.mpr h23)
      (show 0 ≤ 83*(t+23)+166*55+540 by linarith)
    unfold capacityPolynomial
    nlinarith

theorem sharperCapacity_tail {t l M : ℕ} (hl : 2 ≤ l) (hlt : l ≤ t)
    (hM : 7*t < 3*M) (htail : 24 ≤ t ∨ 55 ≤ M) :
    2*(noncoprimeRectangle l M).card + 2*(l+M) + t*(t+1) ≤
      2*(totientSum l+totientSum M) := by
  have hl' : (l : ℝ) ≤ t := by exact_mod_cast hlt
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast hl.trans hlt
  have hM' : (7 : ℝ)*t < 3*M := by exact_mod_cast hM
  have htailNat : 24 ≤ t ∨ (t ≤ 23 ∧ 55 ≤ M) := by omega
  have ht₀ : (24 : ℝ) ≤ t ∨ ((t : ℝ) ≤ 23 ∧ (55 : ℝ) ≤ M) := by exact_mod_cast htailNat
  have hpoly := capacityPolynomial_nonpos ht' hl' (by linarith) ht₀
  have hJ := noncoprimeRectangle_bound l M
  have hp := totientSum_quadratic (show 1 ≤ l by omega)
  have hq := totientSum_quadratic (show 1 ≤ M by omega)
  unfold capacityPolynomial at hpoly
  have hc : 2*((noncoprimeRectangle l M).card : ℝ) + 2*((l : ℝ)+M) +
      (t : ℝ)*(t+1) ≤ 2*((totientSum l : ℝ)+totientSum M) := by linarith
  exact_mod_cast hc

#print axioms sharperCapacity_tail

private def capacityLimit (M : ℕ) : ℕ := min 23 ((3*M-1)/7)

private def capacityAt (l M : ℕ) : Prop :=
  2*(noncoprimeRectangle l M).card + 2*(l+M) +
    capacityLimit M*(capacityLimit M+1) ≤ 2*(totientSum l+totientSum M)

section

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem capacity_rows_5_14 {l M : ℕ} (hl : 2 ≤ l)
    (hlo : 5 ≤ M) (hhi : M ≤ 14) (hlt : l ≤ capacityLimit M) : capacityAt l M := by
  unfold capacityAt
  interval_cases M <;> norm_num [capacityLimit] at hlt ⊢ <;> interval_cases l <;> decide

private theorem capacity_rows_15_24 {l M : ℕ} (hl : 2 ≤ l)
    (hlo : 15 ≤ M) (hhi : M ≤ 24) (hlt : l ≤ capacityLimit M) : capacityAt l M := by
  unfold capacityAt
  interval_cases M <;> norm_num [capacityLimit] at hlt ⊢ <;> interval_cases l <;> decide

private theorem capacity_rows_25_34 {l M : ℕ} (hl : 2 ≤ l)
    (hlo : 25 ≤ M) (hhi : M ≤ 34) (hlt : l ≤ capacityLimit M) : capacityAt l M := by
  unfold capacityAt
  interval_cases M <;> norm_num [capacityLimit] at hlt ⊢ <;> interval_cases l <;> decide

private theorem capacity_rows_35_44 {l M : ℕ} (hl : 2 ≤ l)
    (hlo : 35 ≤ M) (hhi : M ≤ 44) (hlt : l ≤ capacityLimit M) : capacityAt l M := by
  unfold capacityAt
  interval_cases M <;> norm_num [capacityLimit] at hlt ⊢ <;> interval_cases l <;> decide

private theorem capacity_rows_45_54 {l M : ℕ} (hl : 2 ≤ l)
    (hlo : 45 ≤ M) (hhi : M ≤ 54) (hlt : l ≤ capacityLimit M) : capacityAt l M := by
  unfold capacityAt
  interval_cases M <;> norm_num [capacityLimit] at hlt ⊢ <;> interval_cases l <;> decide

end

private theorem sharperCapacity_finite_rows {l M : ℕ} (hl : 2 ≤ l)
    (hM : M ≤ 54) (hlt : l ≤ capacityLimit M) : capacityAt l M := by
  have hlo : 5 ≤ M := by unfold capacityLimit at hlt; omega
  by_cases h14 : M ≤ 14
  · exact capacity_rows_5_14 hl hlo h14 hlt
  by_cases h24 : M ≤ 24
  · exact capacity_rows_15_24 hl (by omega) h24 hlt
  by_cases h34 : M ≤ 34
  · exact capacity_rows_25_34 hl (by omega) h34 hlt
  by_cases h44 : M ≤ 44
  · exact capacity_rows_35_44 hl (by omega) h44 hlt
  exact capacity_rows_45_54 hl (by omega) hM hlt

theorem sharperCapacity_finite {t l M : ℕ} (hl : 2 ≤ l) (hlt : l ≤ t)
    (hM : 7*t < 3*M) (ht : t ≤ 23) (hhi : M ≤ 54) :
    2*(noncoprimeRectangle l M).card + 2*(l+M) + t*(t+1) ≤
      2*(totientSum l+totientSum M) := by
  have hlimit : t ≤ capacityLimit M := by unfold capacityLimit; omega
  have hs := sharperCapacity_finite_rows hl hhi (hlt.trans hlimit)
  unfold capacityAt at hs
  exact (Nat.add_le_add_left (Nat.mul_le_mul hlimit (by omega)) _).trans hs

theorem sharperCapacity {t l M : ℕ} (hl : 2 ≤ l) (hlt : l ≤ t)
    (hM : 7*t < 3*M) :
    2*(noncoprimeRectangle l M).card + 2*(l+M) + t*(t+1) ≤
      2*(totientSum l+totientSum M) := by
  by_cases h : 24 ≤ t ∨ 55 ≤ M
  · exact sharperCapacity_tail hl hlt hM h
  · exact sharperCapacity_finite hl hlt hM (by omega) (by omega)

#print axioms sharperCapacity_finite
#print axioms sharperCapacity

end Erdos272.Nonstarred
