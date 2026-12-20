import Nonstarred.Cutoff820.AllOrders.ScaledPitch
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset PitchPack
open scoped Classical

theorem scaled_series {n h : ℕ} (hn : 14400 ≤ n) (hh : 0 < h) (ht : h ≤ n) :
    (↑(∑ d ∈ Icc 1 (n/h), (capacity n d + 4)) : ℝ) ≤
      (n:ℝ)^2 * ((11+5/(h:ℝ))/14400) := by
  let m := n/h
  let T := Icc 1 m
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hh).mpr (by simpa using ht)
  have he : (harmonic m : ℝ) = ∑ d ∈ T, (d:ℝ)⁻¹ := by
    simp only [T,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  have hb : Real.log (14400:ℝ) ≤ 10 := by
    have hc : (14400:ℚ) ≤ ∑ i ∈ range 17, (10:ℚ)^i/i.factorial := by decide +kernel
    have hR := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at hR
    have he' := hR.trans (Real.sum_le_exp_of_nonneg (x := 10) (by norm_num) 17)
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 14400),Real.exp_le_exp] at he'
    exact he'
  have hn' : (14400:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n h
  have hs : (∑ d ∈ T, (d:ℝ)⁻¹) ≤ 11*((n:ℝ)/14400) := by
    have hl := Real.log_le_log hm0 (show (m:ℝ) ≤ 14400*((n:ℝ)/14400) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    rw [← he]
    linarith only [harmonic_le_one_add_log m,hl,hb,hn',
      Real.log_le_sub_one_of_pos (show (0:ℝ) < n/14400 by positivity)]
  have hc : T.card = m := by simp [T,Nat.card_Icc]
  have hd (d) (_ : d ∈ T) : ((capacity n d + 4 : ℕ) : ℝ) ≤ (n:ℝ)*(d:ℝ)⁻¹+5 := by
    have hh' : (↑((n-1)/d) : ℝ) ≤ (n:ℝ)/d :=
      (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le n 1))).trans Nat.cast_div_le
    rw [div_eq_mul_inv] at hh'
    unfold capacity
    push_cast
    linarith
  rw [Nat.cast_sum]
  apply (sum_le_sum hd).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hc]
  have hdiv : (m:ℝ) ≤ (n:ℝ)/h := Nat.cast_div_le
  have hm' := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n/14400 by linarith)
    (show (0:ℝ) ≤ n/h by positivity)
  calc
    _ ≤ (n:ℝ)*(11*(n/14400)) + (n/14400*(n/h))*5 :=
      add_le_add (mul_le_mul_of_nonneg_left hs hn0.le)
        (mul_le_mul_of_nonneg_right (hdiv.trans (by simpa only [one_mul] using hm')) (by norm_num))
    _ = _ := by ring

theorem scaled_budget {n h : ℕ} (hn : 14400 ≤ n) (hh : 25 ≤ h) (ht : h ≤ n) :
    (pitchBudget n h 4 : ℝ) ≤ (n:ℝ)^2 *
      (1/(h:ℝ) + 1/(2*(h:ℝ)-4) + 20*(11+5/(h:ℝ))/14400 + 4/((h:ℝ)*(h-4))) := by
  have hd : (↑(n/h) : ℝ) ≤ (n:ℝ)/h := Nat.cast_div_le
  have he : (↑(n/(2*h-4)) : ℝ) ≤ (n:ℝ)/(2*(h:ℝ)-4) := by
    have e : (↑(2*h-4 : ℕ) : ℝ) = 2*(h:ℝ)-4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ 2*h)]
      push_cast
      rfl
    rw [← e]
    exact Nat.cast_div_le
  have hf : (↑(n/(h-4)) : ℝ) ≤ (n:ℝ)/((h:ℝ)-4) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 4),← Nat.cast_sub (by omega : 4 ≤ h)]
    exact Nat.cast_div_le
  have hz := scaled_series hn (by omega : 0 < h) ht
  unfold pitchBudget
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  calc
    _ ≤ (n:ℝ)/h*n + (n:ℝ)/(2*(h:ℝ)-4)*n +
        4*(4+1)*((n:ℝ)^2*((11+5/(h:ℝ))/14400)) + (n:ℝ)/h*(4*((n:ℝ)/((h:ℝ)-4))) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
        (mul_le_mul_of_nonneg_right he (by positivity)))
        (mul_le_mul_of_nonneg_left hz (by norm_num)))
        (mul_le_mul hd (mul_le_mul_of_nonneg_left hf (by norm_num)) (by positivity) (by positivity))
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem scaled_low {n r b : ℕ} {F : Finset (Finset ℕ)}
    (hn : 14400 ≤ n) (hF : Admissible n F)
    (hb : 30 ≤ b) (hu : b < 162)
    (hr : b^2*n ≤ 14400*r^2) (_hs : 400*r^2 < 729*n) :
    let E := (crookedMembers F).filter fun A => A.card < r
    let h : ℝ := (b:ℝ)-5
    (lowCount F E 4 : ℝ) ≤ (n:ℝ)^2 *
      (1/h + 1/(2*h-4) + 20*(11+5/h)/14400 + 4/(h*(h-4))) := by
  intro E h
  have br : b ≤ r := by
    by_contra! hlt
    nlinarith only [hr,Nat.mul_le_mul_left (b^2) hn,Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)]
  have hl : lowCount F E 4 ≤ pitchBudget n (b-5) 4 := by
    apply scaled_pitch_sum hF (by omega)
    intro A ha he
    have : r ≤ A.card := le_of_not_gt fun h' => he (mem_filter.mpr ⟨ha,h'⟩)
    omega
  have ht := scaled_budget hn (by omega : 25 ≤ b-5) (by omega)
  rw [Nat.cast_sub (by omega : 5 ≤ b),Nat.cast_ofNat] at ht
  exact (Nat.cast_le.mpr hl).trans ht

#print axioms scaled_series
#print axioms scaled_budget
#print axioms scaled_low
end Erdos272.Nonstarred.Cutoff820.AllOrders
