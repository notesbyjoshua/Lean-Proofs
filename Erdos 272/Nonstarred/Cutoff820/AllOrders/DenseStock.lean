import Nonstarred.Cutoff820.CoreThreshold.Savings

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

private theorem binomial_price (s : ℕ) : 2*s.choose 2 + s = s^2 := by
  induction s with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

theorem dense_comparison {n s X : ℕ} (hn : 820 ≤ n)
    (hs : 25*s ≤ 2*n ∨ (1350 ≤ n ∧ 200*s ≤ 17*n))
    (hx : X + s.choose 2 ≤ s*(n-2)) :
    genuineStock n + X + (3*n-5) ≤ n.choose 2+1 := by
  have hx' : 2*X + s^2 ≤ 2*s*n := by
    have he := binomial_price s
    have hh := congrArg (fun t => s*t) (show n-2+2 = n by omega)
    nlinarith only [he,hh,hx]
  have hstock := sharp_stock_bound hn
  have hbase : Real.log (410 : ℝ) ≤ 13/2 := by
    have h : (410 : ℚ) ≤ ∑ i ∈ range 17, (13/2 : ℚ)^i/i.factorial := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 13/2) (by norm_num) 17)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 410),Real.exp_le_exp] at he
    exact he
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog : Real.log ((n : ℝ)/2) ≤ 11/2+(n : ℝ)/820 := by
    rw [show (n : ℝ)/2 = 410*((n : ℝ)/820) by ring,
      Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
    linarith only [hbase,Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/820 by positivity)]
  have hl := mul_le_mul_of_nonneg_left hlog hn0.le
  have hX : 2*(X:ℝ)+(s:ℝ)^2 ≤ 2*s*(n:ℝ) := by exact_mod_cast hx'
  have hle : (genuineStock n : ℝ) + X + 3*n ≤ (n : ℝ)*((n:ℝ)-1)/2 := by
    rcases hs with h|⟨hn',h⟩
    · have h' : 25*(s:ℝ) ≤ 2*n := by exact_mod_cast h
      have hmul := mul_nonneg (sub_nonneg.mpr h')
        (show 0 ≤ 48*(n:ℝ)-25*s by linarith)
      nlinarith only [hmul,hstock,hl,hX,mul_le_mul_of_nonneg_left hnR hn0.le,hnR]
    · have h' : 200*(s:ℝ) ≤ 17*n := by exact_mod_cast h
      have hnr : (1350:ℝ) ≤ n := by exact_mod_cast hn'
      have hmul := mul_nonneg (sub_nonneg.mpr h')
        (show 0 ≤ 383*(n:ℝ)-200*s by linarith)
      nlinarith only [hmul,hstock,hl,hX,mul_le_mul_of_nonneg_left hnr hn0.le,hnr]
  have h₁ : genuineStock n + X + 3*n ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have hcast : (↑(n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    rw [← hcast] at hle
    exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hle
  omega

#print axioms dense_comparison
end Erdos272.Nonstarred.Cutoff820.AllOrders
