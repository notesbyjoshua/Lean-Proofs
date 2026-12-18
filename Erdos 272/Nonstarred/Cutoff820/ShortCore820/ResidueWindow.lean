import Nonstarred.Cutoff820.ShortCore820.ScalarCounting
import Nonstarred.Cutoff820.CrossContactGeometry.ResidueStock

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem reciprocal_tail_bound {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Icc 2 n, (k : ℝ)⁻¹) ≤ 1/2 + Real.log ((n : ℝ)/2) := by
  have hi : Icc 2 n = insert 2 (Ico 3 (n+1)) := by
    ext k
    simp only [mem_Icc,mem_insert,mem_Ico]
    omega
  rw [hi,sum_insert (by simp)]
  have hrec : (∑ d ∈ Ico 3 (n+1), (d : ℝ)⁻¹) ≤ Real.log ((n : ℝ)/2) := by
    calc
      (∑ d ∈ Ico 3 (n+1), (d : ℝ)⁻¹) =
          ∑ d ∈ Ico 3 (n+1), (↑(d+1)-1 : ℝ)⁻¹ := by
            simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      _ ≤ ∫ x in (3 : ℝ)..↑(n+1), (x-1)⁻¹ := by
        exact AntitoneOn.sum_le_integral_Ico (by exact_mod_cast (show 3 ≤ n+1 by omega))
          (sub_inv_antitoneOn_Icc_right (by norm_num))
      _ = ∫ x in (2 : ℝ)..n, x⁻¹ := by
        convert intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹) 1
        · norm_num
        · simp
      _ = Real.log ((n : ℝ)/2) := by
        rw [integral_inv]
        · simp [Set.uIcc_of_le (show (2 : ℝ) ≤ n by exact_mod_cast hn)]
  linarith

theorem reduced_exception_log_bound {n : ℕ} (hn : 2 ≤ n) :
    (reducedExceptionBound n : ℝ) ≤ (27/10+2*Real.log ((n : ℝ)/2))*n := by
  have hterm k (hk : k ∈ Icc 2 n) :
      (((n-1)/k : ℕ) : ℝ) ≤ n*((k : ℝ)⁻¹) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hk).1)
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hkpos).mpr
    exact_mod_cast (Nat.div_mul_le_self (n-1) k).trans (Nat.sub_le _ _)
  have hsum := sum_le_sum (s := Icc 2 n) hterm
  rw [← mul_sum] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left (reciprocal_tail_bound hn)
    (show (0 : ℝ) ≤ n by positivity))
  have hp : (((17*(n-1)/10 : ℕ)) : ℝ) ≤ 17*(n : ℝ)/10 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
    exact_mod_cast (Nat.div_mul_le_self (17*(n-1)) 10).trans
      (Nat.mul_le_mul_left 17 (Nat.sub_le _ _))
  unfold reducedExceptionBound
  push_cast
  nlinarith only [hsum',hp]

private theorem log_half_linear {n : ℕ} (hn : 820 ≤ n) :
    Real.log ((n : ℝ)/2) ≤ 51/10+(n : ℝ)/820 := by
  have h : (410 : ℚ) ≤ ∑ i ∈ range 27, (61/10 : ℚ)^i/i.factorial := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 61/10) (by norm_num) 27)
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 410),Real.exp_le_exp] at he
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show (n : ℝ)/2=410*((n : ℝ)/820) by ring,
    Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
  linarith only [he,Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/820 by positivity)]

private theorem step_three_stock_lower {n : ℕ} (hn : 820 ≤ n) :
    (n : ℝ)^2/36 ≤ (((((n-1)/3+2)^2/4-3 : ℕ)) : ℝ) := by
  let q := (n-1)/3+2
  have hq : n+3 ≤ 3*q := by dsimp [q]; omega
  have hdiv : q^2 ≤ 4*(q^2/4)+3 := by omega
  have hq₁ : 0 ≤ (q : ℝ) := by positivity
  have hn₁ : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hqr : (n : ℝ)+3 ≤ 3*q := by exact_mod_cast hq
  have hds : (q : ℝ)^2 ≤ 4*((q^2/4 : ℕ) : ℝ)+3 := by exact_mod_cast hdiv
  have hs := mul_nonneg (show 0 ≤ 3*(q : ℝ)-n-3 by linarith) (show 0 ≤ 3*(q : ℝ)+n+3 by linarith)
  have hsub : 3 ≤ q^2/4 := by
    have hqq : 4 ≤ q := by omega
    have hprod : 4^2 ≤ q^2 := Nat.pow_le_pow_left hqq 2
    omega
  change (n : ℝ)^2/36 ≤ ((q^2/4-3 : ℕ) : ℝ)
  rw [Nat.cast_sub hsub]
  push_cast
  nlinarith only [hs,hds,hn₁]

private theorem omitter_cap_le_twenty_first {n : ℕ} (hn : 820 ≤ n) :
    (sqrtOmitterCap n : ℝ) ≤ (n : ℝ)/21 := by
  let b := sqrtOmitterCap n
  have hb : b^2 ≤ 729*n/400 := Nat.sqrt_le' (729*n/400)
  have hb' := (Nat.le_div_iff_mul_le (by decide : 0 < 400)).mp hb
  have hbr : (b : ℝ)^2*400 ≤ 729*(n : ℝ) := by exact_mod_cast hb'
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have h := mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (n : ℝ)-820 by linarith)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [h,hbr,hnR]

theorem rooted_pair_scalar_with_step_three_loss {n : ℕ} (hn : 820 ≤ n) :
    rootedPairScalar n ≤ n.choose 2+1+(((n-1)/3+2)^2/4-3) := by
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := mul_le_mul_of_nonneg_right (log_half_linear hn) (show (0 : ℝ) ≤ n by positivity)
  have hE := reduced_exception_log_bound (show 2 ≤ n by omega)
  have hg := genuine_stock_log_bound (show 3 ≤ n by omega)
  have hs := step_three_stock_lower hn
  have hk := omitter_cap_le_twenty_first hn
  have hkn := mul_le_mul_of_nonneg_right hk (show (0 : ℝ) ≤ n by positivity)
  have hquad := mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (n : ℝ)-820 by linarith)
  have hd : 2 ∣ n*(n-1) := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (n-1)%2=0)) _
  have he : 2*n.choose 2 = n*(n-1) := by
    rw [Nat.choose_two_right]
    calc
      2*(n*(n-1)/2) = (n*(n-1)/2)*2 := by omega
      _ = n*(n-1) := Nat.div_mul_cancel hd
  have heR : (2 : ℝ)*n.choose 2 = (n : ℝ)*((n : ℝ)-1) := by
    have hcast := congrArg (fun k : ℕ => (k : ℝ)) he
    simpa [Nat.cast_sub (show 1 ≤ n by omega)] using hcast
  have hp : (n.choose 2 : ℝ) = (n : ℝ)*((n : ℝ)-1)/2 := by linarith [heR]
  apply (Nat.cast_le (α := ℝ)).mp
  unfold rootedPairScalar
  push_cast
  rw [hp]
  nlinarith only [hlog,hE,hg,hs,hk,hkn,hquad,hnR]

/-- Missing every common residue modulo three excludes the singleton
short-core case without a position or span assumption on the omitter. -/
theorem singleton_short_core_uncovered_mod_three_window {n c : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ} (hn : 820 ≤ n) (hn' : n < 1350)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card ≤ 3) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hpair : ∀ A ∈ F, A.card = 2 → c ∈ A)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 400*B.card^2 ≤ 729*n)
    (hmiss : ∀ r < 3, ∃ D ∈ F, ∀ x ∈ D, x % 3 ≠ r) :
    F.card ≤ n.choose 2+1 := by
  let L := ((n-1)/3+2)^2/4-3
  have hstock S (hSF : S ⊆ F) (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) :
      S.card+L ≤ genuineStock n := by
    simpa only [sum_singleton,L] using genuine_stock_saves_uncovered_steps
      (D := {3}) hF hSF hS (singleton_subset_iff.mpr (mem_Icc.mpr ⟨by decide,by omega⟩))
      (fun d hd => by simpa only [mem_singleton.mp hd] using hmiss)
  have h := singleton_short_core_rooted_pairs_count_with_loss hn' hF hc hWF hW hcW
    hshort hpair hBF hcB hB hstock
  exact Nat.le_of_add_le_add_right (h.trans (rooted_pair_scalar_with_step_three_loss hn))

#print axioms rooted_pair_scalar_with_step_three_loss
#print axioms singleton_short_core_uncovered_mod_three_window

end Erdos272.Nonstarred.Cutoff820
