import Nonstarred.MixedAvoiderLean.ClassSix
import Nonstarred.RefinedTailLean.Assemble

namespace Erdos272.Nonstarred

open Finset

private theorem log_ratio_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ Icc 1 n, (1+Real.log ((n : ℝ)/d))/(d : ℝ)) ≤
      (1+Real.log n)^2/2+(1+Real.log n)-1/2 := by
  let H := fun d : ℕ => 1+Real.log ((n : ℝ)/d)
  have haux (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
      (∑ d ∈ Icc 1 m, H d/(d : ℝ)) ≤ H 1+(H 1)^2/2-(H m)^2/2 := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hI : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
        ext d
        simp only [mem_Icc,mem_insert]
        omega
      rw [hI,sum_insert (by simp)]
      have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hm1 : 0 < (m : ℝ)+1 := by positivity
      have hstep : 1/((m : ℝ)+1) ≤ H m-H (m+1) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hm' hm1)
        rw [Real.log_div hm'.ne' hm1.ne'] at h
        dsimp [H]
        push_cast
        rw [Real.log_div hn'.ne' hm'.ne',Real.log_div hn'.ne' hm1.ne']
        have he : (m : ℝ)/(m+1)-1 = -(1/(m+1)) := by
          field_simp
          <;> ring
        linarith only [h,he]
      have hpos : 0 ≤ H (m+1) := by
        have h : 1 ≤ (n : ℝ)/((m+1 : ℕ) : ℝ) := by
          apply (le_div_iff₀ (by positivity)).mpr
          simpa only [one_mul] using (show ((m+1 : ℕ) : ℝ) ≤ n by exact_mod_cast hmn)
        dsimp [H]
        linarith only [Real.log_nonneg h]
      have hd := mul_le_mul_of_nonneg_left hstep hpos
      have hb := ih (by omega)
      have hdiff : H (m+1)*(H m-H (m+1)) ≤ ((H m)^2-(H (m+1))^2)/2 := by
        calc
          _ = ((H m)^2-(H (m+1))^2)/2-(H m-H (m+1))^2/2 := by ring
          _ ≤ _ := sub_le_self _ (by positivity)
      have hterm : H (m+1)/((m+1 : ℕ) : ℝ) ≤ ((H m)^2-(H (m+1))^2)/2 := by
        rw [Nat.cast_add,Nat.cast_one,div_eq_mul_inv]
        exact (show H (m+1)*((m : ℝ)+1)⁻¹ ≤ H (m+1)*(H m-H (m+1)) from
          by simpa only [one_div] using hd).trans hdiff
      linarith only [hterm,hb]
  have h1 : H 1 = 1+Real.log n := by simp [H]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hN : H n = 1 := by simp [H,hn0]
  have h := haux n hn le_rfl
  rw [h1,hN] at h
  convert h using 1 <;> ring

theorem mixed_class_six_rounding_sum {n : ℕ} (hn : 1 ≤ n) (K : Finset ℕ)
    (hK : K ⊆ Icc 1 n) (err : ℕ → ℝ)
    (herr : ∀ d ∈ K, err d ≤ ((n : ℝ)/d)*(3*(harmonic (n/d) : ℝ)+7)) :
    (∑ d ∈ K, err d) ≤ (n : ℝ)*
      (3*((1+Real.log n)^2/2+(1+Real.log n)-1/2)+7*(1+Real.log n)) := by
  let v := fun d : ℕ => (1+Real.log ((n : ℝ)/d))/(d : ℝ)
  have hpoint (d : ℕ) (hd : d ∈ K) :
      err d ≤ (3*n : ℝ)*v d+7*((n : ℝ)/d) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hK hd)
    have hd₀ : 0 < (d : ℝ) := by exact_mod_cast h₁
    have hnd : 0 < n/d := Nat.div_pos h₂ h₁
    have hfloor : ((n/d : ℕ) : ℝ) ≤ (n : ℝ)/d :=
      (le_div_iff₀ hd₀).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
    have hlog := (harmonic_le_one_add_log (n/d)).trans
      (add_le_add_left (Real.log_le_log (by exact_mod_cast hnd) hfloor) _)
    have hp := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*((n : ℝ)/d) by positivity)
    have he := herr d hd
    dsimp [v]
    simp only [div_eq_mul_inv] at he hp ⊢
    linarith only [he,hp]
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hsum
  have hv : (∑ d ∈ K, v d) ≤ _ := (sum_le_sum_of_subset_of_nonneg hK (fun d hd _ => by
    obtain ⟨hd₀,hdn⟩ := mem_Icc.mp hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd₀
    have he : 1 ≤ (n : ℝ)/d := (le_div_iff₀ hd').mpr (by
      simpa only [one_mul] using (show (d : ℝ) ≤ n by exact_mod_cast hdn))
    exact div_nonneg (by linarith only [Real.log_nonneg he]) hd'.le)).trans (log_ratio_sum hn)
  have hs := rooted_window_span_bound K (fun d => (n : ℝ)/d) (fun _ h => hK h) (fun _ _ => le_rfl)
  have ha := mul_le_mul_of_nonneg_left hv (show 0 ≤ (3*n : ℝ) by positivity)
  have hb := mul_le_mul_of_nonneg_left hs (show 0 ≤ (7 : ℝ) by norm_num)
  linarith only [hsum,ha,hb]

#print axioms mixed_class_six_rounding_sum

end Erdos272.Nonstarred
