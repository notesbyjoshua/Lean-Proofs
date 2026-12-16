import Nonstarred.MixedAvoiderLean.OneSided
import Nonstarred.MixedAvoiderLean.Weights

namespace Erdos272.Nonstarred

open Finset

theorem actual_step_two_avoider_count {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1 ≤ n) (hF : Admissible n F)
    (hstep : ∀ A ∈ apAvoiders F c, APWithStep A 2) :
    ((apAvoiders F c).card : ℝ) ≤ (n : ℝ)^2/16+2*n := by
  classical
  have hsub : apAvoiders F c ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have h := fixed_step_ap_count_real hF hsub (by decide : 0 < (2 : ℕ)) hstep
  norm_num at h
  linarith only [h,(show 1 ≤ (n : ℝ) by exact_mod_cast hn)]

theorem refined_step_two_from_class_counts {n c : ℕ} {F : Finset (Finset ℕ)}
    {K : Finset ℕ} {T U classes : ℕ → ℝ} {exceptional pairs : ℝ}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hsize : n.choose 2+2 ≤ F.card)
    (hstep : ∀ A ∈ apAvoiders F c, APWithStep A 2)
    (hcover : (F.card : ℝ) ≤ (nonAPAvoiders F c).card+exceptional+pairs+
      (apAvoiders F c).card+∑ d ∈ K, classes d)
    (hcrooked : ((nonAPAvoiders F c).card : ℝ) ≤ 105*n)
    (hE : exceptional ≤ n*tailExceptions (Real.log n)) (hpair : pairs ≤ n)
    (hsub : K ⊆ Icc 1 n) (h₂ : 2 ∉ K)
    (hTU : ∀ d ∈ K, 0 ≤ T d ∧ 0 ≤ U d ∧ T d+U d ≤ n)
    (hclass : ∀ d ∈ K, classes d ≤
      ((T d)^2/4+(T d*U d+(U d)^2/2)/mixedAlpha)/(d : ℝ)^2+
        (2+24*(1+Real.log n))*n/(d : ℝ)) : False := by
  have hn' : 1220000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsize' : (n : ℝ)^2/2-n/2 ≤ F.card := by
    have h : (n.choose 2 : ℝ) ≤ F.card := by
      exact_mod_cast (show n.choose 2 ≤ F.card by omega)
    rw [Nat.cast_choose_two] at h
    linarith only [h]
  have hsum := rooted_window_span_bound K (fun d => (n : ℝ)/d) (fun _ h => hsub h)
    (fun _ _ => le_rfl)
  have he : ∀ d ∈ K, (n : ℝ)/d = n*(1/(d : ℝ)) := by
    intro d _
    ring
  rw [sum_congr rfl he,← mul_sum] at hsum
  have hharm := le_of_mul_le_mul_left hsum (show 0 < (n : ℝ) by linarith only [hn'])
  refine refined_straddling_step_two_from_budgets hn' hsize' mixed_alpha_pos
    mixed_alpha_le_five_thirds hcover hcrooked hE hpair
    (actual_step_two_avoider_count (by omega) hF hstep) ?_ hclass
    (mixed_finite_weights_without_two h₂) hharm
  intro d hd
  exact ⟨(mem_Icc.mp (hsub hd)).1,hTU d hd⟩

#print axioms actual_step_two_avoider_count
#print axioms refined_step_two_from_class_counts

end Erdos272.Nonstarred
