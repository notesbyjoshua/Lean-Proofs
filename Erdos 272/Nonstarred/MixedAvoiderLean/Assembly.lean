import Nonstarred.MixedAvoiderLean.OutsidePairs

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem refined_straddling_at_least_three_from_budgets
    {n family T U a b k crooked exceptional pairs unitRoot outside higher : ℝ}
    (hn : 1220000 ≤ n) (hsize : n^2/2-n/2 ≤ family)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hTU : T+U ≤ n) (hk : 3 ≤ k)
    (hb : 0 ≤ b) (hbU : b ≤ U) (ha' : a ≤ T/k+2) (hb' : b ≤ U/k+2)
    (hcover : family ≤ crooked+exceptional+pairs+unitRoot+outside+higher)
    (hcrooked : crooked ≤ 105*n) (hE : exceptional ≤ n*tailExceptions (Real.log n))
    (hpair : pairs ≤ n) (hunit : unitRoot ≤ T^2/4+n)
    (houtside : outside ≤ a*U+b*T-a*b+b*U-b^2/2)
    (hhigher : higher ≤ n^2/6+n*(1+Real.log n)+n) : False := by
  have hres := outside_hitting_pair_residue_error hT hU hb hbU (show 1 ≤ k by linarith) ha' hb'
  have hlead := straddling_step_at_least_three hT hU hTU hk (α := 5/3) le_rfl
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hmul := mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ Real.log n by exact hlog)
  have hquad := mul_nonneg (show 0 ≤ n by linarith) (sq_nonneg (1+Real.log n))
  have hcmp := mul_le_mul_of_nonneg_right (show (4/9 : ℝ) ≤ 1/2-1/80 by norm_num) (sq_nonneg n)
  apply straddling_excluded_from_count hn hsize
  nlinarith only [hres,hlead,hcover,hcrooked,hE,hpair,hunit,houtside,hhigher,hTU,hT,hmul,hquad,hcmp,hn]

theorem refined_straddling_step_two_from_budgets
    {n family crooked exceptional pairs avoidAP α : ℝ} {K : Finset ℕ}
    {T U classes : ℕ → ℝ}
    (hn : 1220000 ≤ n) (hsize : n^2/2-n/2 ≤ family)
    (hα : 0 < α) (ha : α ≤ 5/3)
    (hcover : family ≤ crooked+exceptional+pairs+avoidAP+∑ d ∈ K, classes d)
    (hcrooked : crooked ≤ 105*n) (hE : exceptional ≤ n*tailExceptions (Real.log n))
    (hpair : pairs ≤ n) (hAP : avoidAP ≤ n^2/16+2*n)
    (hK : ∀ d ∈ K, 0 < d ∧ 0 ≤ T d ∧ 0 ≤ U d ∧ T d+U d ≤ n)
    (hclass : ∀ d ∈ K, classes d ≤
      ((T d)^2/4+(T d*U d+(U d)^2/2)/α)/(d : ℝ)^2 +
        (2+24*(1+Real.log n))*n/(d : ℝ))
    (hweights : (∑ d ∈ K, 1/(α*(d : ℝ)^2)) ≤ 1-1/(4*α))
    (hharm : (∑ d ∈ K, 1/(d : ℝ)) ≤ 1+Real.log n) : False := by
  let H := 1+Real.log n
  have hH : 1 ≤ H := by dsimp [H]; linarith [Real.log_nonneg (show 1 ≤ n by linarith)]
  have hpoint : ∀ d ∈ K, classes d ≤ n^2/2*(1/(α*(d : ℝ)^2)) +
      ((2+24*H)*n)*(1/(d : ℝ)) := by
    intro d hd
    obtain ⟨hd,T₀,U₀,hTU⟩ := hK d hd
    have h := div_le_div_of_nonneg_right
      (straddling_only_step_two T₀ U₀ hTU hα ha) (sq_nonneg (d : ℝ))
    have he : n^2/(2*α)/(d : ℝ)^2 = n^2/2*(1/(α*(d : ℝ)^2)) := by ring
    rw [he] at h
    have he' : (2+24*H)*n/(d : ℝ) = ((2+24*H)*n)*(1/(d : ℝ)) := by ring
    linarith only [h,hclass d ‹d ∈ K›,he']
  have hs := sum_le_sum hpoint
  simp only [sum_add_distrib,← mul_sum] at hs
  have hH' : 0 ≤ (2+24*H)*n := mul_nonneg (by linarith) (by linarith)
  have hh := mul_le_mul_of_nonneg_left hharm hH'
  have hw := mul_le_mul_of_nonneg_left hweights (show 0 ≤ n^2/2 by positivity)
  have hc := straddling_step_two_leading_deficit hα ha (n := n)
  have he : n^2/2*(1-1/(4*α))+n^2/16 = (1/2-1/(8*α)+1/16)*n^2 := by ring
  change _ ≤ (2+24*H)*n*H at hh
  have hm := mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ H by linarith)
  have hq := mul_nonneg (show 0 ≤ n by linarith) (sq_nonneg H)
  apply straddling_excluded_from_count hn hsize
  change family ≤ (1/2-1/80)*n^2+n*(200+tailExceptions (Real.log n)+4*H+36*H^2)
  have hs' := hs.trans (add_le_add hw hh)
  have hlead : n^2/2*(1-1/(4*α))+n^2/16 ≤ (1/2-1/80)*n^2 := he.trans_le hc
  have htotal := add_le_add hs' hAP
  have hbound : (∑ d ∈ K, classes d)+avoidAP ≤
      (1/2-1/80)*n^2+(2+24*H)*n*H+2*n := by
    calc
      _ ≤ _ := htotal
      _ = (n^2/2*(1-1/(4*α))+n^2/16)+(2+24*H)*n*H+2*n := by ring
      _ ≤ _ := add_le_add_right (add_le_add_right hlead _) _
  calc
    family ≤ (crooked+exceptional+pairs)+((∑ d ∈ K, classes d)+avoidAP) := by
      linarith only [hcover]
    _ ≤ (105*n + n*tailExceptions (Real.log n)+n) +
        ((1/2-1/80)*n^2+(2+24*H)*n*H+2*n) :=
      add_le_add (add_le_add (add_le_add hcrooked hE) hpair) hbound
    _ = (1/2-1/80)*n^2+n*(108+tailExceptions (Real.log n)+2*H+24*H^2) := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (by nlinarith only [hH,sq_nonneg H]) (show 0 ≤ n by linarith)) _

theorem mixed_avoidance_no_ap_budget {n crooked : ℝ} (hn : 1220000 ≤ n)
    (hcrooked : crooked ≤ 105*n) :
    crooked ≤ n*tailAvoiderRatio n (Real.log n) := by
  have hn₀ : 0 < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have he : 0 ≤ tailExceptions (Real.log n) := by unfold tailExceptions; positivity
  have hm : 0 ≤ tailMixedError (Real.log n) := by unfold tailMixedError; positivity
  have hR : (105 : ℝ) ≤ tailAvoiderRatio n (Real.log n) := by
    unfold tailAvoiderRatio
    have hq : 0 ≤ (3104/1000 : ℝ)*(1+1/n)+12/n := by positivity
    linarith
  exact hcrooked.trans (by simpa only [mul_comm n 105] using mul_le_mul_of_nonneg_left hR hn₀.le)

#print axioms refined_straddling_at_least_three_from_budgets
#print axioms refined_straddling_step_two_from_budgets
#print axioms mixed_avoidance_no_ap_budget

end Erdos272.Nonstarred
