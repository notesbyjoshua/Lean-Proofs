import Nonstarred.MixedAvoiderLean.FamilyCover
import Nonstarred.MixedAvoiderLean.StepTwo
import Nonstarred.RefinedCountingLean.StraddlingParity

namespace Erdos272.Nonstarred

open Finset

private theorem odd_reciprocal_sum (m : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Icc 1 m, (1 : ℝ)/(2*(j : ℝ)+1)^2) ≤ 17/72-1/(4*((m : ℝ)+1)) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hI : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    rw [hI,sum_insert (by simp)]
    push_cast
    let t : ℝ := (m : ℝ)+1
    have ht : 0 < t := by positivity
    have hprod : 0 < 4*t*(t+1) := by positivity
    have h := one_div_le_one_div_of_le hprod
      (show 4*t*(t+1) ≤ (2*t+1)^2 by nlinarith)
    have he : 1/(4*t*(t+1)) = 1/(4*t)-1/(4*(t+1)) := by
      field_simp
      ring
    rw [he] at h
    dsimp [t] at h
    linarith only [h,ih]

private def oddHigherSteps (n : ℕ) : Finset ℕ :=
  (Icc 3 n).filter fun d => d % 2 = 1

private theorem odd_higher_steps_sum (n : ℕ) :
    (∑ d ∈ oddHigherSteps n, (1 : ℝ)/(d : ℝ)^2) ≤ 17/72 := by
  by_cases hn : 1 ≤ n
  · let f := fun j : ℕ => 2*j+1
    have hsub : oddHigherSteps n ⊆ (Icc 1 n).image f := by
      intro d hd
      obtain ⟨hd,ho⟩ := mem_filter.mp hd
      obtain ⟨hl,hu⟩ := mem_Icc.mp hd
      exact mem_image.mpr ⟨d/2,mem_Icc.mpr ⟨by omega,by omega⟩,by dsimp [f]; omega⟩
    have h : (∑ d ∈ oddHigherSteps n, (1 : ℝ)/(d : ℝ)^2) ≤
        ∑ d ∈ (Icc 1 n).image f, (1 : ℝ)/(d : ℝ)^2 := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    rw [sum_image (by intro a _ b _ he; dsimp [f] at he; omega)] at h
    simp only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
    have h₁ := odd_reciprocal_sum n hn
    linarith only [h,h₁,show 0 ≤ (1 : ℝ)/(4*((n : ℝ)+1)) by positivity]
  · have hn' : n = 0 := by omega
    norm_num [hn',oddHigherSteps]

private noncomputable def oddHigherAPs (n : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (oddHigherSteps n).biUnion fun d => F.filter fun A => APWithStep A d

private theorem odd_higher_ap_count {n : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F) :
    ((oddHigherAPs n F).card : ℝ) ≤
      (17/288)*(n : ℝ)^2+n*(1+Real.log n)+n := by
  classical
  let K := oddHigherSteps n
  let S := fun d => F.filter fun A => APWithStep A d
  have hsub : K ⊆ Icc 1 n := by
    intro d hd
    have h := mem_Icc.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨by omega,h.2⟩
  have hc : (((K.biUnion S).card : ℕ) : ℝ) ≤ ∑ d ∈ K, ((S d).card : ℝ) := by
    exact_mod_cast (show (K.biUnion S).card ≤ _ from card_biUnion_le)
  have hb : (∑ d ∈ K, ((S d).card : ℝ)) ≤
      ∑ d ∈ K, ((n : ℝ)^2/4*(1/(d : ℝ)^2)+n/d+1) := by
    apply sum_le_sum
    intro d hd
    have h := fixed_step_ap_count_real hF (S := S d) (filter_subset _ _)
      (mem_Icc.mp (hsub hd)).1 (fun _ hA => (mem_filter.mp hA).2)
    convert h using 1
    ring
  have hr := rooted_window_span_bound K (fun d => (n : ℝ)/d)
    (fun _ h => hsub h) (fun _ _ => le_rfl)
  have hk : (K.card : ℝ) ≤ n := by
    exact_mod_cast (show K.card ≤ n by
      have h := card_le_card hsub
      simpa [Nat.card_Icc] using h)
  have hs := mul_le_mul_of_nonneg_left (odd_higher_steps_sum n)
    (show 0 ≤ (n : ℝ)^2/4 by positivity)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hb
  change ((K.biUnion S).card : ℝ) ≤ _
  linarith only [hc,hb,hr,hk,hs]

private theorem rooted_step_two_witness_blocks_even {n c d : ℕ} {F : Finset (Finset ℕ)}
    {A B : Finset ℕ} (hF : Admissible n F) (hA : A ∈ F) (hB : B ∈ F)
    (hcA : c ∈ A) (hcB : c ∉ B) (hAP : APWithStep A d) (hd : d % 2 = 0)
    (hparity : ∀ x ∈ B, x % 2 ≠ c % 2) : False := by
  have hne : A ≠ B := fun he => hcB (he ▸ hcA)
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
    (nonemptyAP_ne_empty (hF.1.1.2 A hA B hB hne))
  obtain ⟨r,hr⟩ := ap_step_in_one_residue hAP
  have hx' := hr x (mem_inter.mp hx).1
  have hc' := hr c hcA
  obtain ⟨k,hk⟩ : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd
  have hmod (y : ℕ) : y % d % 2 = y % 2 := by
    rw [hk, Nat.mod_mul_right_mod]
  exact hparity x (mem_inter.mp hx).2 (by rw [← hmod x,← hmod c,hx',hc'])

set_option maxHeartbeats 900000 in
theorem refined_straddling_step_two_from_actual_families {n c : ℕ}
    {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card) (hB : B ∈ apAvoiders F c)
    (hsteps : ∀ A ∈ apAvoiders F c, APWithStep A 2)
    (hstraddle : ∀ A ∈ apAvoiders F c, (∃ x ∈ A, x < c) ∧ ∃ y ∈ A, c < y)
    (hE : ∃ E : Finset (Finset ℕ), (E.card : ℝ) ≤ n*tailExceptions (Real.log n) ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c)
    (hcrooked : ((nonAPAvoiders F c).card : ℝ) ≤ 105*n) : False := by
  classical
  let V := oddHigherAPs n F
  have hBF := (mem_filter.mp (mem_filter.mp hB).1).1
  have hBc := (mem_filter.mp (mem_filter.mp hB).1).2
  obtain ⟨hleft,hright⟩ := hstraddle B hB
  have hpar := straddling_step_two_opposite_parity (hsteps B hB) hBc hleft hright
  have hV : higherAPs n F ⊆ apAvoiders F c ∪ V := by
    intro A hA
    obtain ⟨d,hd,hA⟩ := mem_biUnion.mp hA
    obtain ⟨hAF,hAP⟩ := mem_filter.mp hA
    by_cases hcA : c ∈ A
    · have ho : d % 2 = 1 := by
        by_contra h
        exact rooted_step_two_witness_blocks_even hF hAF hBF hcA hBc hAP (by omega) hpar
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hd).1; omega,(mem_Icc.mp hd).2⟩,ho⟩,hA⟩)
    · obtain ⟨a,k,hk,hr⟩ := hAP
      exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨hAF,hcA⟩,⟨a,d,k,by have := (mem_Icc.mp hd).1; omega,hk,hr⟩⟩)
  have hh : ((higherAPs n F).card : ℝ) ≤ (apAvoiders F c).card+V.card :=
    by exact_mod_cast ((card_le_card hV).trans (card_union_le _ _))
  have hp : ((pairMembers F).card : ℝ) ≤ n :=
    by exact_mod_cast (pair_member_count (by omega) hF)
  have hcover : (F.card : ℝ) ≤ (nonAPAvoiders F c).card +
      (rootedMembers (crookedMembers F) c).card + (rootedCells n c F 1).card +
        (pairMembers F).card+(higherAPs n F).card := by
    exact_mod_cast (actual_straddling_family_cover hF hstraddle)
  have hu := actual_unit_straddling_residue_count hF hc (by decide : 0 < (2 : ℕ))
    (hsteps B hB) hBc hE hcover (q := 3/8) (by norm_num) (by norm_num)
  have hv : (V.card : ℝ) ≤ _ := odd_higher_ap_count hF
  have ha := actual_step_two_avoider_count (by omega) hF hsteps
  have ht : (F.card : ℝ) ≤ (143/288)*(n : ℝ)^2+n*(114+(1+Real.log n)+tailExceptions (Real.log n)) := by
    nlinarith only [hu,hv,ha,hh,hp,hcrooked]
  have hn' : 1220000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsize' : (n : ℝ)^2/2-n/2 ≤ F.card := by
    have h : (n.choose 2 : ℝ) ≤ F.card := by
      exact_mod_cast (show n.choose 2 ≤ F.card by omega)
    rw [Nat.cast_choose_two] at h
    linarith only [h]
  let x := Real.log (n : ℝ)
  have hx : 0 ≤ x := Real.log_nonneg (by linarith)
  have he : 1+x+tailExceptions x ≤ (200+tailExceptions x+4*(1+x)+36*(1+x)^2+1/2)/10 := by
    unfold tailExceptions
    nlinarith only [hx,sq_nonneg x]
  have hf : 114+1/2+1+x+tailExceptions x < (n : ℝ)/288 := by
    linarith only [he,(refined_uniform_budgets hn').1,hn']
  have hm := mul_lt_mul_of_pos_left hf (show 0 < (n : ℝ) by linarith)
  dsimp [x] at hm
  nlinarith only [ht,hsize',hm]

theorem refined_straddling_or_no_ap_avoider_budget {n c : ℕ}
    {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card)
    (hstraddle : ∀ A ∈ apAvoiders F c, (∃ x ∈ A, x < c) ∧ ∃ y ∈ A, c < y)
    (hE : ∀ B ∈ apAvoiders F c, ∃ E : Finset (Finset ℕ),
      (E.card : ℝ) ≤ n*tailExceptions (Real.log n) ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c)
    (hcrooked : ((nonAPAvoiders F c).card : ℝ) ≤ 105*n) :
    ((F.filter fun A => c ∉ A).card : ℝ) ≤ n*tailAvoiderRatio n (Real.log n) := by
  classical
  by_cases hempty : apAvoiders F c = ∅
  · exact actual_mixed_avoidance_no_ap hn hempty hcrooked
  exfalso
  by_cases hsteps : ∀ B ∈ apAvoiders F c, APWithStep B 2
  · obtain ⟨B,hB⟩ := nonempty_iff_ne_empty.mpr hempty
    exact refined_straddling_step_two_from_actual_families hn hF hc hsize hB hsteps
      hstraddle (hE B hB) hcrooked
  · push_neg at hsteps
    obtain ⟨B,hB,hnot⟩ := hsteps
    obtain ⟨_,hBc⟩ := mem_filter.mp (mem_filter.mp hB).1
    obtain ⟨a,d,k,hd,hk,hr⟩ := (mem_filter.mp hB).2
    have hAP : APWithStep B d := ⟨a,k,hk,hr⟩
    have hd₁ : d ≠ 1 := by
      rintro rfl
      obtain ⟨⟨x,hx,hxc⟩,y,hy,hcy⟩ := hstraddle B hB
      exact hBc (ap_step_one_convex hAP hx hy hxc hcy)
    have hd₂ : d ≠ 2 := fun he => hnot (he ▸ hAP)
    exact refined_step_at_least_three_from_actual_families hn hF hc hsize (by omega)
      hAP hBc hstraddle (hE B hB) hcrooked

#print axioms refined_straddling_or_no_ap_avoider_budget
#print axioms refined_straddling_step_two_from_actual_families

end Erdos272.Nonstarred
