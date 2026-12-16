import Nonstarred.OneSidedAssemblyLean.CenterMargins

namespace Erdos272.Nonstarred

open Finset

theorem center_minimum_non_ap_size {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hsize : n.choose 2+2 ≤ F.card) :
    ∃ A₀ ∈ crookedMembers F, A₀.card ≤ centerShortAvoider n ∧
      ∀ A ∈ crookedMembers F, A₀.card ≤ A.card := by
  classical
  let S := crookedMembers F
  let v := centerShortAvoider n
  let u := n/200
  let e := tailExceptions (Real.log n)
  let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hd := center_density_uniform hn hF hsize
  obtain ⟨hv,_,_,_,_,hgap,_,_⟩ := center_uniform_bootstrap_margins hn
  have hu : 0 ≤ ((u : ℕ) : ℝ) := by positivity
  have he : 0 ≤ e := by
    have hl := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))
    unfold e tailExceptions
    positivity
  have hratio : 0 ≤ ((u : ℝ)+e)/N := by positivity
  have hgap' : centerLargeLoss n v < 8873/100000 := by linarith only [hgap,hratio]
  have hcount := center_large_member_bound (t := v) (by omega : 1 < n) hv hF
  have heq : centerLargeLoss n v*N^2 = 10*N^3/(v : ℝ)^3+(86/5)*N^2/v := by
    unfold centerLargeLoss
    dsimp [N]
    ring
  have hlarge : ((largeMembers S v).card : ℝ) < S.card := by
    have hp := mul_lt_mul_of_pos_right hgap' (sq_pos_of_pos hN)
    exact (show ((largeMembers S v).card : ℝ) ≤ centerLargeLoss n v*N^2 by rwa [heq]).trans_lt
      (hp.trans_le hd)
  have hs : ∃ A ∈ S, A.card ≤ v := by
    by_contra! h
    have hsub : S ⊆ largeMembers S v := fun A hA => mem_filter.mpr ⟨hA,h A hA⟩
    exact (not_le_of_gt hlarge) (by exact_mod_cast card_le_card hsub)
  obtain ⟨A,hA,ht⟩ := hs
  obtain ⟨A₀,hA₀,hmin⟩ := exists_min_image S Finset.card ⟨A,hA⟩
  exact ⟨A₀,hA₀,(hmin A hA).trans ht,hmin⟩

theorem exact_tail_from_short_family_bound (n : ℕ) (hn : 1220000 ≤ n)
    (hshort : ∀ F : Finset (Finset ℕ), Admissible n F → n.choose 2+2 ≤ F.card →
      (∀ c ∈ Icc 1 n, ∃ B ∈ F, c ∉ B ∧ B.card ≤ centerShortAvoider n) →
      ∀ A₀ ∈ crookedMembers F,
        (∀ A ∈ crookedMembers F, A₀.card ≤ A.card) →
        centerMinimumSize n < (A₀.card : ℝ) →
        A₀.card ≤ centerShortAvoider n →
        (((crookedMembers F).filter fun A => A.card ≤ centerShortFamily n).card : ℝ)
          ≤ centerShortBudget n A₀.card) :
    ExactValue n (n.choose 2+1) := by
  apply exact_tail_from_short_count n hn
  intro F hF hsize havoiders hmin
  obtain ⟨A₀,hA₀,hv,hAmin⟩ := center_minimum_non_ap_size hn hF hsize
  exact (hshort F hF hsize havoiders A₀ hA₀ hAmin (hmin A₀ hA₀) hv).trans
    (center_short_budget_margin hn (hmin A₀ hA₀).le hv)

#print axioms exact_tail_from_short_family_bound

end Erdos272.Nonstarred
