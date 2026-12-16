import Nonstarred.NearStarLean.RefinedTail
import Nonstarred.RefinedTailLean.Uniform
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem avoider_card_lt_ground {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hB : B ∈ F) (hBc : c ∉ B) :
    B.card < n := by
  have hs : B ⊆ noncentralGround n c := fun x hx =>
    mem_erase.mpr ⟨fun he => hBc (he ▸ hx), mem_Icc.mpr (hF.1.1.1 B hB x hx)⟩
  have hk := card_le_card hs
  rw [noncentralGround,card_erase_of_mem hc,Nat.card_Icc] at hk
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hc
  omega

theorem refined_deficit_at_controlled_center {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card)
    (havoid : ((F.filter fun B => c ∉ B).card : ℝ) ≤
      (n : ℝ)*tailAvoiderRatio n (Real.log n))
    (energy span AP crooked : ℝ)
    (hwindow : ((rootedMembers F c).card : ℝ)+(53/1000 : ℝ)*energy ≤
      (n.choose 2 : ℝ)+(354/100 : ℝ)*n*(1+Real.log n)+n)
    (hspan : span ≤ (n : ℝ)*(1+Real.log n))
    (hAP : AP ≤ energy/4+span)
    (hhit : ∀ B ∈ F, c ∉ B →
      crooked+((n-1-B.card).choose 2 : ℝ) ≤ ((n-1 : ℕ).choose 2 : ℝ) +
        (n : ℝ)*tailExceptions (Real.log n))
    (hroot : ((rootedMembers F c).card : ℝ) ≤ (n : ℝ)-1+AP+crooked) :
    ∀ B ∈ F, c ∉ B → B.card < n ∧
      ((n-1-B.card).choose 2 : ℝ) ≤ (4464/100000 : ℝ)*(n : ℝ)^2 := by
  intro B hB hBc
  refine ⟨avoider_card_lt_ground hF hc hB hBc,?_⟩
  have hdef := refined_deficit_from_rooted_estimates (B := B) (by omega) hsize
    (1+Real.log n) (tailExceptions (Real.log n)) energy span AP crooked
    hwindow hspan hAP (hhit B hB hBc) hroot
  exact refined_deficit_from_normalized_budget havoid
    (refined_uniform_budgets (by exact_mod_cast hn)).2 hdef

theorem rooted_window_span_bound {n : ℕ} (K : Finset ℕ) (T : ℕ → ℝ)
    (hK : K ⊆ Icc 1 n) (hT : ∀ d ∈ K, T d ≤ (n : ℝ)/d) :
    (∑ d ∈ K, T d) ≤ (n : ℝ)*(1+Real.log n) := by
  calc
    _ ≤ ∑ d ∈ K, (n : ℝ)/d := sum_le_sum hT
    _ ≤ ∑ d ∈ Icc 1 n, (n : ℝ)/d :=
      sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => by positivity)
    _ = (n : ℝ)*(harmonic n : ℝ) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (Nat.cast_nonneg n)

theorem rooted_window_loss_from_slots {ι : Type*} {n c : ℕ} {F : Finset (Finset ℕ)}
    (K : Finset ι) (T W : ι → ℝ) (hK : K.card ≤ n)
    (hspan : (∑ d ∈ K, T d) ≤ (n : ℝ)*(1+Real.log n))
    (hroot : ((rootedMembers F c).card : ℝ)+(∑ d ∈ K, W d) ≤
      (n.choose 2 : ℝ)+∑ d ∈ K, ((T d)^2/4+T d))
    (hW : ∀ d ∈ K, (303/1000 : ℝ)*(T d)^2-(254/100 : ℝ)*T d-1 ≤ W d) :
    ((rootedMembers F c).card : ℝ)+(53/1000 : ℝ)*(∑ d ∈ K, (T d)^2) ≤
      (n.choose 2 : ℝ)+(354/100 : ℝ)*n*(1+Real.log n)+n := by
  have h := refined_window_loss_sum K T W hroot hW
  have hk : (K.card : ℝ) ≤ n := by exact_mod_cast hK
  nlinarith only [h,hspan,hk]

#print axioms refined_deficit_at_controlled_center
#print axioms rooted_window_loss_from_slots
#print axioms rooted_window_span_bound

end Erdos272.Nonstarred
