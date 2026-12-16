import Nonstarred.RefinedSieveLean.RootedBudget
import Nonstarred.RefinedCountingLean.HittingCatalogue

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem refined_deficit_from_packing_and_exceptions {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card)
    (havoid : ((F.filter fun B => c ∉ B).card : ℝ) ≤
      (n : ℝ)*tailAvoiderRatio n (Real.log n))
    (hpack : ((rootedMembers F c).card : ℝ) +
        ∑ d ∈ apSteps n, ((windowPrimitivePairs (rootedLeft n c F d) (rootedRight n c F d)).card : ℝ) ≤
      (n.choose 2 : ℝ)+∑ d ∈ apSteps n, ((rootedExtent n c F d : ℝ)^2/4+rootedExtent n c F d))
    (hE : ∀ B ∈ F, c ∉ B → ∃ E : Finset (Finset ℕ),
      (E.card : ℝ) ≤ (n : ℝ)*tailExceptions (Real.log n) ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c) :
    ∀ B ∈ F, c ∉ B → B.card < n ∧
      ((n-1-B.card).choose 2 : ℝ) ≤ (4464/100000 : ℝ)*(n : ℝ)^2 := by
  let span := ∑ d ∈ apSteps n, (rootedExtent n c F d : ℝ)
  let energy := ∑ d ∈ apSteps n, (rootedExtent n c F d : ℝ)^2
  let AP : ℝ := (rootedAPsAtLeastThree F c).card
  let crooked : ℝ := (rootedMembers (crookedMembers F) c).card
  apply refined_deficit_at_controlled_center hn hF hc hsize havoid energy span AP crooked
    (actual_rooted_window_loss_from_packing hF hc hpack) (actual_rooted_window_span hF hc)
  · have h := actual_rooted_ap_count (c := c) hF
    simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul] at h
    exact h
  · intro B hB hBc
    obtain ⟨E,hEc,hgood⟩ := hE B hB hBc
    have h := actual_rooted_hit_count hF hc hB hBc ⟨E,le_rfl,hgood⟩
    have hx : crooked+((n-1-B.card).choose 2 : ℝ) ≤ ((n-1 : ℕ).choose 2 : ℝ)+E.card := by
      dsimp [crooked]
      exact_mod_cast h
    linarith only [hx,hEc]
  · have h := rooted_members_count_split hF hc
    have hn' : 1 ≤ n := by omega
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub hn']
    dsimp [AP,crooked]
    exact_mod_cast h

#print axioms refined_deficit_from_packing_and_exceptions

end Erdos272.Nonstarred
