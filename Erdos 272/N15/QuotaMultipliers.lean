import N15.RankDeficitEnergy

namespace Erdos272.N15

open scoped BigOperators

/-- A nonnegative combination of necessary quotas is bounded by per-color maxima. -/
theorem quota_multiplier_bound {n points colors : Nat} (F : Finset Nat) (valid : Valid n F)
    (classes : Fin colors → Finset Nat) (qualifies : Fin points → Nat → Bool)
    (quota multiplier : Fin points → ℝ) (capacity : Fin colors → ℝ)
    (cover : ∀ a ∈ F, ∃ i, a ∈ classes i)
    (independent : ∀ i a b, a ∈ classes i → b ∈ classes i → a ≠ b →
      isAP n (a &&& b) = false)
    (required : ∀ m, quota m ≤ ((F.filter fun a => qualifies m a = true).card : ℝ))
    (nonnegative : ∀ m, 0 ≤ multiplier m)
    (bound : ∀ i a, a ∈ F → a ∈ classes i →
      (∑ m, if qualifies m a then multiplier m else 0) ≤ capacity i)
    (capacity_nonnegative : ∀ i, 0 ≤ capacity i) :
    ∑ m, multiplier m * quota m ≤ ∑ i, capacity i := by
  classical
  calc
    _ ≤ ∑ m, multiplier m * ((F.filter fun a => qualifies m a = true).card : ℝ) :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (required m) (nonnegative m)
    _ = ∑ a ∈ F, ∑ m, if qualifies m a then multiplier m else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ ≤ _ := weighted_independent_cover F valid classes _ capacity cover independent bound
      capacity_nonnegative

end Erdos272.N15

#print axioms Erdos272.N15.quota_multiplier_bound
