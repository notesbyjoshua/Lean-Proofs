import Nonstarred.NearStarLean.Reflection
import Nonstarred.NearStarLean.TailClosure
import Nonstarred.NearStarLean.RefinedDeficit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem refined_tail_of_deficit (n : ℕ) (hn : 1220000 ≤ n)
    (refinedDeficit : ∀ F : Finset (Finset ℕ), Admissible n F →
      n.choose 2+2 ≤ F.card → ∃ c ∈ Icc 1 n, ∀ B ∈ F, c ∉ B →
        B.card < n ∧ ((n-1-B.card).choose 2 : ℝ) ≤ (4464/100000 : ℝ) * (n : ℝ)^2) :
    ExactValue n (n.choose 2+1) :=
  refined_tail_closure n hn (fun _ _ _ hF hc hh hnear hsize =>
    nearStar_bound hF hc hh hnear hsize) refinedDeficit

def sievePrimeList : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

theorem refined_sieve_product :
    (6102889/10000000 : ℚ) <
      (sievePrimeList.map fun p : ℕ => 1-1/(p : ℚ)^2).prod := by
  decide +kernel

theorem refined_sieve_rounding :
    (sievePrimeList.map fun p : ℕ => 1+1/(p : ℚ)).prod +
      (sievePrimeList.map fun p : ℕ => 1-1/(p : ℚ)).prod - 2 < (254/100 : ℚ) := by
  decide +kernel

def sievePrimorial : ℕ := sievePrimeList.prod

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem refined_sieve_tail_finite :
    (((List.range 1001).filter fun j => 48 ≤ j ∧ Nat.Coprime j sievePrimorial).map
      fun j => (1 : ℚ)/(j : ℚ)^2).sum + 1/2000 < (4251/1000000 : ℚ) := by
  decide +kernel

theorem refined_window_sieve_constants {T W product tail rounding : ℝ}
    (hT : 0 ≤ T) (hp : (6102889/10000000 : ℝ) ≤ product)
    (ht : tail ≤ (4251/1000000 : ℝ)) (hr : rounding ≤ (254/100 : ℝ))
    (hW : (product-tail)*T^2/2-rounding*T-1 ≤ W) :
    (303/1000 : ℝ)*T^2-(254/100 : ℝ)*T-1 ≤ W := by
  have h₁ := mul_le_mul_of_nonneg_right hp (sq_nonneg T)
  have h₂ := mul_le_mul_of_nonneg_right ht (sq_nonneg T)
  have h₃ := mul_le_mul_of_nonneg_right hr hT
  nlinarith [sq_nonneg T]

theorem refined_window_loss_sum {ι : Type*} (K : Finset ι) (T W : ι → ℝ)
    {root base : ℝ}
    (hroot : root + (∑ d ∈ K, W d) ≤ base + ∑ d ∈ K, (T d^2/4+T d))
    (hW : ∀ d ∈ K, (303/1000 : ℝ)*(T d)^2-(254/100 : ℝ)*T d-1 ≤ W d) :
    root + (53/1000 : ℝ)*(∑ d ∈ K, (T d)^2) ≤
      base + (354/100 : ℝ)*(∑ d ∈ K, T d) + K.card := by
  have hl := sum_le_sum hW
  simp only [sum_sub_distrib, ← mul_sum] at hl
  simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul] at hroot
  simp only [sum_const, nsmul_eq_mul, mul_one] at hl
  linarith

#print axioms refined_tail_of_deficit
#print axioms refined_sieve_product
#print axioms refined_sieve_rounding
#print axioms refined_sieve_tail_finite
#print axioms refined_window_loss_sum

end Erdos272.Nonstarred
