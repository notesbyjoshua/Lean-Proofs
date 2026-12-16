import Nonstarred.RefinedSieveLean.Primitive

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

private def sievePrimes : Finset ℕ := sievePrimeList.toFinset

private theorem sieve_primes_sound : ∀ p ∈ sievePrimes, Nat.Prime p := by
  decide +kernel

private theorem sieve_primes_complete (p : ℕ) (hp : p ≤ 47) (hprime : Nat.Prime p) :
    p ∈ sievePrimes := by
  have h : ∀ q ∈ range 48, Nat.Prime q → q ∈ sievePrimes := by decide +kernel
  exact h p (mem_range.mpr (by omega)) hprime

private theorem sieve_product_lower :
    (6102889/10000000 : ℝ) ≤ ∏ p ∈ sievePrimes, (1-1/(p : ℝ)^2) := by
  have hr : (6102889/10000000 : ℚ) ≤ ∏ p ∈ sievePrimes, (1-1/(p : ℚ)^2) := by
    decide +kernel
  have h := (Rat.cast_le (K := ℝ)).mpr hr
  simpa only [Rat.cast_prod,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_natCast,Rat.cast_ofNat] using h

private theorem sieve_rounding_upper :
    (∏ p ∈ sievePrimes, (1+1/(p : ℝ)))+
      (∏ p ∈ sievePrimes, (1-1/(p : ℝ)))-2 ≤ (254/100 : ℝ) := by
  have hr : (∏ p ∈ sievePrimes, (1+1/(p : ℚ)))+
      (∏ p ∈ sievePrimes, (1-1/(p : ℚ)))-2 ≤ (254/100 : ℚ) := by
    decide +kernel
  have h := (Rat.cast_le (K := ℝ)).mpr hr
  simpa only [Rat.cast_prod,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_natCast,Rat.cast_ofNat] using h

theorem refined_window_sieve (l r : ℕ) :
    let T : ℝ := ((l+r : ℕ) : ℝ)
    (303/1000 : ℝ)*T^2-(254/100 : ℝ)*T-1 ≤ ((windowPrimitivePairs l r).card : ℝ) := by
  dsimp only
  let T : ℝ := ((l+r : ℕ) : ℝ)
  have hs := small_prime_pairs_lower l r sievePrimes sieve_primes_sound
  have hl := window_ordered_from_small_primes (l := l) (r := r) sieve_primes_complete
  have ho : ((windowOrderedCoprime l r).card : ℝ) ≤
      2*((windowPrimitivePairs l r).card : ℝ)+2 := by
    exact_mod_cast window_primitive_from_ordered l r
  have hr := mul_le_mul_of_nonneg_left sieve_rounding_upper (show 0 ≤ 2*T by positivity)
  have hp := mul_le_mul_of_nonneg_left sieve_product_lower (sq_nonneg T)
  have ht : 0 ≤ T^2 := sq_nonneg T
  change (303/1000 : ℝ)*T^2-(254/100 : ℝ)*T-1 ≤ _
  dsimp only at hs hl
  change T^2*(∏ p ∈ sievePrimes, (1-1/(p : ℝ)^2)) -
    2*T*((∏ p ∈ sievePrimes, (1+1/(p : ℝ)))+(∏ p ∈ sievePrimes, (1-1/(p : ℝ)))-2) ≤ _ at hs
  change _ - (4251/1000000 : ℝ)*T^2 ≤ _ at hl
  nlinarith only [hs,hl,ho,hr,hp,ht]

#print axioms refined_window_sieve

end Erdos272.Nonstarred
