import Nonstarred.RefinedSieveLean.Window
import Nonstarred.RefinedSieveLean.Inclusion

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def smallPrimePairs (l r : ℕ) (P : Finset ℕ) : Finset (ℤ × ℤ) :=
  ((windowOffsets l r) ×ˢ (windowOffsets l r)).filter
    fun w => ∀ p ∈ P, ¬ (p ∣ w.1.natAbs ∧ p ∣ w.2.natAbs)

private def primeProduct (J : Finset ℕ) : ℕ := ∏ j ∈ J, j

private theorem prime_product_pos {P J : Finset ℕ} (hJ : J ⊆ P)
    (hP : ∀ p ∈ P, Nat.Prime p) : 0 < primeProduct J :=
  prod_pos fun j hj => (hP j (hJ hj)).pos

private theorem sieve_product_expansion (P : Finset ℕ) (s : ℝ) (k : ℕ) :
    (∏ p ∈ P, (1+s/(p : ℝ)^k)) =
      ∑ J ∈ P.powerset, s^J.card/(primeProduct J : ℝ)^k := by
  rw [prod_one_add]
  apply sum_congr rfl
  intro J hJ
  rw [prod_div_distrib,prod_const]
  simp [primeProduct,Nat.cast_prod,prod_pow]

theorem small_prime_pairs_eq (l r : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ((smallPrimePairs l r P).card : ℝ) =
      ∑ J ∈ P.powerset, (-1 : ℝ)^J.card *
        ((windowMultiples l r (primeProduct J)).card : ℝ)^2 := by
  classical
  unfold smallPrimePairs
  rw [filter_count_inclusion_exclusion]
  apply sum_congr rfl
  intro J hJ
  have hd := prime_prod_dvd_iff J (fun p hp => hP p (mem_powerset.mp hJ hp))
  have he :
      (((windowOffsets l r) ×ˢ (windowOffsets l r)).filter
        fun w : ℤ × ℤ => ∀ p ∈ J, p ∣ w.1.natAbs ∧ p ∣ w.2.natAbs) =
      (windowMultiples l r (primeProduct J)) ×ˢ (windowMultiples l r (primeProduct J)) := by
    ext w
    simp only [windowMultiples,mem_filter,mem_product,primeProduct,hd]
    aesop
  simp [he,pow_two]

private theorem window_rounding_sq {l r j : ℕ} (hj : 0 < j) :
    let T : ℝ := ((l+r : ℕ) : ℝ)
    let a : ℝ := (windowMultiples l r j).card
    let b : ℝ := T/j
    a^2 ≤ b^2 ∧ b^2-a^2 ≤ 4*b := by
  dsimp only
  have ⟨hi,hs⟩ := window_multiples_rounding (l := l) (r := r) hj
  let a : ℝ := (windowMultiples l r j).card
  let b : ℝ := ((l+r : ℕ) : ℝ)/j
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  change a ≤ b at hi
  change b < a+2 at hs
  have h := mul_le_mul (show b-a ≤ 2 by linarith) (show b+a ≤ 2*b by linarith)
    (by linarith : 0 ≤ b+a) (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨pow_le_pow_left₀ ha hi _,by nlinarith only [h]⟩

theorem small_prime_pairs_lower (l r : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    let T : ℝ := ((l+r : ℕ) : ℝ)
    T^2*(∏ p ∈ P, (1-1/(p : ℝ)^2)) -
      2*T*((∏ p ∈ P, (1+1/(p : ℝ)))+(∏ p ∈ P, (1-1/(p : ℝ)))-2) ≤
      ((smallPrimePairs l r P).card : ℝ) := by
  dsimp only
  let T : ℝ := ((l+r : ℕ) : ℝ)
  let A := P.powerset
  let s := fun J : Finset ℕ => (-1 : ℝ)^J.card
  let u := fun J : Finset ℕ => (primeProduct J : ℝ)
  let a := fun J : Finset ℕ => ((windowMultiples l r (primeProduct J)).card : ℝ)
  have hterm : ∀ J ∈ A, T^2*(s J/(u J)^2) -
      2*T*(1/u J+s J/u J) + (if J = ∅ then 4*T else 0) ≤ s J*(a J)^2 := by
    intro J hJ
    have hpos := prime_product_pos (mem_powerset.mp hJ) hP
    by_cases h : J = ∅
    · subst J
      simp [s,u,a,primeProduct,windowMultiples,window_offsets_card,T]
      ring_nf
      linarith
    · have ⟨hupper,hlower⟩ := window_rounding_sq (l := l) (r := r) hpos
      change (a J)^2 ≤ (T/u J)^2 at hupper
      change (T/u J)^2-(a J)^2 ≤ 4*(T/u J) at hlower
      rw [if_neg h,add_zero]
      rcases (neg_one_pow_eq_or ℝ J.card) with hs | hs
      · change s J = 1 at hs
        rw [hs]
        have he : T^2*(1/(u J)^2)-2*T*(1/u J+1/u J) =
            (T/u J)^2-4*(T/u J) := by ring
        rw [he,one_mul]
        linarith
      · change s J = -1 at hs
        rw [hs]
        have he : T^2*(-1/(u J)^2)-2*T*(1/u J+(-1)/u J) = -(T/u J)^2 := by ring
        rw [he,neg_one_mul]
        exact neg_le_neg hupper
  have hsum := sum_le_sum hterm
  have hdelta : (∑ J ∈ A, if J = ∅ then 4*T else 0) = 4*T := by simp [A]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hdelta] at hsum
  have hprod₂ := sieve_product_expansion P (-1) 2
  have hprod₁ := sieve_product_expansion P (-1) 1
  have hprod₀ := sieve_product_expansion P 1 1
  have he : ((smallPrimePairs l r P).card : ℝ) = ∑ J ∈ A, s J*(a J)^2 :=
    small_prime_pairs_eq l r P hP
  simp only [pow_one,one_pow,neg_div,sub_eq_add_neg] at hprod₂ hprod₁ hprod₀
  change (∏ p ∈ P, (1+ -(1/(p : ℝ)^2))) = ∑ J ∈ A, s J/(u J)^2 at hprod₂
  change (∏ p ∈ P, (1+ -(1/(p : ℝ)))) = ∑ J ∈ A, s J/u J at hprod₁
  change (∏ p ∈ P, (1+1/(p : ℝ))) = ∑ J ∈ A, 1/u J at hprod₀
  rw [← he,← hprod₂,← hprod₁,← hprod₀] at hsum
  simp only [sub_eq_add_neg]
  linarith

#print axioms small_prime_pairs_lower

end Erdos272.Nonstarred
