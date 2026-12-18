import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

namespace Erdos272.Nonstarred.Cutoff820

open Finset ArithmeticFunction

/-- Number of chains d ∣ g ∣ m, including the equalities. -/
def divisorChains (m : ℕ) := ∑ g ∈ m.divisors, g.divisors.card

private theorem chains_mul {a b : ℕ} (h : a.Coprime b) :
    divisorChains (a*b) = divisorChains a * divisorChains b := by
  have hm := (isMultiplicative_zeta.mul (isMultiplicative_sigma (k := 0))).map_mul_of_coprime h
  simpa only [zeta_mul_apply, sigma_zero_apply, divisorChains] using hm

private theorem chains_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    2*divisorChains (p^k) = (k+1)*(k+2) := by
  unfold divisorChains
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring

private def factorCost (p m : ℕ) (c : ℕ) := if p ∣ m then c else 1

private def chainCost (m : ℕ) :=
  factorCost 2 m 15 * factorCost 3 m 4 * factorCost 5 m 9 * factorCost 7 m 9

private def chainDen (m : ℕ) := factorCost 5 m 5 * factorCost 7 m 7

private theorem factor_mul {a b p : ℕ} (h : a.Coprime b) (hp : p.Prime) (c : ℕ) :
    factorCost p (a*b) c = factorCost p a c * factorCost p b c := by
  have hn : ¬ (p ∣ a ∧ p ∣ b) := fun hh =>
    hp.ne_one (Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hh.1 hh.2 : p ∣ 1))
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ b <;>
    simp_all only [factorCost,hp.dvd_mul,if_true,if_false,or_true,true_or,false_or,
      and_self,not_true_eq_false,one_mul,mul_one]

private theorem cost_mul {a b : ℕ} (h : a.Coprime b) :
    chainCost (a*b) = chainCost a * chainCost b := by
  unfold chainCost
  rw [factor_mul h Nat.prime_two, factor_mul h Nat.prime_three,
    factor_mul h Nat.prime_five, factor_mul h (by decide : Nat.Prime 7)]
  ring

private theorem den_mul {a b : ℕ} (h : a.Coprime b) :
    chainDen (a*b) = chainDen a * chainDen b := by
  unfold chainDen
  rw [factor_mul h Nat.prime_five, factor_mul h (by decide : Nat.Prime 7)]
  ring

private theorem power_bound {p c r : ℕ} (hp : 2 ≤ p)
    (hbase : ∀ i : ℕ, i ≤ 4 → ((i+1)*(i+2))^2*r ≤ 4*c*p^i) (k : ℕ) :
    ((k+1)*(k+2))^2*r ≤ 4*c*p^k := by
  induction k with
  | zero => exact hbase _ (by decide)
  | succ k ih =>
    by_cases h : k+1 ≤ 4
    · exact hbase _ h
    have hq : (k+3)^2 ≤ 2*(k+1)^2 := by
      nlinarith [show 4 ≤ k by omega]
    calc
      _ = (k+3)^2*((k+2)^2*r) := by ring
      _ ≤ 2*(k+1)^2*((k+2)^2*r) := Nat.mul_le_mul_right _ hq
      _ = ((k+1)*(k+2))^2*r*2 := by ring
      _ ≤ 4*c*p^k*p := Nat.mul_le_mul ih hp
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem chains_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (divisorChains (p^k))^2 * chainDen (p^k) ≤ chainCost (p^k)*p^k := by
  have hd := dvd_pow_self p hk.ne'
  have hbase : ∀ i : ℕ, i ≤ 4 →
      ((i+1)*(i+2))^2 * chainDen (p^k) ≤ 4*chainCost (p^k)*p^i := by
    intro i hi
    have aux (q c r : ℕ) (hq : q ≤ p) (hl : c*chainDen (p^k) ≤ chainCost (p^k)*r)
        (hr : 0 < r) (hb : ((i+1)*(i+2))^2*r ≤ 4*c*q^i) :
        ((i+1)*(i+2))^2 * chainDen (p^k) ≤ 4*chainCost (p^k)*p^i := by
      apply Nat.le_of_mul_le_mul_right _ hr
      calc
        _ = ((i+1)*(i+2))^2*r*chainDen (p^k) := by ring
        _ ≤ 4*c*q^i*chainDen (p^k) := Nat.mul_le_mul_right _ hb
        _ = 4*(c*chainDen (p^k))*q^i := by ring
        _ ≤ 4*(chainCost (p^k)*r)*p^i :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hl) (Nat.pow_le_pow_left hq i)
        _ = _ := by ring
    by_cases h2 : p = 2
    · subst p
      apply aux 2 15 1 le_rfl _ (by decide)
      · interval_cases i <;> decide
      · unfold chainCost chainDen factorCost
        simp only [if_pos hd]
        split_ifs <;> decide
    by_cases h3 : p = 3
    · subst p
      apply aux 3 4 1 le_rfl _ (by decide)
      · interval_cases i <;> decide
      · unfold chainCost chainDen factorCost
        simp only [if_pos hd]
        split_ifs <;> decide
    by_cases h5 : p = 5
    · subst p
      apply aux 5 9 5 le_rfl _ (by decide)
      · interval_cases i <;> decide
      · unfold chainCost chainDen factorCost
        simp only [if_pos hd]
        split_ifs <;> decide
    by_cases h7 : p = 7
    · subst p
      apply aux 7 9 7 le_rfl _ (by decide)
      · interval_cases i <;> decide
      · unfold chainCost chainDen factorCost
        simp only [if_pos hd]
        split_ifs <;> decide
    have hodd := hp.eq_two_or_odd.resolve_left h2
    refine aux 9 1 1 (by have := hp.two_le; omega) (by
      unfold chainCost chainDen factorCost
      split_ifs <;> decide) (by decide) ?_
    interval_cases i <;> decide
  have h := power_bound hp.two_le hbase k
  rw [← chains_pow hp, mul_pow] at h
  nlinarith only [h]

theorem divisor_chains_square (m : ℕ) : (divisorChains m)^2 ≤ 140*m := by
  have h : (divisorChains m)^2 * chainDen m ≤ chainCost m*m := by
    induction m using Nat.recOnPosPrimePosCoprime with
    | h0 => simp [divisorChains]
    | h1 => simp [divisorChains,chainCost,chainDen,factorCost]
    | hp p k hp hk => exact chains_prime_power hp hk
    | h a b _ _ hab ha hb =>
      rw [chains_mul hab, mul_pow, cost_mul hab, den_mul hab]
      rw [mul_mul_mul_comm ((divisorChains a)^2), mul_mul_mul_comm (chainCost a)]
      exact Nat.mul_le_mul ha hb
  have hden : 0 < chainDen m := by
    unfold chainDen factorCost
    split_ifs <;> decide
  have hc : chainCost m ≤ 140*chainDen m := by
    unfold chainCost chainDen factorCost
    split_ifs <;> decide
  apply Nat.le_of_mul_le_mul_right _ hden
  exact h.trans ((Nat.mul_le_mul_right m hc).trans_eq (by ring))

#print axioms divisor_chains_square

end Erdos272.Nonstarred.Cutoff820
