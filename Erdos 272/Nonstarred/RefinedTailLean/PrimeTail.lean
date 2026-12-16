import Nonstarred.NearStarLean.RefinedTail
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem odd_reciprocal_square_step {x : ℝ} (hx : 0 < x) :
    1/(2*x+1)^2 ≤ 1/(4*x)-1/(4*(x+1)) := by
  have hd : 0 < (2*x+1)^2 := by positivity
  have hf : 0 < 4*x*(x+1) := by positivity
  have he : 1/(4*x)-1/(4*(x+1)) = 1/(4*x*(x+1)) := by
    field_simp
    <;> ring
  rw [he]
  exact one_div_le_one_div_of_le hf (by nlinarith)

theorem odd_reciprocal_square_tail (m : ℕ) :
    (∑ j ∈ range m, 1/(2*((500+j : ℕ) : ℝ)+1)^2) ≤
      1/2000-1/(4*((500+m : ℕ) : ℝ)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    have hx : 0 < ((500+m : ℕ) : ℝ) := by positivity
    have he : ((500+(m+1) : ℕ) : ℝ) = ((500+m : ℕ) : ℝ)+1 := by
      push_cast
      ring
    rw [he]
    linarith [odd_reciprocal_square_step hx]

theorem finite_large_prime_tail {S : Finset ℕ} {m : ℕ}
    (hS : ∀ p ∈ S, 1000 < p ∧ p % 2 = 1 ∧ p < 1001+2*m) :
    (∑ p ∈ S, 1/(p : ℝ)^2) ≤ 1/2000 := by
  let f : ℕ → ℕ := fun j => 1001+2*j
  let U := (range m).image f
  have hsub : S ⊆ U := by
    intro p hp
    obtain ⟨hp₁,hp₂,hp₃⟩ := hS p hp
    exact mem_image.mpr ⟨(p-1001)/2,mem_range.mpr (by omega),by dsimp [f]; omega⟩
  have h : (∑ p ∈ S, (1 : ℝ)/(p : ℝ)^2) ≤ ∑ p ∈ U, (1 : ℝ)/(p : ℝ)^2 :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hu : (∑ p ∈ U, (1 : ℝ)/(p : ℝ)^2) =
      ∑ j ∈ range m, 1/(2*((500+j : ℕ) : ℝ)+1)^2 := by
    dsimp only [U]
    rw [sum_image]
    · apply sum_congr rfl
      intro j hj
      congr 2
      simp only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    · intro i _ j _ he
      dsimp [f] at he
      omega
  rw [hu] at h
  exact h.trans ((odd_reciprocal_square_tail m).trans (sub_le_self _ (by positivity)))

private def smallSieveTail : Finset ℕ :=
  (range 1001).filter fun j => 48 ≤ j ∧ Nat.Coprime j sievePrimorial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_sieve_tail_bound :
    (∑ p ∈ smallSieveTail, (1 : ℚ)/(p : ℚ)^2) + 1/2000 < (4251/1000000 : ℚ) := by
  decide +kernel

theorem refined_sieve_prime_tail {S : Finset ℕ}
    (hS : ∀ p ∈ S, 47 < p ∧ Nat.Prime p) :
    (∑ p ∈ S, (1 : ℝ)/(p : ℝ)^2) < (4251/1000000 : ℝ) := by
  let small := S.filter fun p => p ≤ 1000
  let large := S.filter fun p => ¬ p ≤ 1000
  have hsub : small ⊆ smallSieveTail := by
    intro p hp
    obtain ⟨hp,hsmall⟩ := mem_filter.mp hp
    obtain ⟨h47,hprime⟩ := hS p hp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩
    apply Nat.coprime_list_prod_right_iff.mpr
    intro q hq
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    have hq₁ : ∀ q ∈ sievePrimeList, 0 < q := by decide
    have hq₂ : ∀ q ∈ sievePrimeList, q ≤ 47 := by decide
    exact (not_le_of_gt h47) ((Nat.le_of_dvd (hq₁ q hq) hd).trans (hq₂ q hq))
  have hs : (∑ p ∈ small, (1 : ℝ)/(p : ℝ)^2) ≤
      ∑ p ∈ smallSieveTail, (1 : ℝ)/(p : ℝ)^2 :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hl : (∑ p ∈ large, (1 : ℝ)/(p : ℝ)^2) ≤ 1/2000 := by
    apply finite_large_prime_tail (m := S.sup id)
    intro p hp
    obtain ⟨hp,hlarge⟩ := mem_filter.mp hp
    obtain ⟨h47,hprime⟩ := hS p hp
    have htop : p ≤ S.sup id := le_sup (f := id) hp
    have hodd := hprime.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hodd
    exact ⟨by omega,by omega,by omega⟩
  have hb := (Rat.cast_lt (K := ℝ)).2 small_sieve_tail_bound
  push_cast [Rat.cast_sum] at hb
  have hpart : (∑ p ∈ small, (1 : ℝ)/(p : ℝ)^2) +
      (∑ p ∈ large, (1 : ℝ)/(p : ℝ)^2) = ∑ p ∈ S, (1 : ℝ)/(p : ℝ)^2 :=
    sum_filter_add_sum_filter_not _ _ _
  linarith only [hs,hl,hb,hpart]

#print axioms refined_sieve_prime_tail
#print axioms odd_reciprocal_square_tail
#print axioms finite_large_prime_tail

end Erdos272.Nonstarred
