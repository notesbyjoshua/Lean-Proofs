import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem filter_count_inclusion_exclusion {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (P : Finset ι) (U : Finset α) (bad : ι → α → Prop) [DecidableRel bad] :
    ((U.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) =
      ∑ J ∈ P.powerset, (-1 : ℝ)^J.card *
        ((U.filter fun x => ∀ j ∈ J, bad j x).card : ℝ) := by
  classical
  have hc (f : α → Prop) [DecidablePred f] :
      ((U.filter f).card : ℝ) = ∑ x ∈ U, if f x then 1 else 0 := by
    rw [← sum_filter]
    simp
  have hprod (x : α) : (if ∀ p ∈ P, ¬ bad p x then (1 : ℝ) else 0) =
      ∏ p ∈ P, (1 + if bad p x then (-1 : ℝ) else 0) := by
    split_ifs with h
    · symm
      apply prod_eq_one
      intro p hp
      simp [h p hp]
    · push_neg at h
      obtain ⟨p,hp,hb⟩ := h
      exact (prod_eq_zero hp (by simp [hb])).symm
  have hterm (J : Finset ι) (x : α) :
      (∏ p ∈ J, if bad p x then (-1 : ℝ) else 0) =
      (-1 : ℝ)^J.card*(if ∀ p ∈ J, bad p x then 1 else 0) := by
    split_ifs with h
    · rw [mul_one,← prod_const]
      exact prod_congr rfl fun p hp => if_pos (h p hp)
    · push_neg at h
      obtain ⟨p,hp,hb⟩ := h
      rw [mul_zero]
      exact prod_eq_zero hp (if_neg hb)
  rw [hc]
  simp_rw [hprod,prod_one_add,hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro J hJ
  rw [← mul_sum,← hc]

theorem prime_prod_dvd_iff (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (x : ℕ) :
    (∏ p ∈ P, p) ∣ x ↔ ∀ p ∈ P, p ∣ x := by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    rw [prod_insert hp]
    have hprime := hP p (mem_insert_self _ _)
    have hcp : Nat.Coprime p (∏ q ∈ P, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hprime (hP q (mem_insert_of_mem hq))).mpr
        (fun he => hp (he.symm ▸ hq))
    exact hcp.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
      (ih (fun q hq => hP q (mem_insert_of_mem hq)) (fun q hq => h q (mem_insert_of_mem hq)))

#print axioms filter_count_inclusion_exclusion
#print axioms prime_prod_dvd_iff

end Erdos272.Nonstarred
