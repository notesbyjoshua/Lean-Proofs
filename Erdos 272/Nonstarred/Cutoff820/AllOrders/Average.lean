import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

def deg (E : Finset (Finset ℕ)) (x : ℕ) := (E.filter (fun e => x ∈ e)).card
variable {E : Finset (Finset ℕ)} {U : Finset ℕ}

theorem incidence_sum (hu : ∀ e ∈ E, e ⊆ U) (f : ℕ → ℕ) :
    ∑ x ∈ U, deg E x * f x = ∑ e ∈ E, ∑ x ∈ e, f x := by
  calc
    _ = ∑ x ∈ U, ∑ e ∈ E, if x ∈ e then f x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [← sum_filter,show U.filter (fun x => x ∈ e) = e by
        ext x
        simp only [mem_filter]
        exact and_iff_right_of_imp (fun h => hu e he h)]

theorem degree_sum (hu : ∀ e ∈ E, e ⊆ U) (he : ∀ e ∈ E, e.card = 2) :
    ∑ x ∈ U, deg E x = E.card * 2 := by
  have h := incidence_sum hu (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  rw [h]
  exact (sum_congr rfl he).trans (by rw [sum_const,nsmul_eq_mul,Nat.cast_id])

theorem average_edge (hu : ∀ e ∈ E, e ⊆ U) (he : ∀ e ∈ E, e.card = 2)
    (hne : E.Nonempty) :
    ∃ e ∈ E, 4 * E.card ≤ U.card * ∑ x ∈ e, deg E x := by
  classical
  have hc := sum_mul_sq_le_sq_mul_sq U (fun _ => 1) (deg E)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,degree_sum hu he,
    sq] at hc
  rw [incidence_sum hu (deg E),mul_sum] at hc
  by_contra! h
  have ht := sum_lt_sum_of_nonempty hne h
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,show E.card * (4 * E.card) = E.card * 2 * (E.card * 2) by ring] at ht
  exact (not_lt_of_ge hc) ht

end Erdos272.Nonstarred.Cutoff820.AllOrders
