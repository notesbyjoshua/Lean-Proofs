import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem reflexive_closure_transitive_of_no_induced_path {α : Type*} {adj : α → α → Prop}
    (hpath : ∀ a b c, a ≠ c → adj a b → adj b c → adj a c) :
    Transitive (fun a b => a = b ∨ adj a b) := by
  intro a b c hab hbc
  rcases hab with rfl | hab
  · exact hbc
  rcases hbc with rfl | hbc
  · exact Or.inr hab
  by_cases h : a = c
  · exact Or.inl h
  · exact Or.inr (hpath a b c h hab hbc)

theorem clique_block_zero {α : Type*} {C : Finset α} {z q : α → ℝ}
    (hq : ∀ a ∈ C, 0 ≤ q a)
    (hzero : (∑ a ∈ C, z a)^2 + ∑ a ∈ C, q a * (z a)^2 = 0) :
    (∑ a ∈ C, z a) = 0 ∧ ∀ a ∈ C, 0 < q a → z a = 0 := by
  have hterm : ∀ a ∈ C, 0 ≤ q a * (z a)^2 :=
    fun a ha => mul_nonneg (hq a ha) (sq_nonneg (z a))
  have hsum := sum_nonneg hterm
  have hsquare : (∑ a ∈ C, z a)^2 = 0 := by
    linarith [sq_nonneg (∑ a ∈ C, z a)]
  refine ⟨sq_eq_zero_iff.mp hsquare, ?_⟩
  intro a ha hpositive
  have hsingle := single_le_sum hterm ha
  have hz : q a * (z a)^2 = 0 := by linarith [hterm a ha]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hpositive))

theorem residue_squares_le {α : Type*} {C : Finset α} {w : α → ℝ} {b : ℝ}
    (hw : ∀ a ∈ C, 0 ≤ w a) (hb : ∀ a ∈ C, w a ≤ b) :
    (∑ a ∈ C, (w a)^2) ≤ b * ∑ a ∈ C, w a := by
  rw [mul_sum]
  exact sum_le_sum fun a ha => by
    simpa [pow_two] using mul_le_mul_of_nonneg_right (hb a ha) (hw a ha)

theorem residue_cross_count_bound {M b h u : ℝ} (hM : 0 < M)
    (hc : M * (M-b) / 2 ≤ M * h * (b+u)) :
    M ≤ (2*h+1)*b+2*h*u := by
  have hc' : M * (M-b) ≤ M * (2*h*(b+u)) := by linarith [hc]
  have hh := le_of_mul_le_mul_left hc' hM
  linarith

theorem cutoff_errors_at_base :
    (28+6*113 : ℚ)/65536 < 11/1000 ∧
    (113+3/2 : ℚ)/(2^112) < 1/1000 ∧
    (4 : ℚ)/65536+12*113^2/(2^64) < 1/16 ∧
    6*113^2/(2^112 : ℚ) < 1/16-1/20 ∧
    (4000*113^2+1/2)/(2^112 : ℚ) < 1/80 ∧
    1950060*113^2/(2^112 : ℚ) < 1/25 := by norm_num

#print axioms reflexive_closure_transitive_of_no_induced_path
#print axioms clique_block_zero
#print axioms residue_squares_le
#print axioms residue_cross_count_bound
#print axioms cutoff_errors_at_base

end Erdos272.Nonstarred
