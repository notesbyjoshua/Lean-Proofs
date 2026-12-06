import N15.TightRank
import Mathlib.LinearAlgebra.Quotient.Basic

open scoped BigOperators

namespace Erdos272.N15

section
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

/-- A strictly deficient space maps injectively into the quotient by the positive row space. -/
theorem rank_deficit_directions_bound (P : I → J → ℝ) (d : I → ℝ) (U : L → J → ℝ)
    (budget : Nat)
    (hbudget : Fintype.card J ≤ Module.finrank ℝ (LinearMap.range (rowCombination P)) + budget)
    (hd : ∀ a, 0 ≤ d a)
    (henergy : ∀ z : I → ℝ, ∑ a, d a * (z a)^2 ≤ ∑ j, (rowCombination P z j)^2)
    (hzero : ∀ l a, d a = 0 → directionValue P (U l) a = 0)
    (hdef : ∀ x : L → ℝ, x ≠ 0 →
      ∑ a, (directionValue P (rowCombination U x) a)^2 / d a <
        ∑ j, (rowCombination U x j)^2) :
    Fintype.card L ≤ budget := by
  let R := LinearMap.range (rowCombination P)
  let f := R.mkQ.comp (rowCombination U)
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    let x := a - b
    have hnx : x ≠ 0 := sub_ne_zero.mpr hne
    have hx : f x = 0 := by
      change f (a - b) = 0
      rw [map_sub, hab, sub_self]
    have hpreimage : ∃ z, rowCombination P z = rowCombination U x := by
      change R.mkQ (rowCombination U x) = 0 at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      exact hx
    have hz (a : I) (ha : d a = 0) : directionValue P (rowCombination U x) a = 0 := by
      have he : directionValue P (rowCombination U x) a = ∑ l, x l * directionValue P (U l) a := by
        simp only [directionValue, rowCombination, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [he]
      simp only [hzero _ a ha, mul_zero, Finset.sum_const_zero]
    exact (not_lt_of_ge (direction_energy_of_preimage P d _ hpreimage hd henergy hz)) (hdef x hnx)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Module.finrank_self, mul_one] at hk
  have hr := R.finrank_quotient_add_finrank
  simp only [Module.finrank_pi, Module.finrank_self, mul_one] at hr
  change _ ≤ Module.finrank ℝ R + _ at hbudget
  omega

end

/-- Two diagonal lower bounds and an absolute off-diagonal upper bound give a strict gap. -/
theorem two_direction_gap {a b c x y : ℝ} (ha : 0 < a) (hb : c^2 < a*b)
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < a*x^2 + b*y^2 - 2*c*x*y := by
  have hq : 0 < (a*x-c*y)^2 + (a*b-c^2)*y^2 := by
    by_cases hy : y = 0
    · have hx := hne.resolve_right (by simp [hy])
      have hp : 0 < (a*x)^2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt ha) hx)
      simpa [hy] using hp
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hy))
  have he : (a*x-c*y)^2 + (a*b-c^2)*y^2 = a*(a*x^2+b*y^2-2*c*x*y) := by ring
  rw [he] at hq
  exact pos_of_mul_pos_right hq ha.le

/-- The three-direction test uses the positive leading minors by completing one square. -/
theorem three_direction_gap {a b c p q r x y z : ℝ}
    (ha : 0 < a) (hab : 0 < a*b-p^2)
    (hdet : (a*r+p*q)^2 < (a*b-p^2)*(a*c-q^2))
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < a*x^2+b*y^2+c*z^2-2*p*x*y-2*q*x*z-2*r*y*z := by
  have he : a * (a*x^2+b*y^2+c*z^2-2*p*x*y-2*q*x*z-2*r*y*z) =
      (a*x-p*y-q*z)^2 + ((a*b-p^2)*y^2+(a*c-q^2)*z^2-2*(a*r+p*q)*y*z) := by ring
  rcases eq_or_ne y 0 with hy | hy
  · rcases eq_or_ne z 0 with hz | hz
    · have hx : x ≠ 0 := by simpa [hy, hz] using hne
      simpa [hy, hz] using mul_pos ha (sq_pos_of_ne_zero hx)
    · have hp := two_direction_gap hab hdet (x := y) (y := z) (Or.inr hz)
      exact pos_of_mul_pos_right (he.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) hp) ha.le
  · have hp := two_direction_gap hab hdet (x := y) (y := z) (Or.inl hy)
    exact pos_of_mul_pos_right (he.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) hp) ha.le

theorem rectangle_factor (a b c d : ℝ) :
    a*b + c*d - a*c - b*d = (a-d)*(b-c) := by ring

end Erdos272.N15

#print axioms Erdos272.N15.rank_deficit_directions_bound
#print axioms Erdos272.N15.two_direction_gap
#print axioms Erdos272.N15.three_direction_gap
#print axioms Erdos272.N15.rectangle_factor
