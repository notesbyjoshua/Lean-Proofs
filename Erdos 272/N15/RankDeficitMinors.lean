import N15.RankDeficitEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace Erdos272.N15

theorem comparison_two_pos (l : Fin 2 → ℝ) (c : Fin 2 → Fin 2 → ℝ)
    (hs : c 1 0 = c 0 1) (h0 : 0 < l 0) (hdet : (c 0 1)^2 < l 0 * l 1)
    (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, |x i| * |x j| * (if i = j then l i else -c i j) := by
  have hn : |x 0| ≠ 0 ∨ |x 1| ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    fin_cases i
    · exact abs_eq_zero.mp h.1
    · exact abs_eq_zero.mp h.2
  have hp := two_direction_gap h0 hdet hn
  have he : (∑ i, ∑ j, |x i| * |x j| * (if i = j then l i else -c i j)) =
      l 0 * |x 0|^2 + l 1 * |x 1|^2 - 2*c 0 1*|x 0| * |x 1| := by
    simp [Fin.sum_univ_two, hs]
    ring
  rw [he]
  exact hp

theorem comparison_three_pos (l : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → ℝ)
    (hs10 : c 1 0 = c 0 1) (hs20 : c 2 0 = c 0 2) (hs21 : c 2 1 = c 1 2)
    (h0 : 0 < l 0) (h1 : 0 < l 0*l 1-(c 0 1)^2)
    (hdet : (l 0*c 1 2+c 0 1*c 0 2)^2 < (l 0*l 1-(c 0 1)^2)*(l 0*l 2-(c 0 2)^2))
    (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, |x i| * |x j| * (if i = j then l i else -c i j) := by
  have hn : |x 0| ≠ 0 ∨ |x 1| ≠ 0 ∨ |x 2| ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    fin_cases i
    · exact abs_eq_zero.mp h.1
    · exact abs_eq_zero.mp h.2.1
    · exact abs_eq_zero.mp h.2.2
  have hp := three_direction_gap h0 h1 hdet hn
  have he : (∑ i, ∑ j, |x i| * |x j| * (if i = j then l i else -c i j)) =
      l 0*|x 0|^2+l 1*|x 1|^2+l 2*|x 2|^2 -
        2*c 0 1*|x 0| * |x 1| - 2*c 0 2*|x 0| * |x 2| - 2*c 1 2*|x 1| * |x 2| := by
    simp [Fin.sum_univ_three, hs10, hs20, hs21]
    ring
  rw [he]
  exact hp

end Erdos272.N15

#print axioms Erdos272.N15.comparison_two_pos
#print axioms Erdos272.N15.comparison_three_pos
