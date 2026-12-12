import Nonstarred.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Erdos272.Nonstarred

open Finset

theorem refined_tail_deficit_lower {n k : ℕ} (hn : 1220000 ≤ n) (hk : k < n)
    (hbad : 3*n+2 < 10*(n-k)) :
    (4499/100000 : ℝ) * (n : ℝ)^2 < ((n-1-k).choose 2 : ℝ) := by
  let q := n-1-k
  have hq : 3*n ≤ 10*q + 7 := by dsimp [q]; omega
  have hnr : (1220000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hqr : 3*(n : ℝ) ≤ 10*(q : ℝ) + 7 := by exact_mod_cast hq
  have hl : (29999/100000 : ℝ) * (n : ℝ) ≤ (q : ℝ) := by linarith
  have hr : (29999/100000 : ℝ) * (n : ℝ) ≤ (q : ℝ)-1 := by linarith
  have hpos : 0 ≤ (29999/100000 : ℝ) * (n : ℝ) := by nlinarith
  have hp := mul_le_mul hl hr hpos (hpos.trans hl)
  change (4499/100000 : ℝ) * (n : ℝ)^2 < (q.choose 2 : ℝ)
  rw [Nat.cast_choose_two]
  have hsq : 0 < (n : ℝ)^2 := by nlinarith
  nlinarith

theorem refined_tail_deficit {n k : ℕ} (hn : 1220000 ≤ n) (hk : k < n)
    (hbound : ((n-1-k).choose 2 : ℝ) ≤ (4464/100000 : ℝ) * (n : ℝ)^2) :
    10*(n-k) ≤ 3*n+2 := by
  by_contra! hbad
  have hlower := refined_tail_deficit_lower hn hk hbad
  nlinarith [sq_nonneg (n : ℝ)]

theorem refined_tail_closure (n : ℕ) (hn : 1220000 ≤ n)
    (nearStar : ∀ (F : Finset (Finset ℕ)) (c h : ℕ), Admissible n F →
      c ∈ Icc 1 n → 1 ≤ h → 10*h ≤ 3*n+2 →
      (∀ B ∈ F, c ∉ B → n ≤ B.card+h) → F.card ≤ n.choose 2+1)
    (refinedDeficit : ∀ F : Finset (Finset ℕ), Admissible n F →
      n.choose 2+2 ≤ F.card → ∃ c ∈ Icc 1 n, ∀ B ∈ F, c ∉ B →
        B.card < n ∧ ((n-1-B.card).choose 2 : ℝ) ≤ (4464/100000 : ℝ) * (n : ℝ)^2) :
    ExactValue n (n.choose 2+1) := by
  refine ⟨lowerBound n (by omega), ?_⟩
  intro F hF
  by_contra! hbad
  obtain ⟨c, hc, hB⟩ := refinedDeficit F hF (by omega)
  let h := (3*n+2)/10
  have hpos : 1 ≤ h := by dsimp [h]; omega
  have hsmall : 10*h ≤ 3*n+2 := by dsimp [h]; omega
  have hall : ∀ B ∈ F, c ∉ B → n ≤ B.card+h := by
    intro B hBF hBc
    obtain ⟨hcard, hdef⟩ := hB B hBF hBc
    have hu := refined_tail_deficit hn hcard hdef
    dsimp [h]
    omega
  exact (not_le_of_gt hbad) (nearStar F c h hF hc hpos hsmall hall)

#print axioms refined_tail_deficit_lower
#print axioms refined_tail_deficit
#print axioms refined_tail_closure

end Erdos272.Nonstarred
