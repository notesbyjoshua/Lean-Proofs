import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem marked_gap_weight_lower {ι : Type*} (gaps : Finset ι) (width : ι → ℕ)
    {t span D : ℝ} (hD : 0 < D) (hsize : t ≤ (gaps.card : ℝ))
    (hspan : (∑ i ∈ gaps, (width i : ℝ)) ≤ span) (hscale : span/D ≤ t/2) :
    t/2 ≤ ∑ i ∈ gaps, max 0 (1-(width i : ℝ)/D) := by
  have h := sum_le_sum (s := gaps) (fun i _ => le_max_right 0 (1-(width i : ℝ)/D))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div] at h
  have hd := div_le_div_of_nonneg_right hspan hD.le
  linarith only [h,hsize,hd,hscale]

theorem marked_members_weight_upper {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (U : Finset α) (mark : ι → Finset α) (w : α → ℝ)
    {demand supply : ℝ}
    (hsub : ∀ A ∈ S, mark A ⊆ U)
    (hpriv : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint (mark A) (mark B))
    (hw : ∀ u ∈ U, 0 ≤ w u)
    (hdemand : ∀ A ∈ S, demand ≤ ∑ u ∈ mark A, w u)
    (hsupply : (∑ u ∈ U, w u) ≤ supply) :
    (S.card : ℝ)*demand ≤ supply := by
  have hcover : S.biUnion mark ⊆ U := by
    intro u hu
    obtain ⟨A,hA,huA⟩ := mem_biUnion.mp hu
    exact hsub A hA huA
  have hd := sum_le_sum hdemand
  rw [sum_const,nsmul_eq_mul] at hd
  have hu : (∑ u ∈ S.biUnion mark, w u) = ∑ A ∈ S, ∑ u ∈ mark A, w u :=
    sum_biUnion (fun A hA B hB hne => hpriv A hA B hB hne)
  rw [← hu] at hd
  exact hd.trans ((sum_le_sum_of_subset_of_nonneg hcover (fun u hu _ => hw u hu)).trans hsupply)

#print axioms marked_gap_weight_lower
#print axioms marked_members_weight_upper

end Erdos272.Nonstarred
