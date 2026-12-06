import N15.SizedRank
import N15.RankDeficitEnergy

open scoped BigOperators

namespace Erdos272.N15

abbrev PositiveColumn := Fin positiveFeatures.length

noncomputable def activeIncidence (F : Finset Nat) (C : Finset PositiveColumn)
    (a : F) (j : C) : ℝ := incidenceRow a.val (positiveFeatures.get j.val)

noncomputable def kernelDiagonal (F : Finset Nat) (a : F) : ℝ :=
  incidenceKernel positiveFeatures negativeFeatures a.val

private theorem active_gram {F : Finset Nat} (valid : Valid 15 F) (C : Finset PositiveColumn)
    (omitted : ∀ j ∉ C, ∀ a : F, contained (positiveFeatures.get j) a.val = false)
    (a b : F) :
    (∑ j : C, activeIncidence F C a j * activeIncidence F C b j) -
      (∑ k : Fin negativeFeatures.length,
        incidenceRow a.val (negativeFeatures.get k) * incidenceRow b.val (negativeFeatures.get k)) =
      if a = b then kernelDiagonal F a else 0 := by
  classical
  simp only [activeIncidence, incidenceRow_product]
  have hsum : (∑ j : C, incidenceRow (a.val &&& b.val) (positiveFeatures.get j.val)) =
      ∑ j : PositiveColumn, incidenceRow (a.val &&& b.val) (positiveFeatures.get j) := by
    calc
      _ = ∑ j ∈ C, incidenceRow (a.val &&& b.val) (positiveFeatures.get j) := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach C (fun j => incidenceRow (a.val &&& b.val) (positiveFeatures.get j))
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ C)
        intro j _ hj
        simp only [incidenceRow, contained_and, omitted j hj a, Bool.false_and, Bool.false_eq_true, if_false]
  rw [hsum]
  change incidenceKernel positiveFeatures negativeFeatures (a.val &&& b.val) = _
  by_cases he : a = b
  · simp [he, kernelDiagonal]
  · rw [if_neg he]
    have hap := valid.2 a.val a.property b.val b.property (fun h => he (Subtype.ext h))
    have hpos : 0 < a.val &&& b.val := by
      apply Nat.pos_of_ne_zero
      intro hzero
      rw [hzero, show isAP 15 0 = false by decide] at hap
      cases hap
    have hlt : a.val &&& b.val < 2^15 := lt_of_le_of_lt Nat.and_le_left (valid.1 a.val a.property).2
    exact (kernel_properties hpos hlt).2.mpr hap

private theorem active_rank {F : Finset Nat} (valid : Valid 15 F) (maximal : MaximalValid 15 F)
    (nonstar : ¬ Starred 15 F) (noExceptional : ¬ Exceptional F) (noNine : ¬ ForcedNine 15 F)
    (large : 110 ≤ F.card) (C : Finset PositiveColumn)
    (omitted : ∀ j ∉ C, ∀ a : F, contained (positiveFeatures.get j) a.val = false) :
    Function.Injective (rowCombination (activeIncidence F C)) := by
  intro u v h
  apply fullRowRank110 valid maximal nonstar noExceptional noNine large
  funext j
  by_cases hj : j ∈ C
  · exact congrFun h ⟨j,hj⟩
  · change (∑ a : F, u a * incidenceRow a.val (positiveFeatures.get j)) =
      ∑ a : F, v a * incidenceRow a.val (positiveFeatures.get j)
    have hz (a : F) : incidenceRow a.val (positiveFeatures.get j) = 0 := by
      simp only [incidenceRow, omitted j hj a, Bool.false_eq_true, if_false]
    simp only [hz, mul_zero, Finset.sum_const_zero]

/-- A certified positive-definite comparison contradicts an insufficient column budget. -/
theorem rank_certificate_bound {F : Finset Nat} (valid : Valid 15 F) (maximal : MaximalValid 15 F)
    (nonstar : ¬ Starred 15 F) (noExceptional : ¬ Exceptional F) (noNine : ¬ ForcedNine 15 F)
    (large : 110 ≤ F.card) (C : Finset PositiveColumn)
    (omitted : ∀ j ∉ C, ∀ a : F, contained (positiveFeatures.get j) a.val = false)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : ι → C → ℝ) (budget : Nat)
    (columns : C.card ≤ 110 + budget) (lo : ι → ℝ) (cross : ι → ι → ℝ)
    (vanishes : ∀ i (a : F), isAP 15 a.val = true → directionValue (activeIncidence F C) (U i) a = 0)
    (diag : ∀ i, lo i ≤ residualEntry (activeIncidence F C) (kernelDiagonal F) U i i)
    (offdiag : ∀ i j, i ≠ j → |residualEntry (activeIncidence F C) (kernelDiagonal F) U i j| ≤ cross i j)
    (positive : ∀ x : ι → ℝ, x ≠ 0 →
      0 < ∑ i, ∑ j, |x i| * |x j| * (if i = j then lo i else -cross i j)) :
    Fintype.card ι ≤ budget := by
  classical
  let P := activeIncidence F C
  let d := kernelDiagonal F
  have hkernel (a : F) := (kernel_properties (valid.1 a.val a.property).1 (valid.1 a.val a.property).2)
  have rank := active_rank valid maximal nonstar noExceptional noNine large C omitted
  have he := LinearMap.finrank_range_of_inj rank
  simp only [Module.finrank_pi, Module.finrank_self, mul_one, Fintype.card_coe] at he
  have hbudget : Fintype.card C ≤ Module.finrank ℝ (LinearMap.range (rowCombination P)) + budget := by
    change Fintype.card C ≤ Module.finrank ℝ (LinearMap.range (rowCombination (activeIncidence F C))) + budget
    rw [Fintype.card_coe, he]
    omega
  exact rank_deficit_of_comparison P d U budget lo cross hbudget (fun a => (hkernel a).1)
    (signed_gram_energy P (fun a k => incidenceRow a.val (negativeFeatures.get k)) d
      (active_gram valid C omitted)) (fun i a hz => vanishes i a ((hkernel a).2.mp hz)) diag offdiag positive

/-- The integer replay can bound a signed moment using a rounded-up reciprocal. -/
theorem scaled_reciprocal_bound {scale kernel weight evaluation : ℝ}
    (positive : 0 < kernel) (rounded : scale ≤ weight * kernel) (nonnegative : 0 ≤ evaluation) :
    scale * (evaluation / kernel) ≤ weight * evaluation := by
  calc
    scale * (evaluation / kernel) = (scale / kernel) * evaluation := by ring
    _ ≤ weight * evaluation := mul_le_mul_of_nonneg_right ((div_le_iff₀ positive).mpr rounded) nonnegative

private theorem scaled_moment_upper {I : Type*} [Fintype I] {scale : ℝ}
    (kernel weight moment : I → ℝ) (positive : 0 ≤ scale)
    (kernel_nonneg : ∀ a, 0 ≤ kernel a) (weight_nonneg : ∀ a, 0 ≤ weight a)
    (rounded : ∀ a, 0 < kernel a → scale ≤ weight a * kernel a) :
    (∑ a, scale * (moment a / kernel a)) ≤ ∑ a, weight a * max (moment a) 0 := by
  apply Finset.sum_le_sum
  intro a _
  rcases eq_or_lt_of_le (kernel_nonneg a) with hzero | hpos
  · simp only [← hzero, div_zero, mul_zero]
    exact mul_nonneg (weight_nonneg a) (le_max_right ..)
  · have hpoint := scaled_reciprocal_bound hpos (rounded a hpos) (le_max_right (moment a) 0)
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_left (moment a) 0) (kernel_nonneg a)) positive).trans hpoint

/-- Splitting a rounded workspace bound by sign gives the off-diagonal residual envelope. -/
theorem scaled_residual_bounds {I : Type*} [Fintype I] {scale gram upper lower : ℝ}
    (kernel weight moment : I → ℝ) (positive : 0 ≤ scale)
    (kernel_nonneg : ∀ a, 0 ≤ kernel a) (weight_nonneg : ∀ a, 0 ≤ weight a)
    (rounded : ∀ a, 0 < kernel a → scale ≤ weight a * kernel a)
    (poscap : (∑ a, weight a * max (moment a) 0) ≤ upper)
    (negcap : (∑ a, weight a * max (-moment a) 0) ≤ lower) :
    scale * gram - upper ≤ scale * (gram - ∑ a, moment a / kernel a) ∧
      |scale * (gram - ∑ a, moment a / kernel a)| ≤
        max |scale * gram + lower| |scale * gram - upper| := by
  have hp := (scaled_moment_upper kernel weight moment positive kernel_nonneg weight_nonneg rounded).trans poscap
  have hn := (scaled_moment_upper kernel weight (fun a => -moment a)
    positive kernel_nonneg weight_nonneg rounded).trans negcap
  simp only [neg_div, mul_neg, Finset.sum_neg_distrib] at hn
  rw [mul_sub, Finset.mul_sum]
  exact ⟨sub_le_sub_left hp _, residual_interval_abs (by linarith) hp⟩

end Erdos272.N15

#print axioms Erdos272.N15.rank_certificate_bound
#print axioms Erdos272.N15.scaled_reciprocal_bound
#print axioms Erdos272.N15.scaled_residual_bounds
