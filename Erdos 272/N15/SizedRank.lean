import N15.RankCatalogue
import N15.RankCapacityResults

open scoped BigOperators

namespace Erdos272.N15

theorem fullRowRank110 {F : Finset Nat} (hv : Valid 15 F) (hm : MaximalValid 15 F)
    (hstar : ¬ Starred 15 F) (hE : ¬ Exceptional F) (hN : ¬ ForcedNine 15 F)
    (hlarge : 110 ≤ F.card) :
    Function.Injective (rowCombination
      (fun (a : F) (j : Fin positiveFeatures.length) => incidenceRow a.val (positiveFeatures.get j))) := by
  intro u v huv
  by_contra hne
  let P := rowCombination
    (fun (a : F) (j : Fin positiveFeatures.length) => incidenceRow a.val (positiveFeatures.get j))
  have hz : P (u - v) = 0 := by
    change P u = P v at huv
    rw [map_sub, huv, sub_self]
  obtain ⟨A, hA, hs⟩ :=
    rankCatalogue_sound rankCatalogue_checked hv hm hstar hE hN (u - v) (sub_ne_zero.mpr hne) hz
  exact (not_lt_of_ge hlarge) (rankCatalogue_card hA hv hstar hs)

/-- The replay can omit positive features whose columns are zero on its candidate pool. -/
theorem fullRowRank110_omit_zero_columns {F : Finset Nat} (hv : Valid 15 F) (hm : MaximalValid 15 F)
    (hstar : ¬ Starred 15 F) (hE : ¬ Exceptional F) (hN : ¬ ForcedNine 15 F)
    (hlarge : 110 ≤ F.card) (columns : List Nat)
    (hzero : ∀ b ∈ positiveFeatures, b ∉ columns → ∀ a ∈ F, contained b a = false) :
    Function.Injective (rowCombination
      (fun (a : F) (j : Fin columns.length) => incidenceRow a.val (columns.get j))) := by
  intro u v h
  apply fullRowRank110 hv hm hstar hE hN hlarge
  funext j
  by_cases hj : positiveFeatures.get j ∈ columns
  · obtain ⟨k, hk⟩ := List.mem_iff_get.mp hj
    have he := congrFun h k
    change (∑ a : F, u a * incidenceRow a.val (columns.get k)) =
      ∑ a : F, v a * incidenceRow a.val (columns.get k) at he
    change (∑ a : F, u a * incidenceRow a.val (positiveFeatures.get j)) =
      ∑ a : F, v a * incidenceRow a.val (positiveFeatures.get j)
    simpa only [hk] using he
  · have hz (a : F) : incidenceRow a.val (positiveFeatures.get j) = 0 := by
      have he := hzero _ (List.get_mem positiveFeatures j) hj a.val a.property
      simp only [incidenceRow, he, Bool.false_eq_true, if_false]
    change (∑ a : F, u a * incidenceRow a.val (positiveFeatures.get j)) =
      ∑ a : F, v a * incidenceRow a.val (positiveFeatures.get j)
    simp only [hz, mul_zero, Finset.sum_const_zero]

end Erdos272.N15

#print axioms Erdos272.N15.fullRowRank110
#print axioms Erdos272.N15.fullRowRank110_omit_zero_columns
