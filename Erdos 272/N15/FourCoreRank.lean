import N15.SizedRank
import N15.TightRank

open scoped BigOperators

namespace Erdos272.N15

noncomputable def fourCoreFeatures (F : Finset Nat) : Finset Nat :=
  insert 0 ((apMasks 15 2).toFinset ∪ coveredSeven F)

private theorem coveredSeven_sub {F : Finset Nat} :
    coveredSeven F ⊆ (apMasks 15 7).toFinset := Finset.filter_subset _ _

private theorem pair_core_disjoint :
    Disjoint (apMasks 15 2).toFinset (apMasks 15 7).toFinset := by native_decide

private theorem zero_not_core_or_pair :
    0 ∉ ((apMasks 15 2).toFinset ∪ (apMasks 15 7).toFinset) := by native_decide

private theorem fourCoreFeatures_card {F : Finset Nat} (hfour : (coveredSeven F).card = 4) :
    (fourCoreFeatures F).card = 110 := by
  have hdis := pair_core_disjoint.mono_right (coveredSeven_sub (F := F))
  have hzero : 0 ∉ ((apMasks 15 2).toFinset ∪ coveredSeven F) := by
    intro hz
    apply zero_not_core_or_pair
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hz).imp id
      (fun h => coveredSeven_sub (F := F) h))
  rw [fourCoreFeatures, Finset.card_insert_of_not_mem hzero, Finset.card_union_of_disjoint hdis, hfour]
  native_decide

private theorem feature_split :
    positiveFeatures = 0 :: (apMasks 15 2 ++ apMasks 15 7 ++ apMasks 15 11 ++ apMasks 15 15) := by
  native_decide

private theorem fourCoreFeatures_sub {F : Finset Nat} :
    fourCoreFeatures F ⊆ positiveFeatures.toFinset := by
  intro b hb
  simp only [fourCoreFeatures, Finset.mem_insert, Finset.mem_union] at hb
  rw [feature_split, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_append, List.mem_append]
  rcases hb with rfl | hp | hc
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Or.inl (Or.inl (List.mem_toFinset.mp hp))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_toFinset.mp (coveredSeven_sub hc)))))

private theorem containment_trans {a b c : Nat} (hab : contained a b = true)
    (hbc : contained b c = true) : contained a c = true := by
  simp only [contained, beq_iff_eq] at *
  calc
    a &&& c = (a &&& b) &&& c := by rw [hab]
    _ = a &&& (b &&& c) := Nat.and_assoc ..
    _ = a := by rw [hbc, hab]

private theorem longAP_has_five_cores : ∀ b ∈ apMasks 15 11 ++ apMasks 15 15,
    5 ≤ ((apMasks 15 7).toFinset.filter fun c => contained c b = true).card := by native_decide

private theorem fourCoreFeatures_omitted_zero {F : Finset Nat} (hfour : (coveredSeven F).card = 4)
    {b a : Nat} (hb : b ∈ positiveFeatures) (hm : b ∉ fourCoreFeatures F) (ha : a ∈ F) :
    contained b a = false := by
  rw [Bool.eq_false_iff]
  intro hba
  have noLong (hl : b ∈ apMasks 15 11 ++ apMasks 15 15) : False := by
    have hl := longAP_has_five_cores b hl
    have hs : ((apMasks 15 7).toFinset.filter fun c => contained c b = true) ⊆ coveredSeven F := by
      intro c hc
      obtain ⟨hc, hcb⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hc, a, ha, containment_trans hcb hba⟩
    have hc := hl.trans (Finset.card_le_card hs)
    omega
  apply hm
  simp only [fourCoreFeatures, Finset.mem_insert, Finset.mem_union]
  rw [feature_split, List.mem_cons, List.mem_append, List.mem_append, List.mem_append] at hb
  rcases hb with h | (((hp | hc) | h11) | h15)
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_toFinset.mpr hp))
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, a, ha, hba⟩))
  · exact (noLong (List.mem_append_left _ h11)).elim
  · exact (noLong (List.mem_append_right _ h15)).elim

private theorem positiveFeatures_nodup : positiveFeatures.Nodup := by native_decide

private theorem sum_nodup_list (L : List Nat) (h : L.Nodup) (f : Nat → ℝ) :
    (∑ j : Fin L.length, f (L.get j)) = ∑ x ∈ L.toFinset, f x := by
  simp only [List.get_eq_getElem, Fin.sum_univ_fun_getElem]
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons, ih ht, List.toFinset_cons, Finset.sum_insert]
    exact fun hm => ha (List.mem_toFinset.mp hm)

private theorem fourCore_rank {F : Finset Nat} (hv : Valid 15 F) (hm : MaximalValid 15 F)
    (hstar : ¬ Starred 15 F) (hE : ¬ Exceptional F) (hN : ¬ ForcedNine 15 F)
    (hlarge : 110 ≤ F.card) (hfour : (coveredSeven F).card = 4) :
    Function.Injective (rowCombination
      (fun (a : F) (j : fourCoreFeatures F) => incidenceRow a.val j.val)) := by
  intro u v h
  apply fullRowRank110 hv hm hstar hE hN hlarge
  funext j
  let b := positiveFeatures.get j
  change (∑ a : F, u a * incidenceRow a.val b) = ∑ a : F, v a * incidenceRow a.val b
  by_cases hb : b ∈ fourCoreFeatures F
  · exact congrFun h ⟨b,hb⟩
  · have hz (a : F) : incidenceRow a.val b = 0 := by
      have he : contained b a.val = false :=
        fourCoreFeatures_omitted_zero hfour (List.get_mem positiveFeatures j) hb a.property
      simp only [incidenceRow, he, Bool.false_eq_true, if_false]
    simp only [hz, mul_zero, Finset.sum_const_zero]

private theorem fourCore_gram {F : Finset Nat} (hv : Valid 15 F) (hfour : (coveredSeven F).card = 4)
    (a b : F) :
    (∑ j : fourCoreFeatures F, incidenceRow a.val j.val * incidenceRow b.val j.val) -
      (∑ k : Fin negativeFeatures.length,
        incidenceRow a.val (negativeFeatures.get k) * incidenceRow b.val (negativeFeatures.get k)) =
      if a = b then incidenceKernel positiveFeatures negativeFeatures a.val else 0 := by
  classical
  simp only [incidenceRow_product]
  have hs :
      (∑ j : fourCoreFeatures F, incidenceRow (a.val &&& b.val) j.val) =
        ∑ j : Fin positiveFeatures.length, incidenceRow (a.val &&& b.val) (positiveFeatures.get j) := by
    rw [sum_nodup_list _ positiveFeatures_nodup]
    calc
      _ = ∑ j ∈ fourCoreFeatures F, incidenceRow (a.val &&& b.val) j := by
        rw [Finset.univ_eq_attach, Finset.sum_attach]
      _ = _ := by
        apply Finset.sum_subset fourCoreFeatures_sub
        intro j hj hn
        have hz := fourCoreFeatures_omitted_zero hfour (List.mem_toFinset.mp hj) hn a.property
        simp only [incidenceRow, contained_and, hz, Bool.false_and, Bool.false_eq_true, if_false]
  rw [hs]
  change incidenceKernel positiveFeatures negativeFeatures (a.val &&& b.val) = _
  by_cases he : a = b
  · simp [he]
  · rw [if_neg he]
    have hap := hv.2 a.val a.property b.val b.property (fun h => he (Subtype.ext h))
    have hpos : 0 < a.val &&& b.val := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, show isAP 15 0 = false by decide] at hap
      cases hap
    have hlt : a.val &&& b.val < 2^15 := lt_of_le_of_lt Nat.and_le_left (hv.1 a.val a.property).2
    exact (kernel_properties hpos hlt).2.mpr hap

/-- For exactly four covered cores, every column direction yields a linear necessary inequality. -/
theorem fourCore_direction_bound {F : Finset Nat} (hv : Valid 15 F) (hm : MaximalValid 15 F)
    (hstar : ¬ Starred 15 F) (hE : ¬ Exceptional F) (hN : ¬ ForcedNine 15 F)
    (hlarge : 110 ≤ F.card) (hfour : (coveredSeven F).card = 4)
    (u : fourCoreFeatures F → ℝ) :
    let P := fun (a : F) (j : fourCoreFeatures F) => incidenceRow a.val j.val
    let g := fun (a : F) => incidenceKernel positiveFeatures negativeFeatures a.val
    let norm := ∑ j, (u j)^2
    norm ≤ ∑ a, if g a = 0 then if directionValue P u a = 0 then 0 else norm
      else (directionValue P u a)^2 / g a := by
  classical
  intro P g norm
  have hi := fourCore_rank hv hm hstar hE hN hlarge hfour
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi, Module.finrank_self, mul_one, Fintype.card_coe,
    fourCoreFeatures_card hfour] at hc
  have heq : Fintype.card F = Fintype.card (fourCoreFeatures F) := by
    simp only [Fintype.card_coe, fourCoreFeatures_card hfour]
    omega
  refine rank_tight_direction_with_zero_rows P g u heq hi
    (fun a => (kernel_properties (hv.1 a.val a.property).1 (hv.1 a.val a.property).2).1) ?_
  exact signed_gram_energy P (fun a k => incidenceRow a.val (negativeFeatures.get k)) g (fourCore_gram hv hfour)

end Erdos272.N15

#print axioms Erdos272.N15.fourCore_direction_bound
