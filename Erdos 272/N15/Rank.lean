import N15.Kernel
import Optional.RowSubstitution

open scoped BigOperators

namespace Erdos272.N15

noncomputable def coveredSeven (F : Finset Nat) : Finset Nat := by
  classical
  exact (apMasks 15 7).toFinset.filter fun c => ∃ a ∈ F, contained c a = true

private noncomputable def activePositive (F : Finset Nat) : Finset Nat := by
  classical
  exact positiveFeatures.toFinset.filter fun p => ∃ a ∈ F, contained p a = true

private theorem contained_trans {a b c : Nat} (hab : contained a b = true)
    (hbc : contained b c = true) : contained a c = true := by
  simp only [contained, beq_iff_eq] at *
  calc
    a &&& c = (a &&& b) &&& c := by rw [hab]
    _ = a &&& (b &&& c) := Nat.and_assoc ..
    _ = a := by rw [hbc, hab]

private theorem longAP_covers_four : ∀ p ∈ (apMasks 15 11 ++ apMasks 15 15),
    4 ≤ ((apMasks 15 7).toFinset.filter fun c => contained c p = true).card := by
  native_decide

private theorem subcore_subset_covered {F : Finset Nat} {p a : Nat}
    (ha : a ∈ F) (hpa : contained p a = true) :
    ((apMasks 15 7).toFinset.filter fun c => contained c p = true) ⊆ coveredSeven F := by
  classical
  intro c hc
  obtain ⟨hc, hcp⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨hc, a, ha, contained_trans hcp hpa⟩

private theorem longAP_cannot_be_covered {F : Finset Nat} (hcores : (coveredSeven F).card ≤ 3)
    {p a : Nat} (hp : p ∈ apMasks 15 11 ++ apMasks 15 15) (ha : a ∈ F) (hpa : contained p a = true) :
    False := by
  have h := (longAP_covers_four p hp).trans (Finset.card_le_card (subcore_subset_covered ha hpa))
  omega

private theorem activePositive_card_le {F : Finset Nat} (hcores : (coveredSeven F).card ≤ 3) :
    (activePositive F).card ≤ 109 := by
  classical
  have hsub : activePositive F ⊆ insert 0 ((apMasks 15 2).toFinset ∪ coveredSeven F) := by
    intro p hp
    obtain ⟨hp, a, ha, hpa⟩ := Finset.mem_filter.mp hp
    have hp' := List.mem_toFinset.mp hp
    simp only [positiveFeatures, List.flatMap_cons, List.flatMap_nil, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | htwo | hseven | hlong | hlong
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr htwo))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hseven, a, ha, hpa⟩))
    · exact (longAP_cannot_be_covered hcores (List.mem_append_left _ hlong) ha hpa).elim
    · exact (longAP_cannot_be_covered hcores (List.mem_append_right _ hlong) ha hpa).elim
  have htwo : (apMasks 15 2).toFinset.card = 105 := by native_decide
  have hu := Finset.card_union_le (apMasks 15 2).toFinset (coveredSeven F)
  have hi := Finset.card_insert_le 0 ((apMasks 15 2).toFinset ∪ coveredSeven F)
  have h := Finset.card_le_card hsub
  omega

set_option maxHeartbeats 0 in
theorem oversized_few_cores_has_AP_dependence {F : Finset Nat} (hv : Valid 15 F)
    (hlarge : 110 ≤ F.card) (hcores : (coveredSeven F).card ≤ 3) :
    ∃ v : F → ℝ, v ≠ 0 ∧
      rowCombination
        (fun (a : F) (j : Fin positiveFeatures.length) => incidenceRow a.val (positiveFeatures.get j)) v = 0 ∧
      (∀ a : F, isAP 15 a.val = false → v a = 0) ∧
      rowCombination
        (fun (a : F) (j : Fin negativeFeatures.length) => incidenceRow a.val (negativeFeatures.get j)) v = 0 := by
  classical
  let T := activePositive F
  let f := rowCombination (fun (a : F) (t : T) => incidenceRow a.val t.val)
  have hnot : ¬Function.Injective f := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi, Fintype.card_coe] at h
    have ht := activePositive_card_le hcores
    change F.card ≤ (activePositive F).card at h
    omega
  unfold Function.Injective at hnot
  push_neg at hnot
  obtain ⟨x, y, hxy, hne⟩ := hnot
  let v := x - y
  have hvsmall : f v = 0 := by simp [v, hxy]
  have hvpos : rowCombination
      (fun (a : F) (j : Fin positiveFeatures.length) => incidenceRow a.val (positiveFeatures.get j)) v = 0 := by
    funext j
    let t := positiveFeatures.get j
    by_cases ht : t ∈ T
    · exact congrFun hvsmall ⟨t, ht⟩
    · apply Finset.sum_eq_zero
      intro a _
      have hf : contained t a.val = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        exact ht (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem positiveFeatures j), a.val, a.property, hc⟩)
      change v a * incidenceRow a.val t = 0
      simp [incidenceRow, hf]
  exact ⟨v, sub_ne_zero.mpr hne, hvpos, dependence_supported_on_AP hv v hvpos⟩

private def oddAPs : List Nat := apMasks 15 5 ++ apMasks 15 9

private def basis : Finset Nat := (positiveFeatures ++ negativeFeatures).toFinset

private theorem classify_AP : ∀ a ∈ allAPs 15, a ∈ basis ∨ a ∈ oddAPs ∨
    4 ≤ ((apMasks 15 7).toFinset.filter fun c => contained c a = true).card := by
  native_decide

theorem ap_member_basis_or_five_nine {F : Finset Nat} {a : Nat} (ha : a ∈ F)
    (hap : isAP 15 a = true) (hcores : (coveredSeven F).card ≤ 3) :
    a ∈ (positiveFeatures ++ negativeFeatures).toFinset ∨ a ∈ apMasks 15 5 ++ apMasks 15 9 := by
  rcases classify_AP a (List.contains_iff_mem.mp hap) with hb | ho | hfour
  · exact Or.inl hb
  · exact Or.inr ho
  · have h := hfour.trans (Finset.card_le_card (subcore_subset_covered ha (by simp [contained])))
    omega

set_option maxHeartbeats 0 in
theorem oversized_few_cores_has_five_nine_dependence {F : Finset Nat} (hv : Valid 15 F)
    (hlarge : 110 ≤ F.card) (hcores : (coveredSeven F).card ≤ 3) :
    ∃ w : Nat → ℝ,
      (∀ t ∈ (positiveFeatures ++ negativeFeatures).toFinset, ∑ a ∈ F, w a * incidenceRow a t = 0) ∧
      (∀ a ∈ F, isAP 15 a = false → w a = 0) ∧
      ∃ a ∈ F, a ∈ apMasks 15 5 ++ apMasks 15 9 ∧ w a ≠ 0 := by
  classical
  obtain ⟨v, hvnz, hvpos, hvap, hvneg⟩ := oversized_few_cores_has_AP_dependence hv hlarge hcores
  let w : Nat → ℝ := fun a => if ha : a ∈ F then v ⟨a, ha⟩ else 0
  have hw (a : F) : w a.val = v a := dif_pos a.property
  have hsum (t : Nat) (ht : t ∈ basis) : ∑ (a : F), v a * incidenceRow a.val t = 0 := by
    rcases List.mem_append.mp (List.mem_toFinset.mp ht) with hp | hn
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
      exact congrFun hvpos j
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hn
      exact congrFun hvneg j
  have hcoeff (t : Nat) (ht : t ∈ basis) : ∑ a ∈ F, w a * incidenceRow a t = 0 := by
    rw [← Finset.sum_attach]
    simpa only [hw, ← Finset.univ_eq_attach] using hsum t ht
  refine ⟨w, hcoeff, fun a ha h => (dif_pos ha).trans (hvap ⟨a, ha⟩ h), ?_⟩
  by_contra! hnone
  have hout (a : Nat) (ha : a ∈ F) (hb : a ∉ basis) : w a = 0 := by
    cases hp : isAP 15 a with
    | false => exact (dif_pos ha).trans (hvap ⟨a, ha⟩ hp)
    | true => exact hnone a ha ((ap_member_basis_or_five_nine ha hp hcores).resolve_left hb)
  let B := F.filter (fun a => a ∈ basis)
  have hB (t : Nat) (ht : t ∈ B) : ∑ a ∈ B, w a * incidenceRow a t = 0 := by
    calc
      _ = ∑ a ∈ F, w a * incidenceRow a t := by
        rw [show B = F.filter (fun a => a ∈ basis) from rfl, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases h : a ∈ basis
        · simp [h]
        · simp [h, hout a ha h]
      _ = 0 := hcoeff t (Finset.mem_filter.mp ht).2
  apply hvnz
  funext a
  change v a = 0
  rw [← hw a]
  by_cases h : a.val ∈ basis
  · exact incidence_coordinates_unique B w hB a.val (Finset.mem_filter.mpr ⟨a.property, h⟩)
  · exact hout a.val a.property h

end Erdos272.N15

#print axioms Erdos272.N15.oversized_few_cores_has_AP_dependence

#print axioms Erdos272.N15.oversized_few_cores_has_five_nine_dependence
