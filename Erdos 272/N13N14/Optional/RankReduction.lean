import Optional.RankSupport
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace Erdos272

private def positiveFeatures (n : Nat) : List Nat :=
  0 :: (apMasks n 2 ++ apMasks n 7 ++ apMasks n 11)

private def negativeFeatures (n : Nat) : List Nat :=
  [1,3,4,6,8,12,14].flatMap (apMasks n)

private def kernelInt (P Q : List Nat) (a : Nat) : Int :=
  (P.map (incidence a)).sum - (Q.map (incidence a)).sum

private def checkKernel (n : Nat) : Bool :=
  let P := positiveFeatures n
  let Q := negativeFeatures n
  let table := apLookup n
  (List.range (2^n)).all fun a =>
    a == 0 || (let z := kernelInt P Q a
      decide (0 ≤ z) && ((z == 0) == apFromTable n table a))

set_option maxHeartbeats 0 in
private theorem kernel13 : checkKernel 13 = true := by native_decide

set_option maxHeartbeats 0 in
private theorem kernel14 : checkKernel 14 = true := by native_decide

private theorem kernel_cast (P Q : List Nat) (a : Nat) :
    incidenceKernel P Q a = (kernelInt P Q a : ℝ) := by
  have h (b : Nat) : (incidence a b : ℝ) = incidenceRow a b := by
    by_cases hb : contained b a <;> simp [incidence, incidenceRow, hb]
  unfold incidenceKernel kernelInt
  simp only [List.get_eq_getElem, Fin.sum_univ_fun_getElem, Int.cast_sub, Int.cast_list_sum,
    List.map_map, Function.comp_def, h]

private theorem kernel_properties {n a : Nat} (hn : n = 13 ∨ n = 14)
    (ha : 0 < a) (hb : a < 2^n) :
    0 ≤ incidenceKernel (positiveFeatures n) (negativeFeatures n) a ∧
      (incidenceKernel (positiveFeatures n) (negativeFeatures n) a = 0 ↔ isAP n a = true) := by
  have hc : checkKernel n = true := by
    rcases hn with rfl | rfl
    · exact kernel13
    · exact kernel14
  have h := List.all_eq_true.mp hc a (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, apFromTable_eq] at h
  obtain ⟨hnonneg, hzero⟩ := h.resolve_left (Nat.ne_of_gt ha)
  rw [kernel_cast]
  refine ⟨by exact_mod_cast hnonneg, ?_⟩
  have hz : (kernelInt (positiveFeatures n) (negativeFeatures n) a == 0) = (isAP n a) := hzero
  rw [← hz, beq_iff_eq]
  exact_mod_cast (Iff.rfl : kernelInt (positiveFeatures n) (negativeFeatures n) a = 0 ↔ _)

private noncomputable def activeFeatures (n : Nat) (F : Finset Nat) : Finset Nat :=
  insert 0 ((apMasks n 2).toFinset ∪ covered7 n F)

private theorem active_card {n : Nat} {F : Finset Nat} (hn : n = 13 ∨ n = 14) (hf : ¬ Four n F) :
    (activeFeatures n F).card ≤ n*(n-1)/2+4 := by
  have htwo : (apMasks n 2).toFinset.card = n*(n-1)/2 := by
    rcases hn with rfl | rfl <;> native_decide
  have hcard := Finset.card_insert_le 0 ((apMasks n 2).toFinset ∪ covered7 n F)
  have hu := Finset.card_union_le (apMasks n 2).toFinset (covered7 n F)
  have hs : (covered7 n F).card < 4 := Nat.lt_of_not_ge hf
  unfold activeFeatures
  omega

private theorem inactive_incidence {n t a : Nat} {F : Finset Nat}
    (hn : n = 13 ∨ n = 14) (hf : ¬ Four n F)
    (ha : a ∈ F) (ht : t ∈ positiveFeatures n) (hnot : t ∉ activeFeatures n F) :
    incidenceRow a t = 0 := by
  by_cases hc : contained t a = true
  · exfalso
    simp only [positiveFeatures, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | (ht | ht) | ht
    · exact hnot (Finset.mem_insert_self 0 _)
    · exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr ht)))
    · have hp : t ∈ covered7 n F := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, a, ha, hc⟩
      exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))
    · rcases hn with rfl | rfl
      · exact hf (four_of_eleven13 ha (List.mem_toFinset.mpr ht) hc)
      · exact hf (four_of_eleven14 ha (List.mem_toFinset.mpr ht) hc)
  · simp [incidenceRow, Bool.eq_false_iff.mpr hc]

private theorem features_split {n t : Nat} (ht : t ∈ fullFeatures n) :
    t ∈ positiveFeatures n ∨ t ∈ negativeFeatures n := by
  simp only [fullFeatures, positiveFeatures, negativeFeatures, List.mem_cons,
    List.mem_append, List.flatMap_cons, List.flatMap_nil, List.mem_nil_iff, or_false] at *
  tauto

set_option maxHeartbeats 0 in
private theorem oversized_contradiction {n : Nat} (hn : n = 13 ∨ n = 14)
    {F : Finset Nat} {exceptions : List (List Nat)} (hscan : rankSupportScan n exceptions = true)
    (hv : Valid n F) (hm : MaximalValid n F) (hstar : ¬ Starred n F)
    (hF : ¬ Four n F) (hN : ¬ ForcedNine n F)
    (hE : ∀ e ∈ exceptions, ¬ e.toFinset ⊆ F) :
    F.card ≤ n*(n-1)/2+4 := by
  classical
  let P := positiveFeatures n
  let Q := negativeFeatures n
  let T := activeFeatures n F
  let f := rowCombination (fun (a : F) (t : T) => incidenceRow a.val t.val)
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hvker
    have hvsmall := LinearMap.mem_ker.mp hvker
    have hp (t : Nat) (ht : t ∈ P) : ∑ a : F, v a * incidenceRow a.val t = 0 := by
      by_cases h : t ∈ T
      · exact congrFun hvsmall ⟨t, h⟩
      · exact Finset.sum_eq_zero (fun a _ => by rw [inactive_incidence hn hF a.property ht h, mul_zero])
    have hdiag (a : Nat) (ha : a ∈ F) : 0 ≤ incidenceKernel P Q a :=
      (kernel_properties hn (hv.1 a ha).1 (hv.1 a ha).2).1
    have hzero : ∀ a < 2^n, isAP n a = true → incidenceKernel P Q a = 0 := by
      intro a ha hac
      have hp : 0 < a := by
        by_contra h
        have he : a = 0 := by omega
        subst a
        rcases hn with rfl | rfl
        · contradiction
        · contradiction
      exact (kernel_properties hn hp ha).2.mpr hac
    have hP : rowCombination (fun (a : F) (j : Fin P.length) => incidenceRow a.val (P.get j)) v = 0 :=
      funext fun j => hp _ (List.get_mem P j)
    obtain ⟨hsupport, hQ⟩ := valid_incidence_support hv P Q hdiag hzero v hP
    let w : Nat → ℝ := fun a => if ha : a ∈ F then v ⟨a, ha⟩ else 0
    have hwF (a : F) : w a.val = v a := dif_pos a.property
    have hf (t : Nat) (ht : t ∈ fullFeatures n) : ∑ a : F, v a * incidenceRow a.val t = 0 := by
      rcases features_split ht with h | h
      · exact hp t h
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
        exact congrFun hQ i
    have hdep : ∀ t ∈ (fullFeatures n).toFinset,
        ∑ s ∈ F.filter (fun s => isAP n s = true), w s * incidenceRow s t = 0 := by
      intro t ht
      rw [Finset.sum_filter, ← Finset.sum_attach]
      simp only [hwF, ← Finset.univ_eq_attach]
      convert hf t (List.mem_toFinset.mp ht) using 1
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : isAP n a.val = true
      · simp [ha]
      · have h := kernel_properties hn (hv.1 a.val a.property).1 (hv.1 a.val a.property).2
        have hnz : incidenceKernel P Q a.val ≠ 0 := fun hEq => ha (h.2.mp hEq)
        have hva := hsupport a (lt_of_le_of_ne h.1 hnz.symm)
        simp [ha, hva]
    have hpred := ap_rows_independent_of_scan hn hscan hv hm hstar hF hN hE w hdep
    funext a
    by_cases ha : isAP n a.val = true
    · exact (hwF a).symm.trans (hpred a.val a.property ha)
    · have h := kernel_properties hn (hv.1 a.val a.property).1 (hv.1 a.val a.property).2
      exact hsupport a (lt_of_le_of_ne h.1 (fun hEq => ha (h.2.mp hEq.symm)))
  have hc := LinearMap.finrank_le_finrank_of_injective hinj
  unfold f at hc
  simp only [Module.finrank_pi, Fintype.card_coe] at hc
  exact hc.trans (active_card hn hF)

theorem rankReduction_of_scan {n : Nat} (hn : n = 13 ∨ n = 14) {exceptions : List (List Nat)}
    (hscan : rankSupportScan n exceptions = true) {F : Finset Nat}
    (hv : Valid n F) (hm : MaximalValid n F) (hS : ¬ Starred n F)
    (hbig : n*(n-1)/2+4 < F.card) :
    (∃ e ∈ exceptions, e.toFinset ⊆ F) ∨ ForcedNine n F ∨ Four n F := by
  classical
  by_cases he : ∃ e ∈ exceptions, e.toFinset ⊆ F
  · exact Or.inl he
  by_cases hN : ForcedNine n F
  · exact Or.inr (Or.inl hN)
  by_cases hF : Four n F
  · exact Or.inr (Or.inr hF)
  exact (not_lt_of_ge (oversized_contradiction hn hscan hv hm hS hF hN
    (fun e heL heF => he ⟨e, heL, heF⟩)) hbig).elim

end Erdos272
