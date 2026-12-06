import Optional.SignedIncidence
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace Erdos272.N15

def positiveFeatures : List Nat := 0 :: ([2, 7, 11, 15].flatMap (apMasks 15))

def negativeFeatures : List Nat := [1, 3, 4, 6, 8, 12, 14].flatMap (apMasks 15)

private def entry (a b : Nat) : Int := if contained b a then 1 else 0

private def kernelInt (P Q : List Nat) (a : Nat) : Int :=
  (P.map (entry a)).sum - (Q.map (entry a)).sum

private def kernelCheck : Bool :=
  let P := positiveFeatures
  let Q := negativeFeatures
  let table := apLookup 15
  (List.range (2^15)).all fun a =>
    a == 0 || (let z := kernelInt P Q a
      decide (0 ≤ z) && ((z == 0) == apFromTable 15 table a))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem kernelCheck_ok : kernelCheck = true := by native_decide

private theorem kernel_cast (P Q : List Nat) (a : Nat) :
    incidenceKernel P Q a = (kernelInt P Q a : ℝ) := by
  have he (b : Nat) : (entry a b : ℝ) = incidenceRow a b := by
    by_cases hb : contained b a <;> simp [entry, incidenceRow, hb]
  unfold incidenceKernel kernelInt
  simp only [List.get_eq_getElem, Fin.sum_univ_fun_getElem, Int.cast_sub, Int.cast_list_sum,
    List.map_map, Function.comp_def, he]

theorem kernel_properties {a : Nat} (ha : 0 < a) (hb : a < 2^15) :
    0 ≤ incidenceKernel positiveFeatures negativeFeatures a ∧
      (incidenceKernel positiveFeatures negativeFeatures a = 0 ↔ isAP 15 a = true) := by
  have hscan := kernelCheck_ok
  unfold kernelCheck at hscan
  have h := List.all_eq_true.mp hscan a (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, apFromTable_eq] at h
  obtain ⟨hnonneg, hzero⟩ := h.resolve_left (Nat.ne_of_gt ha)
  rw [kernel_cast]
  refine ⟨by exact_mod_cast hnonneg, ?_⟩
  have he : (kernelInt positiveFeatures negativeFeatures a == 0) = isAP 15 a := hzero
  rw [← he, beq_iff_eq]
  exact_mod_cast (Iff.rfl : kernelInt positiveFeatures negativeFeatures a = 0 ↔ _)

theorem dependence_supported_on_AP {F : Finset Nat} (hv : Valid 15 F) (v : F → ℝ)
    (hP : rowCombination
      (fun (a : F) (j : Fin positiveFeatures.length) => incidenceRow a.val (positiveFeatures.get j)) v = 0) :
    (∀ a : F, isAP 15 a.val = false → v a = 0) ∧
      rowCombination
        (fun (a : F) (j : Fin negativeFeatures.length) => incidenceRow a.val (negativeFeatures.get j)) v = 0 := by
  have hdiag (a : Nat) (ha : a ∈ F) := (kernel_properties (hv.1 a ha).1 (hv.1 a ha).2).1
  have hzero (a : Nat) (ha : a < 2^15) (hap : isAP 15 a = true) :
      incidenceKernel positiveFeatures negativeFeatures a = 0 := by
    have hn : 0 < a := by
      by_contra! h
      have he := Nat.eq_zero_of_le_zero h
      subst a
      have hz : isAP 15 0 = false := by native_decide
      rw [hz] at hap
      contradiction
    exact (kernel_properties hn ha).2.mpr hap
  obtain ⟨hs, hQ⟩ := valid_incidence_support hv positiveFeatures negativeFeatures hdiag hzero v hP
  refine ⟨fun a ha => hs a ?_, hQ⟩
  obtain ⟨hn, he⟩ := kernel_properties (hv.1 a.val a.property).1 (hv.1 a.val a.property).2
  exact lt_of_le_of_ne hn (Ne.symm fun hz => Bool.false_ne_true (ha.symm.trans (he.mp hz)))

end Erdos272.N15

#print axioms Erdos272.N15.kernel_properties
#print axioms Erdos272.N15.dependence_supported_on_AP
