import N15.Support

open scoped BigOperators

namespace Erdos272.N15

private def exampleMasks : List Nat :=
  [5, 7, 15, 17, 21, 31, 63, 65, 73, 85, 127, 255, 257, 273, 340, 341, 508, 510, 511,
   585, 1020, 1022, 1023, 1364, 1365, 2044, 2046, 2047, 4092, 4094, 4095, 4161, 4369,
   4681, 5460, 5461, 8188, 8190, 8191, 8197, 8209, 8257, 8449, 8532, 16389, 16401,
   16449, 16641, 16724]

private def exampleFamily : Finset Nat := exampleMasks.toFinset

private def weight (a : Nat) : Int :=
  if a ∈ [1365, 4094, 5460, 8191] then 1 else
  if a ∈ [1364, 4095, 5461, 8190] then -1 else 0

private def exampleEntry (a t : Nat) : Int := if contained t a then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem maximalityCheck :
    let rel := apFromTable 15 (apLookup 15)
    (List.range (2^15)).all (fun a => a == 0 || exampleMasks.contains a ||
      exampleMasks.any (fun b => !rel (a &&& b))) = true := by native_decide

private theorem exampleMaximal : MaximalValid 15 exampleFamily := by
  classical
  intro G hG hsub
  refine Finset.Subset.antisymm ?_ hsub
  intro a ha
  have hscan := maximalityCheck
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, apFromTable_eq] at hscan
  have h := hscan a (List.mem_range.mpr (hG.1 a ha).2)
  by_contra hmiss
  have hone := h.resolve_left (fun h => h.elim (Nat.ne_of_gt (hG.1 a ha).1)
    (fun he => hmiss (List.mem_toFinset.mpr (List.contains_iff_mem.mp he))))
  obtain ⟨b, hb, hbad⟩ := List.any_eq_true.mp hone
  have hbF : b ∈ exampleFamily := List.mem_toFinset.mpr hb
  have hne : a ≠ b := fun h => hmiss (h.symm ▸ hbF)
  rw [Bool.not_eq_true', Bool.eq_false_iff] at hbad
  exact hbad (hG.2 a ha b (hsub hbF) hne)

private theorem exampleNonstar : ¬ Starred 15 exampleFamily := by
  have h : ∀ i : Fin 15, ∃ a ∈ exampleFamily, contained (2^i.val) a = false := by native_decide
  rintro ⟨i, hi⟩
  obtain ⟨a, ha, hb⟩ := h i
  rw [hi a ha] at hb
  contradiction

private theorem exampleNoExceptional : ¬ Exceptional exampleFamily := by
  have h : ∀ a ∈ exceptionalMasks, ¬ a.toFinset ⊆ exampleFamily := by native_decide
  rintro ⟨a, ha, hs⟩
  exact h a ha hs

private theorem exampleNoNine : ¬ ForcedNine 15 exampleFamily := by
  have h : ∀ a : Fin 7, ¬ (nineAnchors a.val).toFinset ⊆ exampleFamily := by native_decide
  rintro ⟨a, ha, hs⟩
  exact h ⟨a, by omega⟩ hs

private theorem exampleEightCores : (coveredSeven exampleFamily).card = 8 := by
  let cores := (apMasks 15 7).filter fun c => exampleMasks.any (contained c)
  have he : coveredSeven exampleFamily = cores.toFinset := by
    ext c
    simp only [coveredSeven, Finset.mem_filter, List.mem_toFinset, cores, List.mem_filter,
      List.any_eq_true, exampleFamily]
  rw [he]
  native_decide

private theorem exampleDependence (t : Nat) (ht : t ∈ positiveFeatures.toFinset) :
    ∑ a ∈ exampleFamily, (weight a : ℝ) * incidenceRow a t = 0 := by
  have hz : ∀ t ∈ positiveFeatures.toFinset,
      ∑ a ∈ exampleFamily, weight a * exampleEntry a t = 0 := by native_decide
  have hcast (a : Nat) : (exampleEntry a t : ℝ) = incidenceRow a t := by
    by_cases h : contained t a <;> simp [exampleEntry, incidenceRow, h]
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero, hcast] using
    congrArg (fun z : Int => (z : ℝ)) (hz t ht)

/-- Nonstarredness, maximality and absence of the two anchors alone do not imply full row rank. -/
theorem high_core_rank_obstruction :
    ∃ F : Finset Nat, Valid 15 F ∧ MaximalValid 15 F ∧ ¬ Starred 15 F ∧
      ¬ Exceptional F ∧ ¬ ForcedNine 15 F ∧ F.card = 49 ∧ (coveredSeven F).card = 8 ∧
      ∃ w : Nat → ℝ, (∃ a ∈ F, w a ≠ 0) ∧
        ∀ t ∈ positiveFeatures.toFinset, ∑ a ∈ F, w a * incidenceRow a t = 0 := by
  refine ⟨exampleFamily, ?_, exampleMaximal, exampleNonstar, exampleNoExceptional,
    exampleNoNine, by native_decide, exampleEightCores, fun a => (weight a : ℝ), ?_, exampleDependence⟩
  · unfold Valid
    native_decide
  · refine ⟨8191, by native_decide, ?_⟩
    have h : weight 8191 = 1 := by decide
    simp [h]

end Erdos272.N15

#print axioms Erdos272.N15.high_core_rank_obstruction
