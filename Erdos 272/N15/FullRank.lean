import N15.LongRows

open scoped BigOperators

namespace Erdos272.N15

def rankMasks : List Nat := [13, 10, 9, 5].flatMap (apMasks 15)

theorem rankMasks_nodup : rankMasks.Nodup := by native_decide

theorem ap_mem_basis_or_rankMasks {a : Nat} (ha : isAP 15 a = true) :
    a ∈ featureBasis ∨ a ∈ rankMasks := by
  have h : ∀ a ∈ allAPs 15, a ∈ featureBasis ∨ a ∈ rankMasks := by native_decide
  exact h a (List.contains_iff_mem.mp ha)

noncomputable def apMembers (F : Finset Nat) : Finset Nat :=
  F.filter fun a => isAP 15 a = true

theorem positive_dependence_coordinates {F : Finset Nat} (hv : Valid 15 F)
    (v : F → ℝ)
    (hP : rowCombination
      (fun (a : F) (j : Fin positiveFeatures.length) => incidenceRow a.val (positiveFeatures.get j)) v = 0) :
    ∃ w : Nat → ℝ, (∀ a : F, w a.val = v a) ∧
      (∀ b ∈ featureBasis,
        ∑ s ∈ apMembers F, w s * (fullRowCoefficient s b : ℝ) = 0) ∧
      (∀ a ∈ F, isAP 15 a = false → w a = 0) := by
  classical
  obtain ⟨hnonAP, hQ⟩ := dependence_supported_on_AP hv v hP
  let w : Nat → ℝ := fun a => if ha : a ∈ F then v ⟨a, ha⟩ else 0
  have hw (a : F) : w a.val = v a := dif_pos a.property
  have hz (a : Nat) (ha : a ∈ F) (h : isAP 15 a = false) : w a = 0 :=
    (hw ⟨a, ha⟩).trans (hnonAP ⟨a, ha⟩ h)
  have hsum (t : Nat) (ht : t ∈ featureBasis) :
      ∑ (a : F), v a * incidenceRow a.val t = 0 := by
    rcases List.mem_append.mp (List.mem_toFinset.mp ht) with hp | hn
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
      exact congrFun hP j
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hn
      exact congrFun hQ j
  have hsumF (t : Nat) (ht : t ∈ featureBasis) :
      ∑ a ∈ F, w a * incidenceRow a t = 0 := by
    rw [← Finset.sum_attach]
    simpa only [hw, ← Finset.univ_eq_attach] using hsum t ht
  refine ⟨w, hw, ?_, hz⟩
  apply full_ap_coordinate_cancellation F w
  intro t ht
  calc
    _ = ∑ a ∈ F, w a * incidenceRow a t := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      cases he : isAP 15 a
      · simp [he, hz a ha he]
      · simp [he]
    _ = 0 := hsumF t ht

theorem rank_support_nonempty {F : Finset Nat} {w : Nat → ℝ}
    (hcoords : ∀ b ∈ featureBasis, ∑ s ∈ apMembers F, w s * (fullRowCoefficient s b : ℝ) = 0)
    {a : Nat} (ha : a ∈ apMembers F) (hwa : w a ≠ 0) :
    ∃ s ∈ rankMasks, s ∈ apMembers F ∧ w s ≠ 0 := by
  classical
  by_contra! hempty
  have hzero (s : Nat) (hs : s ∈ apMembers F) (hb : s ∉ featureBasis) : w s = 0 :=
    hempty s ((ap_mem_basis_or_rankMasks (Finset.mem_filter.mp hs).2).resolve_left hb) hs
  by_cases hb : a ∈ featureBasis
  · have h := hcoords a hb
    rw [Finset.sum_eq_single_of_mem a ha (fun s hs hne => ?_), fullRowCoefficient_diagonal hb,
      if_pos rfl, mul_one] at h
    · exact hwa h
    · by_cases hsB : s ∈ featureBasis
      · rw [fullRowCoefficient_diagonal hsB, if_neg hne, mul_zero]
      · rw [hzero s hs hsB, zero_mul]
  · exact hwa (hzero a ha hb)

/-- A basis row with exactly one contributing active nonbasis row is a member. -/
theorem full_rank_forced_member {F : Finset Nat} {w : Nat → ℝ}
    (hcoords : ∀ b ∈ featureBasis, ∑ s ∈ apMembers F, w s * (fullRowCoefficient s b : ℝ) = 0)
    {u b : Nat} (hu : u ∈ apMembers F) (hb : b ∈ featureBasis)
    (hnz : w u * (fullRowCoefficient u b : ℝ) ≠ 0)
    (hunique : ∀ s ∈ apMembers F, s ∉ featureBasis → s ≠ u →
      w s * (fullRowCoefficient s b : ℝ) = 0) : b ∈ F := by
  classical
  by_contra hmissing
  have h := hcoords b hb
  have hf (s : Nat) (hs : s ∈ apMembers F) (hne : s ≠ u) :
      w s * (fullRowCoefficient s b : ℝ) = 0 := by
    by_cases hB : s ∈ featureBasis
    · have hne' : s ≠ b := fun he => hmissing (he ▸ (Finset.mem_filter.mp hs).1)
      rw [fullRowCoefficient_diagonal hB, if_neg hne', mul_zero]
    · exact hunique s hs hB hne
  rw [Finset.sum_eq_single_of_mem u hu hf] at h
  exact hnz h

end Erdos272.N15

#print axioms Erdos272.N15.positive_dependence_coordinates
#print axioms Erdos272.N15.rank_support_nonempty
#print axioms Erdos272.N15.full_rank_forced_member
