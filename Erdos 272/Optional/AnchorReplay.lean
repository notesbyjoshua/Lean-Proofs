import Optional.AnchorRules
import AnchorCompute

namespace ErdosReplay
open Erdos272

private theorem checkAnchorCertificate_sound {n k : Nat} (t : AnchorCertificate) {rel : Nat → Bool}
    (hrel : ∀ x, rel x = isAP n x) {A P : List Nat} {F : Finset Nat}
    (hc : checkAnchorCertificate n k rel t A P = true)
    (hv : Valid n F) (hn : ¬ Starred n F) (ha : A.toFinset ⊆ F)
    (hp : F \ A.toFinset ⊆ P.toFinset) :
    F.card < k := by
  have card_eq := Finset.card_sdiff_add_card_eq_card ha
  have hA := List.toFinset_card_le A
  induction t generalizing A P with
  | size =>
    have h : A.length + P.length < k := by simpa [checkAnchorCertificate] using hc
    have hcard := (Finset.card_le_card hp).trans (List.toFinset_card_le P)
    omega
  | color C =>
    simp only [checkAnchorCertificate, Bool.and_eq_true, decide_eq_true_eq,
      List.isSublist_iff_sublist, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨hlen, hsub⟩, hind⟩ := hc
    have hcard := independentCover_bound (F \ A.toFinset) (validSubset hv Finset.sdiff_subset) C
      (fun a ha' => by
        have hmem := hsub.subset (List.mem_mergeSort.mpr (List.mem_toFinset.mp (hp ha')))
        obtain ⟨cls, hcls, hm⟩ := List.mem_flatten.mp (List.mem_mergeSort.mp hmem)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hcls
        exact ⟨i, List.mem_toFinset.mpr hm⟩)
      (fun i a ha' b hb' hn' => by
        simpa only [hrel] using
          (hind _ (List.get_mem C i) _ (List.mem_toFinset.mp ha') _
            (List.mem_toFinset.mp hb')).resolve_left hn')
    omega
  | common m =>
    simp only [checkAnchorCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨a, haf, havoid⟩ := nonstar_avoids hn ⟨m, hc.1⟩
    have hm : a ∈ A ++ P := by
      apply List.mem_append.mpr
      by_cases h : a ∈ A.toFinset
      · exact Or.inl (List.mem_toFinset.mp h)
      · exact Or.inr (List.mem_toFinset.mp (hp (Finset.mem_sdiff.mpr ⟨haf, h⟩)))
    have h := hc.2 a hm
    simp [havoid] at h
  | split v yes no ihYes ihNo =>
    simp only [checkAnchorCertificate, Bool.and_eq_true] at hc
    by_cases hvf : v ∈ F
    · have ha' : (v :: A).toFinset ⊆ F := by
        simpa using Finset.insert_subset_iff.mpr ⟨hvf, ha⟩
      apply ihYes hc.1.2 ha' ?_ (Finset.card_sdiff_add_card_eq_card ha') (List.toFinset_card_le _)
      intro a hx
      obtain ⟨haf, hai⟩ := Finset.mem_sdiff.mp hx
      have hnot : a ≠ v ∧ a ∉ A.toFinset := by simpa using hai
      apply List.mem_toFinset.mpr
      exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne hnot.1).mpr (List.mem_toFinset.mp
        (hp (Finset.mem_sdiff.mpr ⟨haf, hnot.2⟩))), by
          simpa only [hrel] using hv.2 v hvf a haf hnot.1.symm⟩
    · apply ihNo hc.2 ha ?_ card_eq hA
      intro a hx
      have hne : a ≠ v := fun he => hvf (he ▸ (Finset.mem_sdiff.mp hx).1)
      exact List.mem_toFinset.mpr ((List.mem_erase_of_ne hne).mpr (List.mem_toFinset.mp (hp hx)))

theorem verifyPackedAnchor_sound {s : AnchorSpec} {p a : Array Nat} {tree : String}
    (ha : anchors s = .ok a) (hc : verifyPackedAnchor s p tree = true)
    (F : Finset Nat) (hv : Valid s.n F) (hn : ¬ Starred s.n F)
    (hm : MinTwo s.n F) (hf : a.toList.toFinset ⊆ F) :
    F.card < target s.n := by
  simp only [verifyPackedAnchor, ha] at hc
  split at hc
  · contradiction
  · simp only [Bool.and_eq_true] at hc
    refine checkAnchorCertificate_sound _ (apFromTable_eq s.n) hc.2 hv hn hf ?_
    intro x hx
    obtain ⟨hxF, hxA⟩ := Finset.mem_sdiff.mp hx
    apply List.mem_toFinset.mpr
    simp only [anchorCandidates, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, List.contains_iff_mem, apFromTable_eq]
    refine ⟨(hv.1 x hxF).2, ⟨⟨(hv.1 x hxF).1, hm x hxF⟩, ?_⟩, ?_⟩
    · exact fun h => hxA (List.mem_toFinset.mpr (List.contains_iff_mem.mp h))
    · intro y hy
      exact hv.2 x hxF y (hf (List.mem_toFinset.mpr hy))
        (fun he => hxA (List.mem_toFinset.mpr (he.symm ▸ hy)))

end ErdosReplay
