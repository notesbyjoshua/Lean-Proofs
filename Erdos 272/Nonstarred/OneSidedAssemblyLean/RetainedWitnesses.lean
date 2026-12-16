import Nonstarred.OneSidedAssemblyLean.ClassTwoActual
import Nonstarred.OneSidedAssemblyLean.ClassSixActual
import Nonstarred.OneSidedAllocationLean.DeleteEndpointPairs
import Nonstarred.OneSidedAssemblyLean.APCatalogue

namespace Erdos272.Nonstarred

open Finset

noncomputable def retainedOneSidedNonAPs (c L R : ℕ) (F E : Finset (Finset ℕ)) :
    Finset (Finset ℕ) :=
  let S := rootedMembers (crookedMembers F) c
  (S \ endpointDefectMembers S c L R) \ E

theorem retained_private_pair_catalogue {n c L R : ℕ} {F E : Finset (Finset ℕ)} {B C : Finset ℕ}
    (hF : Admissible n F) (hc : c < L) (hLR : L ≤ R)
    (hB : ∀ x ∈ B, L ≤ x) (hCF : C ∈ F) (hCc : c ∉ C) (hCR : ∀ x ∈ C, x ≤ R)
    (hE : ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c) :
    ∃ Q : Finset (ℕ × ℕ), ∃ owner : ℕ × ℕ → Finset ℕ,
      Q.card = (retainedOneSidedNonAPs c L R F E).card ∧
      (∀ q ∈ Q, 1 ≤ q.1 ∧ q.1 ≤ R ∧ q.1 < q.2 ∧ q.2 ≤ n ∧
        q.1 ≠ c ∧ L < q.2 ∧ q.2 ≠ R) ∧
      (∀ q ∈ Q, ¬ CoveredByRootedAP F c {q.1,q.2}) ∧
      ∀ q ∈ Q, c < q.1 → q.1 ≤ L → R < q.2 →
        owner q ∈ F ∧ c ∈ owner q ∧ q.1 ∈ owner q ∧
        ((owner q ∩ Icc q.1 q.2 = {q.1,q.2}) ∨
          ¬ NonemptyAP (owner q ∩ Icc q.1 q.2)) := by
  classical
  let S := retainedOneSidedNonAPs c L R F E
  have hsub : S ⊆ rootedMembers (crookedMembers F) c := sdiff_subset.trans sdiff_subset
  have hd {A : Finset ℕ} (hA : A ∈ S) {u v : ℕ} (h : RootPairDefect A c u v) :
      u ≠ L ∧ v ≠ L ∧ u ≠ R ∧ v ≠ R :=
    survives_endpoint_deletion (mem_sdiff.mp hA).1 h
  obtain ⟨p,hinj,hp⟩ := selected_one_sided_private_pairs hF hsub hB hc
    (fun A hA => hE A (hsub hA) (mem_sdiff.mp hA).2)
    (fun A hA _ _ ht => hd hA ht)
  let Q := S.image p
  have hpre (q : ℕ × ℕ) (hq : q ∈ Q) : ∃ A ∈ S, p A = q := mem_image.mp hq
  have hex (q : ℕ × ℕ) : ∃ A, q ∈ Q → A ∈ S ∧ p A = q := by
    by_cases hq : q ∈ Q
    · obtain ⟨A,hA,he⟩ := hpre q hq
      exact ⟨A,fun _ => ⟨hA,he⟩⟩
    · exact ⟨∅,fun h => (hq h).elim⟩
  choose owner ho using hex
  have hAF {A : Finset ℕ} (hA : A ∈ S) : A ∈ F :=
    (mem_filter.mp (mem_filter.mp (hsub hA)).1).1
  have hh {q : ℕ × ℕ} (hq : q ∈ Q) := hp _ (ho q hq).1
  have hdata {q : ℕ × ℕ} (hq : q ∈ Q) : q ∈ oneSidedEligible (owner q) c L R ∧
      ¬ CoveredByRootedAP F c {q.1,q.2} ∧
      ∀ r ∈ oneSidedEligible (owner q) c L R,
        oneSidedPriority n L R q.1 q.2 ≤ oneSidedPriority n L R r.1 r.2 := by
    simpa only [(ho q hq).2] using hh hq
  have hy {q : ℕ × ℕ} (hq : q ∈ Q) :=
    (mem_filter.mp (hdata hq).1).2
  refine ⟨Q,owner,card_image_of_injOn hinj,?_,fun _ hq => (hdata hq).2.1,?_⟩
  · intro q hq
    obtain ⟨hdef,hL,_,_,_,hR⟩ := hy hq
    have hA := hAF (ho q hq).1
    have h₁ := (hF.1.1.1 _ hA q.1 (root_pair_defect_subset hdef (by simp))).1
    have h₂ := (hF.1.1.1 _ hA q.2 (root_pair_defect_subset hdef (by simp))).2
    have hle := selected_pair_not_both_outside (R := R) hLR (hc.le.trans hLR) hCc hCR
      (admissible_pair_meets hF hA hCF) (fun _ hx => mem_Icc.mpr (hF.1.1.1 _ hA _ hx))
      hdef (hdata hq).2.2 (fun _ _ ht => hd (ho q hq).1 ht)
    exact ⟨h₁,hle,hdef.1,h₂,(root_pair_defect_distinct hdef).1,hL,hR⟩
  · intro q hq hci hiL hRq
    have hdef := (hy hq).1
    have hA := hAF (ho q hq).1
    have hcA : c ∈ owner q := root_pair_defect_subset hdef (by simp)
    have hxA : q.1 ∈ owner q := root_pair_defect_subset hdef (by simp)
    have hyA : q.2 ∈ owner q := root_pair_defect_subset hdef (by simp)
    have h₂ := (hF.1.1.1 _ hA _ hyA).2
    refine ⟨hA,hcA,hxA,?_⟩
    by_cases hl : 3 ≤ (owner q ∩ Icc q.1 q.2).card
    · exact Or.inr (selected_qx_restriction_no_long_ap hci hiL hLR hRq h₂ hdef (hdata hq).2.2
        (fun _ _ ht => hd (ho q hq).1 ht) hl)
    · apply Or.inl
      have hsub' : ({q.1,q.2} : Finset ℕ) ⊆ owner q ∩ Icc q.1 q.2 := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with he | he
        · exact he.symm ▸ mem_inter.mpr ⟨hxA,mem_Icc.mpr ⟨le_rfl,hdef.1.le⟩⟩
        · exact he.symm ▸ mem_inter.mpr ⟨hyA,mem_Icc.mpr ⟨hdef.1.le,le_rfl⟩⟩
      apply (eq_of_subset_of_card_le hsub' ?_).symm
      rw [card_pair hdef.1.ne]
      omega

#print axioms retained_private_pair_catalogue

end Erdos272.Nonstarred
