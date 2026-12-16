import Nonstarred.RefinedTailLean.CenterSelection
import Nonstarred.NearStarLean.RootedWitness

namespace Erdos272.Nonstarred

open Finset

def CoveredByRootedAP (F : Finset (Finset ℕ)) (c : ℕ) (S : Finset ℕ) : Prop :=
  ∃ A ∈ F, NonemptyAP A ∧ insert c S ⊆ A

theorem rooted_crooked_pair_charges {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) :
    ∃ Q ⊆ (noncentralGround n c).powersetCard 2,
      Q.card = (rootedMembers (crookedMembers F) c).card ∧
      ∀ S ∈ Q, ¬ CoveredByRootedAP F c S := by
  classical
  let H := rootedMembers (crookedMembers F) c
  have hchoice : ∀ A, ∃ x y z, A ∈ H → DefectiveTriple A x y z ∧ c ∈ ({x,y,z} : Finset ℕ) := by
    intro A
    by_cases hA : A ∈ H
    · obtain ⟨hn,hc⟩ := mem_filter.mp hA
      obtain ⟨x,y,z,hdef,hmem⟩ := rooted_defective_triple (mem_filter.mp hn).2 hc
      exact ⟨x,y,z,fun _ => ⟨hdef,by simpa using hmem⟩⟩
    · exact ⟨0,0,0,fun h => (hA h).elim⟩
  choose x y z hdef using hchoice
  let T := fun A : Finset ℕ => ({x A,y A,z A} : Finset ℕ)
  let S := fun A => (T A).erase c
  have hT {A : Finset ℕ} (hA : A ∈ H) : T A ⊆ A := by
    have hd := (hdef A hA).1
    intro u hu
    simp only [T,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hd.2.2.1
    · exact hd.2.2.2.1
    · exact hd.2.2.2.2.1
  have hAF {A : Finset ℕ} (hA : A ∈ H) : A ∈ F := (mem_filter.mp (mem_filter.mp hA).1).1
  have hrecover {A : Finset ℕ} (hA : A ∈ H) : insert c (S A) = T A :=
    insert_erase (hdef A hA).2
  have hprivate {A B : Finset ℕ} (hA : A ∈ H) (hB : B ∈ F) (hsub : T A ⊆ B) :
      A = B := by
    by_cases h : A = B
    · exact h
    exact False.elim (defectiveTriple_private hF.1.1 (hAF hA) hB h (hdef A hA).1
      ⟨hsub (by simp [T]),hsub (by simp [T]),hsub (by simp [T])⟩)
  refine ⟨H.image S,?_,?_,?_⟩
  · intro W hW
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hW
    have hd := (hdef A hA).1
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro u hu
      obtain ⟨hne,hu⟩ := mem_erase.mp hu
      exact mem_erase.mpr ⟨hne,mem_Icc.mpr (hF.1.1.1 A (hAF hA) u (hT hA hu))⟩
    · have hsize : (T A).card = 3 := by
        simp only [T]
        rw [card_insert_of_not_mem (by simp [hd.1.ne,(hd.1.trans hd.2.1).ne]),
          card_pair hd.2.1.ne]
      dsimp only [S]
      rw [card_erase_of_mem (hdef A hA).2,hsize]
  · apply card_image_of_injOn
    intro A hA B hB he
    apply hprivate hA (hAF hB)
    change S A = S B at he
    rw [← hrecover hA,he,hrecover hB]
    exact hT hB
  · intro W hW hcover
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hW
    obtain ⟨B,hB,hAP,hinc⟩ := hcover
    rw [hrecover hA] at hinc
    have he := hprivate hA hB hinc
    exact (mem_filter.mp (mem_filter.mp hA).1).2 (he.symm ▸ hAP)

#print axioms rooted_crooked_pair_charges

end Erdos272.Nonstarred
