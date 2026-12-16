import Nonstarred.OneSidedAllocationLean.PrivateCatalogue

namespace Erdos272.Nonstarred

open Finset

noncomputable def endpointDefectMembers (S : Finset (Finset ℕ)) (c L R : ℕ) : Finset (Finset ℕ) := by
  classical
  exact S.filter fun A => ∃ x y, RootPairDefect A c x y ∧
    (x = L ∨ y = L ∨ x = R ∨ y = R)

theorem endpoint_defect_members_count {n c L R : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hS : S ⊆ F) :
    (endpointDefectMembers S c L R).card ≤ 2*n := by
  classical
  let Z := endpointDefectMembers S c L R
  let G := noncentralGround n c
  have hex (A : Finset ℕ) : ∃ p : ℕ × ℕ, A ∈ Z →
      RootPairDefect A c p.1 p.2 ∧ (p.1 = L ∨ p.2 = L ∨ p.1 = R ∨ p.2 = R) := by
    by_cases hA : A ∈ Z
    · obtain ⟨x,y,hd,he⟩ := (mem_filter.mp hA).2
      exact ⟨(x,y),fun _ => ⟨hd,he⟩⟩
    · exact ⟨(0,0),fun h => (hA h).elim⟩
  choose p hp using hex
  let f := fun A => ({(p A).1,(p A).2} : Finset ℕ)
  let Q := Z.image f
  have hG {A : Finset ℕ} (hA : A ∈ Z) : A ∈ F := hS (mem_filter.mp hA).1
  have hQ : Q ⊆ G.powersetCard 2 := by
    intro P hP
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hP
    have hdef := (hp A hA).1
    have hne := root_pair_defect_distinct hdef
    refine mem_powersetCard.mpr ⟨?_,card_pair hdef.1.ne⟩
    intro t ht
    have htA : t ∈ A := root_pair_defect_subset hdef (mem_insert_of_mem ht)
    refine mem_erase.mpr ⟨?_,mem_Icc.mpr (hF.1.1.1 A (hG hA) t htA)⟩
    simp only [f,mem_insert,mem_singleton] at ht
    exact ht.elim (fun he => he.symm ▸ hne.1) (fun he => he.symm ▸ hne.2)
  have hhit : Q.filter (fun P => (P ∩ {L,R}).Nonempty) = Q := by
    apply filter_eq_self.mpr
    intro P hP
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hP
    rcases (hp A hA).2 with h | h | h | h
    · exact ⟨L,mem_inter.mpr ⟨by simp [f,h],by simp⟩⟩
    · exact ⟨L,mem_inter.mpr ⟨by simp [f,h],by simp⟩⟩
    · exact ⟨R,mem_inter.mpr ⟨by simp [f,h],by simp⟩⟩
    · exact ⟨R,mem_inter.mpr ⟨by simp [f,h],by simp⟩⟩
  have hinj : Set.InjOn f (↑Z : Set (Finset ℕ)) := by
    intro A hA B hB he
    change f A = f B at he
    apply root_pair_defect_private hF.1.1 (hG hA) (hG hB) (hp A hA).1
    have hs := root_pair_defect_subset (hp B hB).1
    change insert c (f A) ⊆ B
    rw [he]
    exact hs
  have h := two_endpoint_defective_charge_deletion (L := L) (R := R) hc hQ
  rw [hhit,show Q = Z.image f from rfl,card_image_of_injOn hinj] at h
  exact h

theorem survives_endpoint_deletion {S : Finset (Finset ℕ)} {A : Finset ℕ} {c L R x y : ℕ}
    (hA : A ∈ S \ endpointDefectMembers S c L R) (h : RootPairDefect A c x y) :
    x ≠ L ∧ y ≠ L ∧ x ≠ R ∧ y ≠ R := by
  classical
  obtain ⟨ha,hdel⟩ := mem_sdiff.mp hA
  have hh : ¬ (x = L ∨ y = L ∨ x = R ∨ y = R) := by
    intro he
    exact hdel (mem_filter.mpr ⟨ha,x,y,h,he⟩)
  simpa only [not_or] using hh

#print axioms endpoint_defect_members_count
#print axioms survives_endpoint_deletion

end Erdos272.Nonstarred
