import Nonstarred.RefinedCountingLean.HittingCatalogue
import Nonstarred.CenterCountsLean.PairDeletion

namespace Erdos272.Nonstarred

open Finset

def RootPairDefect (A : Finset ℕ) (c x y : ℕ) : Prop :=
  x < y ∧ ∃ a b z, DefectiveTriple A a b z ∧ ({c,x,y} : Finset ℕ) = {a,b,z}

theorem root_pair_defect_subset {A : Finset ℕ} {c x y : ℕ}
    (h : RootPairDefect A c x y) : ({c,x,y} : Finset ℕ) ⊆ A := by
  obtain ⟨_,a,b,z,hdef,he⟩ := h
  rw [he]
  intro s hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact hdef.2.2.1
  · exact hdef.2.2.2.1
  · exact hdef.2.2.2.2.1

theorem root_pair_defect_distinct {A : Finset ℕ} {c x y : ℕ}
    (h : RootPairDefect A c x y) : x ≠ c ∧ y ≠ c := by
  obtain ⟨hxy,a,b,z,hdef,he⟩ := h
  have ht : ({a,b,z} : Finset ℕ).card = 3 := by
    rw [card_insert_of_not_mem (by simp [hdef.1.ne,(hdef.1.trans hdef.2.1).ne]),
      card_pair hdef.2.1.ne]
  constructor
  · intro hx
    subst x
    rw [← he,insert_idem,card_pair hxy.ne] at ht
    omega
  · intro hy
    subst y
    rw [← he, show ({c,x,c} : Finset ℕ) = {x,c} by ext t; simp [or_comm,or_left_comm],card_pair hxy.ne] at ht
    omega

theorem root_pair_defect_private {n c x y : ℕ} {F : Finset (Finset ℕ)}
    {A B : Finset ℕ} (hF : SetValid n F) (hA : A ∈ F) (hB : B ∈ F)
    (h : RootPairDefect A c x y) (hsub : ({c,x,y} : Finset ℕ) ⊆ B) : A = B := by
  by_contra he
  obtain ⟨_,a,b,z,hdef,ht⟩ := h
  rw [ht] at hsub
  exact defectiveTriple_private hF hA hB he hdef ⟨hsub (by simp),hsub (by simp),hsub (by simp)⟩

private theorem private_pair_not_covered {n c x y : ℕ} {F : Finset (Finset ℕ)}
    {A : Finset ℕ} (hF : Admissible n F) (hA : A ∈ F) (hNA : ¬ NonemptyAP A)
    (h : RootPairDefect A c x y) : ¬ CoveredByRootedAP F c {x,y} := by
  rintro ⟨B,hB,hAP,hsub⟩
  exact hNA ((root_pair_defect_private hF.1.1 hA hB h hsub).symm ▸ hAP)

theorem hitting_defect_has_ordered_pair {A B : Finset ℕ} {c L : ℕ}
    (hB : ∀ b ∈ B, L ≤ b) (hc : c < L) (h : hittingDefect A B c) :
    ∃ x y, RootPairDefect A c x y ∧ L ≤ y := by
  obtain ⟨a,b,z,hdef,hc',u,hu⟩ := h
  obtain ⟨huT,huB⟩ := mem_inter.mp hu
  have hu' := hB u huB
  simp only [mem_insert,mem_singleton] at hc' huT
  rcases hc' with rfl | rfl | rfl
  · refine ⟨b,z,⟨hdef.2.1,c,b,z,hdef,rfl⟩,?_⟩
    rcases huT with rfl | rfl | rfl <;> have := hdef.2.1 <;> omega
  · refine ⟨a,z,⟨hdef.1.trans hdef.2.1,a,c,z,hdef,insert_comm _ _ _⟩,?_⟩
    rcases huT with rfl | rfl | rfl <;> have := hdef.1 <;> have := hdef.2.1 <;> omega
  · refine ⟨a,b,⟨hdef.1,a,b,c,hdef,?_⟩,?_⟩
    · ext t
      simp only [mem_insert,mem_singleton]
      tauto
    · rcases huT with rfl | rfl | rfl <;> have := hdef.1 <;> omega

def oneSidedPriority (n L R x y : ℕ) : ℕ :=
  (if x ≤ R ∧ L < x ∨ y ≤ R then 0 else if x ≤ L then 1 else 2)*(n+1)+(y-x)

noncomputable def oneSidedEligible (A : Finset ℕ) (c L R : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (A ×ˢ A).filter fun p => RootPairDefect A c p.1 p.2 ∧ L < p.2 ∧
    p.1 ≠ L ∧ p.2 ≠ L ∧ p.1 ≠ R ∧ p.2 ≠ R

theorem selected_one_sided_private_pairs {n c L R : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hF : Admissible n F) (hS : S ⊆ rootedMembers (crookedMembers F) c)
    (hB : ∀ b ∈ B, L ≤ b) (hc : c < L)
    (hhit : ∀ A ∈ S, hittingDefect A B c)
    (hdel : ∀ A ∈ S, ∀ x y, RootPairDefect A c x y →
      x ≠ L ∧ y ≠ L ∧ x ≠ R ∧ y ≠ R) :
    ∃ p : Finset ℕ → ℕ × ℕ, Set.InjOn p (↑S : Set (Finset ℕ)) ∧
      ∀ A ∈ S, p A ∈ oneSidedEligible A c L R ∧
        ¬ CoveredByRootedAP F c { (p A).1,(p A).2 } ∧
        ∀ q ∈ oneSidedEligible A c L R,
          oneSidedPriority n L R (p A).1 (p A).2 ≤ oneSidedPriority n L R q.1 q.2 := by
  classical
  have hex (A : Finset ℕ) : ∃ p : ℕ × ℕ, A ∈ S → p ∈ oneSidedEligible A c L R ∧
      ∀ q ∈ oneSidedEligible A c L R,
        oneSidedPriority n L R p.1 p.2 ≤ oneSidedPriority n L R q.1 q.2 := by
    by_cases hA : A ∈ S
    · obtain ⟨x,y,hdef,hy⟩ := hitting_defect_has_ordered_pair hB hc (hhit A hA)
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hdel A hA x y hdef
      have hxy : (x,y) ∈ oneSidedEligible A c L R := by
        apply mem_filter.mpr
        exact ⟨mem_product.mpr ⟨root_pair_defect_subset hdef (by simp),
          root_pair_defect_subset hdef (by simp)⟩,hdef,by omega,h₁,h₂,h₃,h₄⟩
      obtain ⟨p,hp,hm⟩ := exists_min_image (oneSidedEligible A c L R)
        (fun q => oneSidedPriority n L R q.1 q.2) ⟨_,hxy⟩
      exact ⟨p,fun _ => ⟨hp,hm⟩⟩
    · exact ⟨(0,0),fun h => (hA h).elim⟩
  choose p hp using hex
  have hmem {A : Finset ℕ} (hA : A ∈ S) : A ∈ F ∧ ¬ NonemptyAP A :=
    mem_filter.mp (mem_filter.mp (hS hA)).1
  have hdef {A : Finset ℕ} (hA : A ∈ S) :
      RootPairDefect A c (p A).1 (p A).2 := (mem_filter.mp (hp A hA).1).2.1
  refine ⟨p,?_,fun A hA => ⟨(hp A hA).1,
    private_pair_not_covered hF (hmem hA).1 (hmem hA).2 (hdef hA),(hp A hA).2⟩⟩
  intro A hA D hD he
  change p A = p D at he
  exact root_pair_defect_private hF.1.1 (hmem hA).1 (hmem hD).1 (hdef hA)
    (he.symm ▸ root_pair_defect_subset (hdef hD))

#print axioms selected_one_sided_private_pairs

end Erdos272.Nonstarred
