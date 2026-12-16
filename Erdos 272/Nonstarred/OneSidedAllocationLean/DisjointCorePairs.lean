import Nonstarred.OneSidedAllocationLean.CoreResidueCount

namespace Erdos272.Nonstarred

open Finset

def outsideCoreAt (S : Finset (Finset ℕ)) (P : Finset ℕ → Finset ℕ) (z : ℕ) :
    Finset (Finset ℕ) := S.filter fun A => z ∈ A \ P A

def insideCoreAt (S : Finset (Finset ℕ)) (P : Finset ℕ → Finset ℕ) (z : ℕ) :
    Finset (Finset ℕ) := S.filter fun A => z ∈ P A

def orderedDisjointCorePairs (S : Finset (Finset ℕ)) (P : Finset ℕ → Finset ℕ) :
    Finset (Finset ℕ × Finset ℕ) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ Disjoint (P p.1) (P p.2)

theorem disjoint_core_pair_upper {n : ℕ} {F S : Finset (Finset ℕ)} (hF : Admissible n F)
    (hS : S ⊆ F) (P : Finset ℕ → Finset ℕ) :
    (orderedDisjointCorePairs S P).card ≤ ∑ z ∈ Icc 1 n,
      (2*(outsideCoreAt S P z).card*(insideCoreAt S P z).card+(outsideCoreAt S P z).card^2) := by
  classical
  let G := Icc 1 n
  let O := outsideCoreAt S P
  let I := insideCoreAt S P
  let V := fun z => (O z ×ˢ I z) ∪ (I z ×ˢ O z) ∪ (O z ×ˢ O z)
  have hsub : orderedDisjointCorePairs S P ⊆ G.biUnion V := by
    intro p hp
    obtain ⟨hs,hne,hdis⟩ := mem_filter.mp hp
    obtain ⟨hA,hB⟩ := mem_product.mp hs
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr
      (nonemptyAP_ne_empty (hF.1.1.2 p.1 (hS hA) p.2 (hS hB) hne))
    obtain ⟨hzA,hzB⟩ := mem_inter.mp hz
    have hzG : z ∈ G := mem_Icc.mpr (hF.1.1.1 p.1 (hS hA) _ hzA)
    refine mem_biUnion.mpr ⟨z,hzG,?_⟩
    by_cases h₁ : z ∈ P p.1
    · have h₂ : z ∉ P p.2 := fun hh => (disjoint_left.mp hdis) h₁ hh
      exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨hA,h₁⟩,mem_filter.mpr ⟨hB,mem_sdiff.mpr ⟨hzB,h₂⟩⟩⟩))
    · by_cases h₂ : z ∈ P p.2
      · exact mem_union_left _ (mem_union_left _ (mem_product.mpr
          ⟨mem_filter.mpr ⟨hA,mem_sdiff.mpr ⟨hzA,h₁⟩⟩,mem_filter.mpr ⟨hB,h₂⟩⟩))
      · exact mem_union_right _ (mem_product.mpr
          ⟨mem_filter.mpr ⟨hA,mem_sdiff.mpr ⟨hzA,h₁⟩⟩,mem_filter.mpr ⟨hB,mem_sdiff.mpr ⟨hzB,h₂⟩⟩⟩)
  have hsum := (card_le_card hsub).trans card_biUnion_le
  apply hsum.trans
  apply sum_le_sum
  intro z _
  have h := (card_union_le (O z ×ˢ I z ∪ I z ×ˢ O z) (O z ×ˢ O z)).trans
    (add_le_add_right (card_union_le (O z ×ˢ I z) (I z ×ˢ O z)) _)
  rw [card_product,card_product,card_product] at h
  change (V z).card ≤ 2*(O z).card*(I z).card+(O z).card^2
  convert h using 1
  ring

theorem core_incidence_sum {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (G : Finset κ)
    (F : ι → Finset κ) (hF : ∀ A ∈ S, F A ⊆ G) :
    (∑ z ∈ G, (S.filter fun A => z ∈ F A).card) = ∑ A ∈ S, (F A).card := by
  classical
  have he : ∀ z, (S.filter fun A => z ∈ F A).card = ∑ A ∈ S, if z ∈ F A then 1 else 0 := by
    intro z
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  congr 1
  ext z
  simp only [mem_filter]
  exact ⟨And.right,fun h => ⟨hF A hA h,h⟩⟩

theorem disjoint_core_pair_bound_from_outside_multiplicity {n : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (P : Finset ℕ → Finset ℕ)
    {U K h : ℝ} (hU : 0 ≤ U)
    (hP : ∀ A ∈ S, P A ⊆ A) (hin : ∀ A ∈ S, ((P A).card : ℝ) ≤ K)
    (hout : ∀ A ∈ S, ((A \ P A).card : ℝ) ≤ h)
    (hmult : ∀ z ∈ Icc 1 n, ((outsideCoreAt S P z).card : ℝ) ≤ U) :
    ((orderedDisjointCorePairs S P).card : ℝ) ≤ (S.card : ℝ)*U*(2*K+h) := by
  let G := Icc 1 n
  let O := fun z => ((outsideCoreAt S P z).card : ℝ)
  let I := fun z => ((insideCoreAt S P z).card : ℝ)
  have h : ((orderedDisjointCorePairs S P).card : ℝ) ≤
      ∑ z ∈ G, (2*O z*I z+(O z)^2) := by
    dsimp only [G,O,I]
    exact_mod_cast disjoint_core_pair_upper hF hS P
  have hbd : (∑ z ∈ G, (2*O z*I z+(O z)^2)) ≤ ∑ z ∈ G, (2*U*I z+U*O z) := by
    apply sum_le_sum
    intro z hz
    have hz' : O z ≤ U := hmult z hz
    have h₁ := mul_le_mul_of_nonneg_right hz' (show 0 ≤ 2*I z by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hz' (show 0 ≤ O z by positivity)
    nlinarith only [h₁,h₂]
  have hG {A : Finset ℕ} (hA : A ∈ S) : A ⊆ G := fun x hx =>
    mem_Icc.mpr (hF.1.1.1 A (hS hA) x hx)
  have heO : (∑ z ∈ G, O z) = ∑ A ∈ S, ((A \ P A).card : ℝ) := by
    dsimp [O,outsideCoreAt]
    exact_mod_cast core_incidence_sum S G (fun A => A \ P A) (fun A hA => sdiff_subset.trans (hG hA))
  have heI : (∑ z ∈ G, I z) = ∑ A ∈ S, ((P A).card : ℝ) := by
    dsimp [I,insideCoreAt]
    exact_mod_cast core_incidence_sum S G P (fun A hA => (hP A hA).trans (hG hA))
  have he : (∑ z ∈ G, (2*U*I z+U*O z)) =
      2*U*(∑ z ∈ G, I z)+U*(∑ z ∈ G, O z) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
  rw [he,heO,heI] at hbd
  have ha := sum_le_sum hin
  have hb := sum_le_sum hout
  simp only [sum_const,nsmul_eq_mul] at ha hb
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*U by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb hU
  nlinarith only [h,hbd,h₁,h₂]

#print axioms disjoint_core_pair_upper
#print axioms disjoint_core_pair_bound_from_outside_multiplicity

end Erdos272.Nonstarred
