import Nonstarred.RefinedSieveLean.RefinedBound
import Nonstarred.RefinedSieveLean.RootedExtents
import Nonstarred.RefinedTailLean.CenterSelection

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem rooted_members_count_split {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) :
    (rootedMembers F c).card ≤ n-1+(rootedAPsAtLeastThree F c).card+
      (rootedMembers (crookedMembers F) c).card := by
  classical
  let H := rootedMembers F c
  let P := H.filter fun A => A.card = 2
  let A := rootedAPsAtLeastThree F c
  let N := rootedMembers (crookedMembers F) c
  let G := noncentralGround n c
  have hcover : H ⊆ P∪A∪N := by
    intro B hB
    obtain ⟨hBF,hcB⟩ := mem_filter.mp hB
    by_cases hP : B.card = 2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hB,hP⟩))
    by_cases hAP : NonemptyAP B
    · have h₀ := rooted_card_ge_two hF hBF
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hB,by omega,hAP⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hBF,hAP⟩,hcB⟩)
  have hP : P.card ≤ (G.powersetCard 1).card := by
    apply card_le_card_of_injOn (fun B => B.erase c)
    · intro B hB
      obtain ⟨hH,h₂⟩ := mem_filter.mp hB
      obtain ⟨hBF,hcB⟩ := mem_filter.mp hH
      refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hcB,h₂]⟩
      intro x hx
      obtain ⟨hne,hxB⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨hne,mem_Icc.mpr (hF.1.1.1 B hBF x hxB)⟩
    · intro B hB D hD h
      have hcB := (mem_filter.mp (mem_filter.mp hB).1).2
      have hcD := (mem_filter.mp (mem_filter.mp hD).1).2
      change B.erase c = D.erase c at h
      rw [← insert_erase hcB,← insert_erase hcD,h]
  have hG : G.card = n-1 := by
    dsimp [G,noncentralGround]
    rw [card_erase_of_mem hc,Nat.card_Icc]
    omega
  rw [card_powersetCard,Nat.choose_one_right,hG] at hP
  have h₁ := (card_le_card hcover).trans (card_union_le (P∪A) N)
  have h₂ := card_union_le P A
  change H.card ≤ n-1+A.card+N.card
  omega

theorem actual_rooted_window_loss_from_packing {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hpack : ((rootedMembers F c).card : ℝ) +
        ∑ d ∈ apSteps n, ((windowPrimitivePairs (rootedLeft n c F d) (rootedRight n c F d)).card : ℝ) ≤
      (n.choose 2 : ℝ)+∑ d ∈ apSteps n, ((rootedExtent n c F d : ℝ)^2/4+rootedExtent n c F d)) :
    ((rootedMembers F c).card : ℝ)+(53/1000 : ℝ)*
      (∑ d ∈ apSteps n, (rootedExtent n c F d : ℝ)^2) ≤
      (n.choose 2 : ℝ)+(354/100 : ℝ)*n*(1+Real.log n)+n := by
  apply rooted_window_loss_from_slots (apSteps n) (fun d => (rootedExtent n c F d : ℝ))
    (fun d => ((windowPrimitivePairs (rootedLeft n c F d) (rootedRight n c F d)).card : ℝ))
    (by simp [apSteps,Nat.card_Icc]) (actual_rooted_window_span hF hc) hpack
  intro d hd
  exact refined_window_sieve (rootedLeft n c F d) (rootedRight n c F d)

#print axioms rooted_members_count_split
#print axioms actual_rooted_window_loss_from_packing

end Erdos272.Nonstarred
