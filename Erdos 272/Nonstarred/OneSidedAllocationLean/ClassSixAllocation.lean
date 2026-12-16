import Nonstarred.OneSidedAllocationLean.ClassSixJointSlots

namespace Erdos272.Nonstarred

open Finset

theorem gcd_slots_swap_card (U V : Finset ℕ) (c d : ℕ) :
    (gcdSlots U V c d).card = (gcdSlots V U c d).card := by
  have he : (gcdSlots U V c d).map (Equiv.prodComm ℕ ℕ).toEmbedding = gcdSlots V U c d := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      obtain ⟨hUV,hg⟩ := mem_filter.mp hq
      obtain ⟨hU,hV⟩ := mem_product.mp hUV
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hV,hU⟩,by simpa [Nat.gcd_comm] using hg⟩
    · intro hp
      obtain ⟨hUV,hg⟩ := mem_filter.mp hp
      obtain ⟨hV,hU⟩ := mem_product.mp hUV
      exact mem_map.mpr ⟨(p.2,p.1),mem_filter.mpr ⟨mem_product.mpr ⟨hU,hV⟩,
        by simpa [Nat.gcd_comm] using hg⟩,rfl⟩
  rw [← he,card_map]

theorem class_six_actual_rectangle_allocation {n c L r R a d : ℕ}
    {F : Finset (Finset ℕ)} {Q T : Finset (ℕ × ℕ)} {B : Finset ℕ}
    (hd : 0 < d) (ha₁ : 1 ≤ a) (ha : a ≤ c) (hcL : c ≤ L)
    (hLr : L ≤ r) (hrR : r ≤ R)
    (hQ : ∀ p ∈ Q, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 ≠ c ∧ L < p.2 ∧ p.2 ≤ R ∧
      (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d)
    (hT : T ⊆ Icc a c ×ˢ Ioc L r)
    (hpriv : ∀ p ∈ Q, ¬ CoveredByRootedAP F c {p.1,p.2})
    (hreal : ∀ p ∈ T, ∃ A ∈ F, NonemptyAP A ∧ c ∈ A ∧ p.1 ∈ A ∧ p.2 ∈ A ∧
      APWithStep A d)
    (hBF : B ∈ F) (hBc : c ∈ B) (hBr : r ∈ B) (hBd : APWithStep B d) :
    ((Q.card : ℝ)+T.card) ≤
      ((((c : ℝ)-(a-1 : ℕ))/d)+1)*((((r : ℝ)-L)/d)+1)+
      (gcdSlots (Ioc 0 (a-1)) (Ioc L r) c d).card+
      (gcdSlots (Ioc r R) (Ioc 0 (c-1) ∪ Ioc c r) c d).card+
      ((gcdSlots (Ioc r R) (Ioc r R) c d).filter fun p => p.1 < p.2).card := by
  let G := gcdSlots (Icc a c) (Ioc L r) c d
  let V := gcdSlots (Ioc 0 (a-1)) (Ioc L r) c d
  let W := gcdSlots (Ioc 0 (c-1) ∪ Ioc c r) (Ioc r R) c d
  let Z := (gcdSlots (Ioc r R) (Ioc r R) c d).filter fun p => p.1 < p.2
  let P := Q ∩ G
  have hleft : ∀ p ∈ Q, p.2 ≤ r → p.1 < c := by
    intro p hp hy
    have hq := hQ p hp
    exact initial_strip_witness_must_start_left (n := n) hBF hd hBd hBc ⟨r,hBr,hy⟩
      hq.2.1.le (hq.2.2.2.2.2.symm ▸ dvd_rfl) (hpriv p hp)
  have hcover := class_six_witness_region_cover hcL hLr hrR ha hQ hleft
  have hsub : Q ⊆ (P ∪ V) ∪ (W ∪ Z) := by
    intro p hp
    rcases mem_union.mp (hcover hp) with hl | hr
    · rcases mem_union.mp hl with hg | hv
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hp,hg⟩))
      · exact mem_union_left _ (mem_union_right _ hv)
    · exact mem_union_right _ hr
  have hQcard : Q.card ≤ P.card+V.card+W.card+Z.card := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have h₁ := card_union_le P V
    have h₂ := card_union_le W Z
    omega
  have he : Icc a c = Ioc (a-1) c := by
    ext t
    simp only [mem_Icc,mem_Ioc]
    omega
  have hp : P ⊆ gcdSlots (Ioc (a-1) c) (Ioc L r) c d := by
    rw [← he]
    exact inter_subset_right
  have ht : T ⊆ Ioc (a-1) c ×ˢ Ioc L r := by rwa [← he]
  have hJoint := class_six_joint_endpoint_slots (n := n) hd (show a-1 ≤ c by omega) hLr hp ht
    (fun p h => hpriv p (mem_inter.mp h).1) hreal
  have hcast : (Q.card : ℝ) ≤ P.card+V.card+W.card+Z.card := by exact_mod_cast hQcard
  have hswap : W.card = (gcdSlots (Ioc r R) (Ioc 0 (c-1) ∪ Ioc c r) c d).card := gcd_slots_swap_card _ _ _ _
  rw [hswap] at hcast
  dsimp only [V,Z] at hcast
  linarith only [hcast,hJoint]

#print axioms class_six_actual_rectangle_allocation

end Erdos272.Nonstarred
