import Nonstarred.Cutoff820.AllOrders.DenseResidual
import Nonstarred.Cutoff820.AllOrders.OddBudget
import Nonstarred.Cutoff820.AllOrders.EvenStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

variable {n c Z t K : ℕ} {F : Finset (Finset ℕ)}

/-- Omitters which must still be counted by the nonunit stock estimate. -/
noncomputable def spacedOff (F : Finset (Finset ℕ)) (c : ℕ) :=
  F.filter fun A => c ∉ A ∧ NonemptyAP A ∧ ¬ ∃ x y, Icc x y = A

noncomputable def outsideQ (n c : ℕ) (F : Finset (Finset ℕ)) :=
  missing (noncentralGround n c) (edges F (noncentralGround n c) c) \ positiveQ n c F

theorem short_off (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ shortCore n F 3)
    (hd : n-1 < (shortRows F).card) :
    (shortRows F).card + (crookedOff F c).card ≤
      (edges F (noncentralGround n c) c).card + (3*n-5) := by
  let P := F.filter (fun A => A.card = 2)
  let T := F.filter (fun A => A.card = 3)
  let Y := crookedOff F c
  obtain ⟨hc,hroot⟩ := mem_shortCore.mp hc
  have hst : shortRows F ⊆ P ∪ T := by
    intro A ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    have := row_min hF A ha
    simp only [P,T,mem_union,mem_filter,ha,true_and]
    omega
  have hpt := lt_of_lt_of_le hd ((card_le_card hst).trans (card_union_le P T))
  have hy : P.card + Y.card ≤ 3*n-5 := by
    refine many_short_sharp (by omega) hc hF hpt ?_ ?_ (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2)
    · intro A ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact ⟨ha,hroot A ha (by omega),h⟩
    · intro A ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact ⟨ha,hroot A ha h.le,h⟩
  have hT : T.card ≤ (edges F (noncentralGround n c) c).card := by
    apply card_le_card_of_injOn (fun A : Finset ℕ => A.erase c)
    · intro A ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      have hm := hroot A ha h.le
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hm,h]⟩,
        by rwa [insert_erase hm]⟩
      intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨hne,mem_Icc.mpr (hF.1.1.1 _ ha x hx)⟩
    · intro A ha B hb eq
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      obtain ⟨hb,h'⟩ := mem_filter.mp hb
      exact (insert_erase (hroot A ha h.le)).symm.trans
        ((congrArg (insert c) eq).trans (insert_erase (hroot B hb h'.le)))
  have := (card_le_card hst).trans (card_union_le P T)
  unfold Y at hy
  omega

theorem dense_cover (hF : Admissible n F) (hp : Pivot F (c+Z)) :
    F.card ≤ (shortRows F).card + (rootedLargeCrooked F c).card +
      (rootedAPs F c).card + (intervals n c F).card + (crookedOff F c).card +
      (spacedOff F c).card := by
  let I := (intervals n c F).image (fun p => Icc p.1 p.2)
  have sub : F ⊆ shortRows F ∪ rootedLargeCrooked F c ∪ rootedAPs F c ∪ I ∪ crookedOff F c ∪
      spacedOff F c := by
    intro A ha
    by_cases h : A.card ≤ 3
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)))))
    by_cases hc : c ∈ A
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_left
      by_cases hap : NonemptyAP A
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨ha,hc⟩,by omega⟩,hap⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨ha,hap⟩,hc,by omega⟩))
    by_cases hap : NonemptyAP A
    · by_cases hi : ∃ x y, Icc x y = A
      · obtain ⟨x,y,rfl⟩ := hi
        obtain ⟨u,hu,v,hv,_,hv'⟩ := hp _ ha
        have := mem_Icc.mp hv
        have := (hF.1.1.1 _ ha y (mem_Icc.mpr ⟨by omega,le_rfl⟩)).2
        rw [mem_Icc] at hc
        refine mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,?_,ha⟩,rfl⟩)))
        all_goals dsimp only; omega
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,hc,hap,hi⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hap⟩,hc⟩))
  have hi : I.card ≤ (intervals n c F).card := card_image_le
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)) hi)) le_rfl)) le_rfl))

variable {E : Finset (Finset ℕ)}

/-- The optional parity saving is used only with an actual odd omitter. -/
def ParityStock (n c : ℕ) (F E : Finset (Finset ℕ)) : Prop :=
  E = ∅ ∨ (∃ W ∈ F, ∀ x ∈ W, ¬ 2 ∣ gapSize c x) ∧
    E = (outsideQ n c F).filter (EvenPair c)

theorem slot_budget (ht : t ≤ 50) (hF : Admissible n F) (hp : Pivot F (c+Z))
    (hc : c ∈ Icc 1 n) (he : ParityStock n c F E) :
    100*(rootedLargeCrooked F c).card +
      (100-t)*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) +
      (100-2*t)*E.card ≤ (100-t)*(outsideQ n c F).card + t*(3*(n-1)/4) +
        100*(absentEnclosures F (positiveQ n c F)).card := by
  have hC : rootedLargeCrooked F c ⊆ crookedMembers F := filter_subset _ _
  have hs : ∀ A ∈ rootedLargeCrooked F c, 4 ≤ A.card := fun _ h => (mem_filter.mp h).2.2
  have hr : ∀ A ∈ rootedLargeCrooked F c, c ∈ A := fun _ h => (mem_filter.mp h).2.1
  have hq : positiveQ n c F ⊆ enclosures F (noncentralGround n c) c := filter_subset _ _
  rcases he with rfl|⟨⟨W,hw,ho⟩,rfl⟩
  · rw [card_empty,mul_zero,add_zero]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left (100-t) (safe_packing hF
      (positive_spec hp))) _).trans (discount_budget ht hF hc hC hs hr hq)
  · have h := odd_budget ht hF hc hw ho hC hs hr hq (fun _ h => (mem_filter.mp h).2)
    have hpack := odd_packing (Q := positiveQ n c F) (E := (outsideQ n c F).filter (EvenPair c))
      hF hw ho (positive_spec hp) (fun _ h => (mem_filter.mp h).2)
    exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (100-t)
      hpack) _) _).trans h

set_option maxHeartbeats 800000 in
theorem dense_second (hn : 820 ≤ n) (hF : Admissible n F) (hp : Pivot F (c+Z))
    (hc : c ∈ shortCore n F 3) (hd : n-1 < (shortRows F).card)
    (he : ParityStock n c F E) (ht : t ≤ 50)
    (hprice : 100*(rootedAPs F c).card ≤
      (100-t)*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + K*(n-1)) :
    100*F.card + 100*(c-1) + t*(outsideQ n c F).card + (100-2*t)*E.card ≤
      100*(n.choose 2+1) + 100*(spacedOff F c).card + 100*(3*n-5) +
      K*(n-1) + t*(3*(n-1)/4) := by
  have hboard := (mem_shortCore.mp hc).1
  have h₁ := dense_cover hF hp
  have h₂ := short_off hn hF hc hd
  have h₃ := interval_budget (n := n) hp
  have h₄ := slot_budget ht hF hp hboard he
  have h₅ : (100-t)*(outsideQ n c F).card + t*(outsideQ n c F).card =
      100*(outsideQ n c F).card := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have h₆ : n.choose 2 = (n-1).choose 2 + (n-1) := by
    have h := Nat.choose_succ_succ' (n-1) 1
    rw [Nat.choose_one_right,show n-1+1 = n by omega] at h
    exact h.trans (Nat.add_comm _ _)
  have h₇ : (outsideQ n c F).card + (positiveQ n c F).card +
      (edges F (noncentralGround n c) c).card = (n-1).choose 2 := by
    let V := noncentralGround n c
    have hV : V.card = n-1 := by
      unfold V noncentralGround
      rw [card_erase_of_mem hboard,Nat.card_Icc,Nat.add_sub_cancel]
    have hq : positiveQ n c F ⊆ enclosures F V c := filter_subset _ _
    unfold outsideQ
    rw [card_sdiff_add_card_eq_card (hq.trans (enclosure_missing hF))]
    unfold missing
    rw [card_sdiff_add_card_eq_card (show edges F V c ⊆ V.powersetCard 2 from filter_subset _ _),
      card_powersetCard,hV]
  have := mem_Icc.mp hboard
  omega

theorem dense86 (hn : 820 ≤ n) (hF : Admissible n F) (hp : Pivot F (c+Z))
    (hc : c ∈ shortCore n F 3) (hd : n-1 < (shortRows F).card)
    (he : ParityStock n c F E) :
    100*F.card + 100*(c-1) + 14*(outsideQ n c F).card + 72*E.card ≤
      100*(n.choose 2+1) + 100*(spacedOff F c).card + 100*(3*n-5) +
      120*(n-1) + 14*(3*(n-1)/4) :=
  dense_second (t := 14) (K := 120) hn hF hp hc hd he (by decide)
    (First.slots86 (by omega) hF hp)

#print axioms dense_second
#print axioms dense86
end Erdos272.Nonstarred.Cutoff820.AllOrders
