import Nonstarred.Cutoff820.AllOrders.PitchGrid
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset

theorem cross_partition {r b : ℕ} (hr : r ≤ b) :
    (box r b).card = (box r r).card + (cop (Ioc 0 r) (Ioc r b)).card := by
  have heq : box r b = box r r ∪ cop (Ioc 0 r) (Ioc r b) := by
    ext z
    simp only [box,cop,mem_union,mem_filter,mem_product,mem_Ioc]
    by_cases h : z.2 ≤ r
    · have h₁ := h.trans hr
      have h₂ := not_lt.mpr h
      tauto
    · have h₁ := lt_of_not_ge h
      have h₂ : 0 < z.2 := by omega
      tauto
  have hd : Disjoint (box r r) (cop (Ioc 0 r) (Ioc r b)) := by
    apply disjoint_left.mpr
    intro z hx hy
    have h₁ := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hx).1).2).2
    have h₂ := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hy).1).2).1
    exact (not_lt.mpr h₁) h₂
  rw [heq,card_union_of_disjoint hd]

def apLoss (a b : ℕ) : ℕ :=
  (if 2 ≤ a then 1 else 0) + (if 2 ≤ b then 1 else 0) + (if 0 < a*b then 1 else 0)

/-- The primitive pair count in the completed rectangle from pitch.cpp. -/
def fullPairs (a b w : ℕ) : ℕ :=
  let r := w-1
  pairs a b - apLoss a b -
    (if 2 ≤ w then (box r b).card - (box r r).card - 1 else 0)

theorem reserve_le (a b w : ℕ) (hw : w ≤ b) :
    reserve a b (w-1) ≤ fullPairs a b w := by
  have hl : apLoss a b ≤ 3 := by unfold apLoss; split_ifs <;> omega
  unfold reserve fullPairs
  dsimp only
  rw [cross_partition (show w-1 ≤ b by omega)]
  split <;> omega

def removed (b w : ℕ) := (cop (Ioc 0 (w-1)) (Ioc (w-1) b)).erase (w-1,w)

def positivePairs (b w : ℕ) := side b \ removed b w

noncomputable def actual (a b w : ℕ) (G : Grid) : ℕ :=
  (side a).card + (positivePairs b w).card + (touched a b G).card

theorem removed_card {b w : ℕ} (hw : w ≤ b) :
    (removed b w).card =
      if 2 ≤ w then (box (w-1) b).card - (box (w-1) (w-1)).card - 1 else 0 := by
  unfold removed
  split
  · next h =>
    have hc : Nat.Coprime (w-1) w := by
      have h' : Nat.Coprime (w-1) ((w-1)+1) :=
        Nat.coprime_self_add_right.mpr (by simp)
      rwa [show w-1+1 = w by omega] at h'
    have hm : (w-1,w) ∈ cop (Ioc 0 (w-1)) (Ioc (w-1) b) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,le_rfl⟩,
        mem_Ioc.mpr ⟨by omega,hw⟩⟩,hc⟩
    rw [card_erase_of_mem hm,cross_partition (show w-1 ≤ b by omega)]
    omega
  · next h =>
    rw [show w-1 = 0 by omega]
    simp [cop]

theorem completion {a b w : ℕ} {G : Grid} (hw : w ≤ b) (hg : G ⊆ slots a b w)
    (ha : ∃ y, (a,y) ∈ G) :
    fullPairs a b w + G.card ≤ actual a b w G + (slots a b w).card := by
  have hm := hole_injection hg ha
  have h₁ := side_count a
  have h₂ := side_count b
  have h₃ := mixed_count a b
  have h₄ : (side b).card ≤ (positivePairs b w).card + (removed b w).card := by
    have sub : side b ⊆ positivePairs b w ∪ removed b w := by
      intro p hp
      by_cases h : p ∈ removed b w
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  rw [removed_card hw] at h₄
  unfold fullPairs actual pairs apLoss
  dsimp only
  omega

theorem slots_le (a b w : ℕ) : (slots a b w).card ≤ (a+1)*(b+1-w) := by
  unfold slots
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.sub_zero]

#print axioms completion
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
