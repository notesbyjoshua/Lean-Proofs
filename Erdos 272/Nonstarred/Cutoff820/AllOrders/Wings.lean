import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

private theorem twice_choose (a : ℕ) : 2 * a.choose 2 + a = a^2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.choose_succ_succ' a 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

/-- M counts missing pairs. The two wings each contribute all their internal
pairs, and Q contributes missing pairs crossing between them. -/
theorem wing_discount {A B U : Finset ℕ} {M Q : Finset (Finset ℕ)}
    (hd : Disjoint A B) (hu : A ∪ B ⊆ U)
    (ha : A.powersetCard 2 ⊆ M) (hb : B.powersetCard 2 ⊆ M) (hq : Q ⊆ M)
    (cross : ∀ e ∈ Q, ∃ x ∈ A, ∃ y ∈ B, e = {x,y}) :
    4 * Q.card ≤ 2 * M.card + U.card := by
  have hn := card_le_card hu
  rw [card_union_of_disjoint hd] at hn
  have hsub : Q ⊆ (A ×ˢ B).image (fun p => ({p.1,p.2} : Finset ℕ)) := by
    intro e he
    obtain ⟨x,hx,y,hy,rfl⟩ := cross e he
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  have hp := (card_le_card hsub).trans card_image_le
  rw [card_product] at hp
  have hab : Disjoint (A.powersetCard 2) (B.powersetCard 2) := by
    apply disjoint_left.mpr
    intro e ea eb
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ea
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    exact disjoint_left.mp hd (h hx) ((mem_powersetCard.mp eb).1 hx)
  have hdq : Disjoint (A.powersetCard 2 ∪ B.powersetCard 2) Q := by
    apply disjoint_left.mpr
    intro e he eq
    obtain ⟨x,hx,y,hy,rfl⟩ := cross e eq
    rcases mem_union.mp he with h | h
    · exact disjoint_left.mp hd ((mem_powersetCard.mp h).1 (by simp)) hy
    · exact disjoint_left.mp hd hx ((mem_powersetCard.mp h).1 (by simp))
  have hm := card_le_card (union_subset (union_subset ha hb) hq)
  rw [card_union_of_disjoint hdq,card_union_of_disjoint hab,card_powersetCard,
    card_powersetCard] at hm
  rcases le_total A.card B.card with h | h
  · nlinarith [twice_choose A.card,twice_choose B.card,
      Nat.mul_le_mul_left (B.card-A.card) h,Nat.sub_add_cancel h,
      congrArg (fun t => t*A.card) (Nat.sub_add_cancel h),
      congrArg (fun t => t*B.card) (Nat.sub_add_cancel h)]
  · nlinarith [twice_choose A.card,twice_choose B.card,
      Nat.mul_le_mul_left (A.card-B.card) h,Nat.sub_add_cancel h,
      congrArg (fun t => t*A.card) (Nat.sub_add_cancel h),
      congrArg (fun t => t*B.card) (Nat.sub_add_cancel h)]

#print axioms wing_discount
end Erdos272.Nonstarred.Cutoff820.AllOrders
