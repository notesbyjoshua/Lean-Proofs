import Nonstarred.Cutoff820.AllOrders.Average
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

theorem high_edge {E : Finset (Finset ℕ)} {U : Finset ℕ}
    (hu : ∀ e ∈ E, e ⊆ U) (he : ∀ e ∈ E, e.card = 2)
    (hn : 0 < U.card) (ht : U.card ≤ E.card) :
    ∃ e ∈ E, (∀ x ∈ e, 2 ≤ deg E x) ∧ 4 * E.card ≤ U.card * ∑ x ∈ e, deg E x := by
  classical
  let H := U.filter (fun x => 2 ≤ deg E x)
  let D := E.filter (fun e => e ⊆ H)
  have hh : H ⊆ U := filter_subset _ _
  have hd : D ⊆ E := filter_subset _ _
  have hp : 0 < H.card := by
    by_contra! h
    have hl (x) (hx : x ∈ U) : deg E x ≤ 1 := by
      by_contra! hh'
      have := card_pos.mpr (show H.Nonempty from ⟨x,mem_filter.mpr ⟨hx,hh'⟩⟩)
      omega
    have hs := sum_le_sum hl
    rw [degree_sum hu he,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hs
    omega
  have cover : E \ D ⊆ (U \ H).biUnion (fun x => E.filter (fun e => x ∈ e)) := by
    intro e h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    have hne : ¬e ⊆ H := fun h => hb (mem_filter.mpr ⟨ha,h⟩)
    obtain ⟨x,hx,hxh⟩ := not_subset.mp hne
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hu e ha hx,hxh⟩,mem_filter.mpr ⟨ha,hx⟩⟩
  have hl (x) (hx : x ∈ U \ H) : deg E x ≤ 1 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact Nat.le_of_not_gt fun h => b (mem_filter.mpr ⟨a,h⟩)
  have loss := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum hl))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at loss
  have h₁ := card_sdiff_add_card_eq_card hd
  have h₂ := card_sdiff_add_card_eq_card hh
  have h₃ : E.card * H.card ≤ D.card * U.card := by
    have a := Nat.mul_le_mul_left H.card (show E.card + H.card ≤ D.card + U.card by omega)
    have b := Nat.mul_le_mul_left (U.card-H.card) (show H.card ≤ D.card by omega)
    have c : U.card-H.card+H.card = U.card := by omega
    nlinarith [congrArg (fun t => t*D.card) c,congrArg (fun t => t*H.card) c]
  obtain ⟨e,he',hb⟩ := average_edge (U := H) (E := D) (fun _ h => (mem_filter.mp h).2)
    (fun e h => he e (hd h)) (card_pos.mp (by omega))
  have heh : e ⊆ H := (mem_filter.mp he').2
  refine ⟨e,hd he',fun _ h => (mem_filter.mp (heh h)).2,?_⟩
  have hm : ∑ x ∈ e, deg D x ≤ ∑ x ∈ e, deg E x :=
    sum_le_sum fun x _ => card_le_card (filter_subset_filter _ hd)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    H.card * (4*E.card) = 4*(E.card*H.card) := by ring
    _ ≤ 4*(D.card*U.card) := Nat.mul_le_mul_left _ h₃
    _ = U.card * (4*D.card) := by ring
    _ ≤ U.card * (H.card * ∑ x ∈ e, deg E x) :=
      Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ hm))
    _ = _ := by ring

#print axioms high_edge
end Erdos272.Nonstarred.Cutoff820.AllOrders
