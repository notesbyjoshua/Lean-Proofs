import Nonstarred.Cutoff820.AllOrders.MixedWeight
import Nonstarred.Cutoff820.AllOrders.OffIntervals
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

theorem rooted_quarter {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) :
    4*(rootedLargeCrooked F c).card ≤ n^2 := by
  have hd := sharp_deficiency_budget hF hc (C := rootedLargeCrooked F c) (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.2) (fun _ h => (mem_filter.mp h).2.1)
  let V := noncentralGround n c
  have hv : V.card = n-1 := by
    unfold V noncentralGround
    rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel]
  have hs : (missing V (edges F V c)).card ≤ (n-1).choose 2 := by
    have hh := card_le_card (show missing V (edges F V c) ⊆ V.powersetCard 2 from sdiff_subset)
    rwa [card_powersetCard,hv] at hh
  have he : 2*(rootedLargeCrooked F c).card ≤ (n-1).choose 2 + 3*(n-1)/4 :=
    (Nat.le_of_add_right_le hd).trans (Nat.add_le_add_right hs _)
  have hn : 1 ≤ n := (mem_Icc.mp hc).1.trans (mem_Icc.mp hc).2
  have hh : 2*(n-1).choose 2 ≤ (n-1)^2 := by
    rw [Nat.choose_two_right,sq]
    have := Nat.mul_le_mul_left (n-1) (Nat.sub_le (n-1) 1)
    omega
  nlinarith only [he,hh,show n-1+1=n by omega,show 4*(3*(n-1)/4) ≤ 3*(n-1) by omega,
    Nat.zero_le (n-1)]

private theorem shift {n Z w X R : ℕ} (hw : w ≤ Z) (hx : 4*X ≤ n^2)
    (h : 4*n^2*(X+R) ≤ (n-Z)^2*n^2 + 4*(n^2-(n-Z)^2)*X + 4*n^3) :
    4*n^2*(X+R) ≤ (n-w)^2*n^2 + 4*(n^2-(n-w)^2)*X + 4*n^3 := by
  have h₁ := Nat.pow_le_pow_left (Nat.sub_le_sub_left hw n) 2
  have h₂ := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le n Z) 2)
  have h₃ := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le n w) 2)
  have he := Nat.mul_le_mul_left ((n-w)^2-(n-Z)^2) hx
  have hh := Nat.sub_add_cancel h₁
  linarith only [h,he,congrArg (fun t => t*X) h₂,congrArg (fun t => t*X) h₃,
    congrArg (fun t => t*X) hh,congrArg (fun t => t*n^2) hh]

theorem joint_intervals {n c s Z : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hp : Pivot F (c+Z))
    (hz : c+Z ≤ n) (hs : 1 ≤ s) (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card) :
    let X := (rootedLargeCrooked F c).card
    let w := min Z (n-c+1-s)
    4*n^2*(X + (ordinaryRows F).card) + 2*n^2*(w^2 + (w+1-s)^2) ≤
      (n-w)^2*n^2 + 4*(n^2-(n-w)^2)*X + 4*n^3 + 4*n^2*w*(n-c+1-s+1) := by
  intro X w
  have h := shift (show w ≤ Z from min_le_left _ _) (rooted_quarter hF hc) (mixed_weight hF hc hp hz)
  have ht := ordinary_off hF hp hz hs hmin
  dsimp only at ht
  dsimp only [X,w] at h ⊢
  linarith only [h,Nat.mul_le_mul_left (2*n^2) ht]

#print axioms rooted_quarter
#print axioms joint_intervals
end Erdos272.Nonstarred.Cutoff820.AllOrders
