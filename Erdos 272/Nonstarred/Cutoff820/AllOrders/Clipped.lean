import Mathlib.Tactic

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

/-- Loss against the top price for one nonexceptional row. -/
private theorem row_loss (p : ℕ → ℕ) (hp : Monotone p) (d j : ℕ) (hd : 1 ≤ d) :
    p j ≤ p (min d j) + ∑ i ∈ Ico 1 j, if d ≤ i then p (i+1)-p i else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < d
    · rw [min_eq_right (by omega : j+1 ≤ d)]
      omega
    rw [sum_Ico_succ_top (by omega : 1 ≤ j),if_pos (by omega : d ≤ j),
      min_eq_left (by omega : d ≤ j+1)]
    rw [min_eq_left (by omega : d ≤ j)] at ih
    have := hp (show j ≤ j+1 by omega)
    omega

/-- The common telescoping lemma behind both finite tests.
E is the exceptional set. For clipped deletion charges use p(i)=i and base=1.
For private triples use the price table and base=0. -/
theorem clipped_count {α : Type*} [DecidableEq α] (C E : Finset α)
    (d cost : α → ℕ) (p L : ℕ → ℕ) (base j total e : ℕ)
    (hp : Monotone p) (he : E.card ≤ e)
    (hs : ∑ x ∈ C, cost x ≤ total)
    (hb : ∀ x ∈ C, x ∈ E → base ≤ cost x)
    (hc : ∀ x ∈ C, x ∉ E → 1 ≤ d x ∧ p (min (d x) j) ≤ cost x)
    (hl : ∀ i ∈ Ico 1 j, ((C \ E).filter (fun x => d x ≤ i)).card ≤ L i) :
    p j * C.card ≤ total + (p j-base)*e +
      ∑ i ∈ Ico 1 j, (p (i+1)-p i)*L i := by
  let loss (x : α) (i : ℕ) := if x ∉ E ∧ d x ≤ i then p (i+1)-p i else 0
  have hrow (x) (hx : x ∈ C) :
      p j ≤ cost x + (if x ∈ E then p j-base else 0) + ∑ i ∈ Ico 1 j, loss x i := by
    by_cases h : x ∈ E
    · rw [if_pos h]
      have := hb x hx h
      omega
    · obtain ⟨hd,hcost⟩ := hc x hx h
      simp only [loss,h,not_false_eq_true,true_and,if_false,add_zero]
      exact (row_loss p hp (d x) j hd).trans (Nat.add_le_add_right hcost _)
  have hmain := sum_le_sum hrow
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,sum_add_distrib,sum_comm
    (s := C) (t := Ico 1 j)] at hmain
  refine hmain.trans (Nat.add_le_add (Nat.add_le_add hs ?_) (sum_le_sum ?_))
  · rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ ((card_le_card (show C.filter (fun x => x ∈ E) ⊆ E from
      fun x hx => (mem_filter.mp hx).2)).trans he)
  · intro i hi
    unfold loss
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    apply Nat.mul_le_mul_left
    refine (card_le_card ?_).trans (hl i hi)
    intro x hx
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h1,h2⟩,h3⟩

#print axioms clipped_count
end Erdos272.Nonstarred.Cutoff820.AllOrders
