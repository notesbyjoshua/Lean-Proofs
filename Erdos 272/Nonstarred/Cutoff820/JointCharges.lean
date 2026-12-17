import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem capped_cost_telescope {a : ℕ → ℕ} (ha : Monotone a) (d j : ℕ) :
    a (min j d) + (∑ i ∈ range j, if d ≤ i then a (i+1)-a i else 0) = a j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [sum_range_succ]
      by_cases h : d ≤ j
      · rw [min_eq_right h] at ih
        rw [min_eq_right (by omega : d ≤ j+1)]
        simp only [if_pos h]
        have hp : a j ≤ a (j+1) := ha (Nat.le_succ j)
        omega
      · rw [min_eq_left (by omega : j ≤ d)] at ih
        rw [min_eq_left (by omega : j+1 ≤ d)]
        simp only [if_neg h, add_zero]
        omega

theorem intrinsic_price_identity {ι : Type*} (R : Finset ι)
    (δ : ι → ℕ) {a : ℕ → ℕ} (ha : Monotone a) (j : ℕ) :
    (∑ x ∈ R, a (min j (δ x))) +
      (∑ i ∈ range j, (R.filter (fun x => δ x ≤ i)).card*(a (i+1)-a i)) =
      R.card*a j := by
  classical
  have hsum : (∑ x ∈ R, (a (min j (δ x)) +
      ∑ i ∈ range j, if δ x ≤ i then a (i+1)-a i else 0)) = ∑ _ ∈ R, a j :=
    sum_congr rfl (fun x _ => capped_cost_telescope ha (δ x) j)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm] at hsum
  have he : (∑ i ∈ range j, (R.filter (fun x => δ x ≤ i)).card*(a (i+1)-a i)) =
      ∑ i ∈ range j, ∑ x ∈ R, if δ x ≤ i then a (i+1)-a i else 0 := by
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rwa [he]

theorem intrinsic_joint_charge {ι : Type*} [DecidableEq ι] {S R : Finset ι} (hRS : R ⊆ S)
    (δ : ι → ℕ) {a : ℕ → ℕ} (ha : Monotone a) {j X T : ℕ}
    (hX : (S \ R).card ≤ X) (L : ℕ → ℕ)
    (hL : ∀ i < j, (R.filter (fun x => δ x ≤ i)).card ≤ L i)
    (hT : (∑ x ∈ R, a (min j (δ x))) ≤ T) :
    (S.card-X)*a j ≤ T + ∑ i ∈ range j, L i*(a (i+1)-a i) := by
  classical
  have hp := card_sdiff_add_card_eq_card hRS
  have hsize : S.card-X ≤ R.card := by omega
  have hh := intrinsic_price_identity R δ ha j
  have hs := sum_le_sum (s := range j) (fun i hi =>
    Nat.mul_le_mul_right (a (i+1)-a i) (hL i (mem_range.mp hi)))
  exact (Nat.mul_le_mul_right _ hsize).trans
    (hh.symm.le.trans (Nat.add_le_add hT hs))

theorem clipped_deletion_joint_charge {ι : Type*} [DecidableEq ι] {S R : Finset ι} (hRS : R ⊆ S)
    (δ : ι → ℕ) {j X W : ℕ} (hj : 0 < j) (hδ : ∀ x ∈ S, 0 < δ x)
    (hX : (S \ R).card ≤ X) (L : ℕ → ℕ)
    (hL : ∀ i < j, (R.filter (fun x => δ x ≤ i)).card ≤ L i)
    (hW : (∑ x ∈ S, min j (δ x)) ≤ W) :
    S.card*j ≤ W + (j-1)*X + ∑ i ∈ range j, L i := by
  classical
  let E := S \ R
  have hdis : Disjoint R E := disjoint_sdiff
  have hU : R ∪ E = S := union_sdiff_of_subset hRS
  have hs : (∑ x ∈ R, min j (δ x))+(∑ x ∈ E, min j (δ x)) ≤ W := by
    rw [← sum_union hdis, hU]
    exact hW
  have hE : E.card ≤ ∑ x ∈ E, min j (δ x) := by
    have hb := sum_le_sum (s := E) (fun x hx => show 1 ≤ min j (δ x) from
      le_min (by omega) (by have := hδ x (mem_sdiff.mp hx).1; omega))
    simpa only [sum_const,nsmul_eq_mul,mul_one] using hb
  have hR := intrinsic_price_identity R δ (a := id) monotone_id j
  simp only [id_eq, Nat.add_sub_cancel_left, mul_one] at hR
  have hcost := sum_le_sum (s := range j) (fun i hi => hL i (mem_range.mp hi))
  have hp : S.card = R.card+E.card := by
    rw [← hU,card_union_of_disjoint hdis]
  have hmul := Nat.mul_le_mul_left (j-1) hX
  change (j-1)*E.card ≤ (j-1)*X at hmul
  rw [hp, Nat.add_mul, show E.card*j = E.card+(j-1)*E.card by
    have he : j = (j-1)+1 := by omega
    calc
      _ = E.card*((j-1)+1) := congrArg (E.card * ·) he
      _ = _ := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm E.card, Nat.add_comm]]
  omega

theorem uncovered_triples_from_scaled_loss {u P p Y total available R : ℤ}
    (hu : 0 ≤ u) (hp : p ≤ P) (hy : 0 ≤ Y)
    (hcount : available ≤ total-Y) (hloss : 12*(u*P-Y) ≤ R) :
    available ≤ min total ((12*total+R-12*u*p)/12) := by
  apply le_min (by omega)
  apply (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 12)).2
  have hmul := mul_le_mul_of_nonneg_left hp hu
  rw [mul_assoc (12 : ℤ) u p]
  omega

#print axioms uncovered_triples_from_scaled_loss
#print axioms intrinsic_joint_charge
#print axioms clipped_deletion_joint_charge

end Erdos272.Nonstarred.Cutoff820
