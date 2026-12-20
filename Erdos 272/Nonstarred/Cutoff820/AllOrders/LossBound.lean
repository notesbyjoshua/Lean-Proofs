import Nonstarred.Cutoff820.AllOrders.LossChecks
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Loss
open DenseChecks Finset

theorem sum_eq (g : ℕ → ℕ) (k : ℕ) :
    addUp g k = ∑ i ∈ Icc 1 k, g i := by
  induction k with
  | zero => simp [addUp]
  | succ k ih =>
    change addUp g k + g (k+1) = _
    rw [ih,show Icc 1 (k+1) = insert (k+1) (Icc 1 k) by
      ext; simp only [mem_insert,mem_Icc]; omega,sum_insert (by simp),add_comm]

theorem pair_est {p : ℕ} (hp : 0 < p) (k : ℕ) :
    2*p^2*pairs k p ≤ k^2 + p*k := by
  let a := (k+p-1)/p
  have h : a*p ≤ k+p-1 := Nat.div_mul_le_self _ _
  have he : (a-1)*p ≤ k := by rw [Nat.sub_mul]; omega
  have hh : 2*pairs k p ≤ a*(a-1) := by
    change 2*(a*(a-1)/2) ≤ _
    omega
  nlinarith only [Nat.mul_le_mul_left (p^2) hh,Nat.mul_le_mul (show a*p ≤ k+p by omega) he]

private theorem rr_bound {p : ℕ} (hp : 0 < p) : 1000000 ≤ rr p*p := by
  unfold rr
  rw [Nat.succ_mul]
  have := Nat.mod_add_div 999999 p
  have := Nat.mod_lt 999999 hp
  rw [mul_comm (999999/p)]
  omega

theorem weighted {p : ℕ} (hp : 0 < p) (k : ℕ) :
    2000000*pairs k p ≤ rr (p*p)*k^2 + rr p*k := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p*p by positivity)
  nlinarith only [Nat.mul_le_mul_left 1000000 (pair_est hp k),
    Nat.mul_le_mul_right (k^2) (rr_bound (Nat.mul_pos hp hp)),
    Nat.mul_le_mul_right (p*k) (rr_bound hp)]

private theorem weighted_sum (f : Bool) (k m : ℕ) :
    2000000*addUp (mask f (pairs k)) m ≤
    addUp (mask f (fun p => rr (p*p))) m*k^2 + addUp (mask f rr) m*k := by
  induction m with
  | zero => simp [addUp]
  | succ m ih =>
    have h : 2000000*mask f (pairs k) (m+1) ≤
        mask f (fun p => rr (p*p)) (m+1)*k^2 + mask f rr (m+1)*k := by
      unfold mask
      split
      · exact weighted (by omega) k
      · simp
    change 2000000*(addUp (mask f (pairs k)) m + mask f (pairs k) (m+1)) ≤
      (addUp (mask f (fun p => rr (p*p))) m + mask f (fun p => rr (p*p)) (m+1))*k^2 +
      (addUp (mask f rr) m + mask f rr (m+1))*k
    linarith only [ih,h]

private theorem tail (f : Bool) (k m : ℕ) (hm : 160 ≤ m) (hk : m ≤ k) :
    160*m*addUp (mask f (pairs k)) m + 160*k^2 ≤
      160*m*addUp (mask f (pairs k)) 160 + m*k^2 := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h : m*(m+1)*mask f (pairs k) (m+1) ≤ k^2 := by
      unfold mask
      split
      · have he := pair_est (show 0 < m+1 by omega) k
        nlinarith only [he,Nat.mul_le_mul_right k hk,Nat.zero_le ((m+1)*pairs k (m+1))]
      · simp
    change 160*(m+1)*(addUp (mask f (pairs k)) m+mask f (pairs k) (m+1)) + 160*k^2 ≤ _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    nlinarith only [Nat.mul_le_mul_left (m+1) (ih (by omega)),h]

theorem universal (f : Bool) (k : ℕ) (hl : (if f then 38 else 16) ≤ k) :
    let h := addUp (mask f (pairs k)) (max 160 k)
    if f then 4*(k+1)^2 + 10*h ≤ 5*(k*(k-1))
    else k^2 + 4*h ≤ 2*(k*(k-1)) := by
  dsimp only
  rcases le_total k 160 with hu|hu
  · rw [max_eq_left hu]
    exact finite f k hl hu
  rw [max_eq_right hu]
  have hh := tail f k k hu le_rfl
  have ht : 160*addUp (mask f (pairs k)) k ≤ 160*addUp (mask f (pairs k)) 160 + k^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    nlinarith only [hh,Nat.zero_le (k^2)]
  have he := (weighted_sum f k 160).trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (sums f).1) (Nat.mul_le_mul_right _ (sums f).2))
  have hi := Nat.mul_le_mul_right k hu
  have hx : k*(k-1)+k=k^2 := by rw [Nat.mul_sub,mul_one,sq]; have := Nat.mul_le_mul_right k hu; omega
  cases f <;> simp only [Bool.false_eq_true,↓reduceIte] at he ht ⊢ <;>
    nlinarith only [hi,hx,he,ht,hu]

#print axioms universal
end Erdos272.Nonstarred.Cutoff820.AllOrders.Loss
