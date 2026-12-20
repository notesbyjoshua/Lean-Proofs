import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

def triLoss (u a b : ℕ) := ∑ i ∈ range a, ∑ j ∈ range b, (u-(i+j+2))

private theorem tel (u k a : ℕ) (hk : 0 < k) :
    (∑ i ∈ range a, (u-(i+1)).choose k) + (u-a).choose (k+1) = u.choose (k+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,add_assoc]
    by_cases ha : a < u
    · rw [← Nat.choose_succ_succ',show u-(a+1)+1=u-a by omega]
      exact ih
    · have h : u-a=0 := by omega
      rw [show u-(a+1)=0 by omega]
      rw [h] at ih
      simp only [Nat.choose_zero_succ,add_zero] at *
      cases k with
      | zero => omega
      | succ k => simpa using ih

private theorem triangle (u a b : ℕ) :
    triLoss u a b + (u-a).choose 3 + (u-b).choose 3 =
      u.choose 3 + (u-a-b).choose 3 := by
  have h : triLoss u a b + (∑ i ∈ range a, (u-b-(i+1)).choose 2) =
      ∑ i ∈ range a, (u-(i+1)).choose 2 := by
    unfold triLoss
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have he := tel (u-(i+1)) 1 b (by decide)
    simp only [Nat.choose_one_right,Nat.sub_sub] at he
    simpa only [Nat.sub_sub,show ∀ j : ℕ, i+1+(j+1) = i+j+2 by intro j; omega,
      show i+1+b=b+(i+1) by omega] using he
  have h₁ := tel u 2 a (by decide)
  have h₂ := tel (u-b) 2 a (by decide)
  rw [show u-b-a=u-a-b by omega] at h₂
  rw [show (2:ℕ)+1 = 3 from rfl] at h₁ h₂
  omega

private theorem linear_triangle (u a b : ℕ) (h : a+b ≤ u) :
    2*triLoss u a b + a*b*(a+b+2) = 2*a*b*u := by
  have row (i : ℕ) (hi : i < a) (k : ℕ) (hk : k ≤ b) :
      2*(∑ j ∈ range k, (u-(i+j+2))) + k*(2*i+k+3) = 2*k*u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have e : u-(i+k+2)+(i+k+2)=u := by omega
      nlinarith only [e,ih (by omega)]
  unfold triLoss
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have h₁ := ih (by omega) (fun i hi => row i (by omega))
    have h₂ := row a (by omega) b le_rfl
    nlinarith only [h₁,h₂]

theorem choose3_eq (a : ℕ) : 6*a.choose 3 + 3*a^2 = a^3 + 2*a := by
  have c (m : ℕ) : 2*m.choose 2 + m = m^2 := by
    induction m with
    | zero => decide
    | succ k ih =>
      rw [Nat.choose_succ_succ' k 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
      nlinarith
  induction a with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 2, show (2:ℕ)+1 = 3 from rfl]
    nlinarith only [c k,ih]

private theorem split_cube (a u : ℕ) :
    u^3 ≤ 4*a^3+4*(u-a)^3 := by
  have h (x y : ℕ) (hxy : y ≤ x) : (x+y)^3 ≤ 4*x^3+4*y^3 := by
    have h₁ : x=y+(x-y) := by omega
    conv_lhs => rw [h₁]
    conv_rhs => rw [h₁]
    nlinarith only [Nat.zero_le ((x-y)^3),Nat.zero_le (y*(x-y)^2)]
  have h₁ := Nat.pow_le_pow_left (show u ≤ a+(u-a) by omega) 3
  rcases le_total a (u-a) with he|he
  · rw [add_comm a] at h₁
    exact h₁.trans (by rw [add_comm (4*a^3)]; exact h _ _ he)
  exact h₁.trans (h _ _ he)

theorem tri_loss_bound (u a b : ℕ) :
    12*triLoss u a b ≤ u^3+2*a^3+2*b^3 := by
  by_cases h : a+b ≤ u
  · have he := linear_triangle u a b h
    have ab : 4*a*b ≤ (a+b)^2 := by
      have ht : 4*(a:ℤ)*b ≤ (a+b:ℤ)^2 := by nlinarith only [sq_nonneg ((a:ℤ)-b)]
      exact_mod_cast ht
    have h₂ := Nat.mul_le_mul_left (3*u) ab
    have h₃ : 3*u*(a+b)^2 ≤ u^3+2*(a+b)^3 := by
      have e : u = u-a-b + a + b := by omega
      generalize u-a-b = v at e
      rw [e]
      nlinarith only [Nat.zero_le (v^3),Nat.zero_le (v^2*a),Nat.zero_le (v^2*b)]
    nlinarith only [he,h₂,h₃,Nat.zero_le (a*b)]
  · let x := u-a
    let y := u-b
    have h₀ : u-a-b=0 := by omega
    have he := triangle u a b
    rw [h₀,show Nat.choose 0 3 = 0 by decide] at he
    have hxy : x+y ≤ u := by unfold x y; omega
    have hs := Nat.pow_le_pow_left hxy 2
    have hd : u-x-y + x + y = u := by omega
    have h₃ : 6*x^2+6*y^2+4*u ≤ 6*u^2+4*x+4*y := by
      generalize u-x-y = v at hd
      rw [← hd]
      nlinarith only [Nat.le_self_pow (by decide : 2 ≠ 0) v,Nat.zero_le (x*y),
        Nat.zero_le (v*x),Nat.zero_le (v*y)]
    unfold x y at h₃
    nlinarith only [h₃,he,choose3_eq u,choose3_eq (u-a),choose3_eq (u-b),
      split_cube a u,split_cube b u]

#print axioms tri_loss_bound
end Erdos272.Nonstarred.Cutoff820.AllOrders
