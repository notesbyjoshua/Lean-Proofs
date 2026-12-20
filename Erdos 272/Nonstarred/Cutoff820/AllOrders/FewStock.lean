import Nonstarred.Cutoff820.AllOrders.FewGrid
import Nonstarred.Cutoff820.AllOrders.ArmScalar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Few
open Finset

noncomputable abbrev B : ℝ := Q

theorem B_pos : 0 < B := by norm_num [B,Q]

noncomputable def volume (u : ℝ) := B*u-u^2/2
noncomputable def base (u : ℝ) := B^2/4+volume u
noncomputable def cost (s x w : ℝ) :=
  B^2/4 + w*(B/2-x-s) - w^2/4 +
    (2*w/B-(w/B)^2)*volume s - (max 0 (w-s))^2/2

noncomputable def g (s x : ℝ) :=
  129/200*x*(B-x) + ∑ d ∈ Icc (2:ℕ) 16, armPhi s ((B-2*x)/d)

structure Inside (C : Box) (s x : ℝ) : Prop where
  lo : C.a ≤ s
  hi : s ≤ C.b
  left : C.l ≤ x
  right : x ≤ C.r

variable {C : Box} {s x : ℝ} {v : ℕ}

theorem volume_bound (hi : Inside C s x) (hv : valid C v = true) : volume s ≤ B*v := by
  obtain ⟨_,h₁,h₂⟩ := of_decide_eq_true hv
  have hb : (C.b:ℝ) ≤ B := by exact_mod_cast h₁
  have hc : 2*B*C.b ≤ 2*B*v+(C.b:ℝ)^2 := by exact_mod_cast h₂
  unfold volume
  nlinarith only [hc,mul_nonneg (sub_nonneg.mpr hi.hi) (sub_nonneg.mpr hb),sq_nonneg (s-C.b)]

private theorem height_bound (hi : Inside C s x) (d : ℕ) (hd : 0 < d) :
    2*armPhi s ((B-2*x)/d) ≤ (height C d:ℝ)^2 := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hh : Q ≤ 2*C.l + ((Q-2*C.l)/d+1)*d := by
    have h := Nat.mod_add_div (Q-2*C.l) d
    rw [mul_comm d] at h
    have := Nat.mod_lt (Q-2*C.l) hd
    rw [Nat.succ_mul ((Q-2*C.l)/d)]
    omega
  have hj : B ≤ 2*C.l + (↑((Q-2*C.l)/d : ℕ)+1:ℝ)*d := by exact_mod_cast hh
  have hk : (↑((Q-2*C.l)/d : ℕ)+1:ℝ) ≤ (height C d:ℝ)+C.a := by
    exact_mod_cast (show (Q-2*C.l)/d+1 ≤ height C d+C.a by unfold height; omega)
  have ht : max 0 ((B-2*x)/d-s) ≤ (height C d:ℝ) := by
    refine max_le (Nat.cast_nonneg _) (sub_le_iff_le_add.mpr ((div_le_iff₀ hdR).mpr ?_))
    linarith only [hj,hi.left,mul_le_mul_of_nonneg_right (hk.trans
      (add_le_add le_rfl hi.lo)) hdR.le]
  unfold armPhi
  linarith only [pow_le_pow_left₀ (le_max_left _ _) ht 2,sq_nonneg (max 0 ((B-2*x)/d-2*s))]

private theorem total_bound (hi : Inside C s x) (m : ℕ) :
    2*(∑ d ∈ Icc 2 (m+1), armPhi s ((B-2*x)/d)) ≤ (total C m:ℝ) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have he : Icc 2 (m+1+1) = insert (m+2) (Icc 2 (m+1)) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp),total,Nat.cast_add (total C m),Nat.cast_pow]
    linarith only [ih,height_bound hi (m+2) (by omega)]

theorem stock_bound (hi : Inside C s x) (hv : valid C v = true) :
    200*g s x ≤ (stock C:ℝ) := by
  have h := (of_decide_eq_true hv).1
  have hr : 2*(C.r:ℝ) ≤ B := by exact_mod_cast h
  have hu : x*(B-x) ≤ C.r*(B-C.r) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi.right)
      (show 0 ≤ B-C.r-x by linarith [hi.right])]
  unfold g stock B
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : C.r ≤ Q)]
  push_cast
  have hh := total_bound hi 15
  unfold B at hh hu
  linarith only [hh,hu]

#print axioms stock_bound
end Erdos272.Nonstarred.Cutoff820.AllOrders.Few
