import Nonstarred.Cutoff820.AllOrders.GridArea

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid
open Finset
variable {C : Cell} {d : ℕ}

theorem X_eq (hl : C.l+C.i ≤ N) :
    (X4 C:ℝ) = 4*q^2*upperX (box C) := by
  have hm := cast_gap (show C.i ≤ N by omega)
  have hw := clamp_scale qpos hm (coord C.l) (coord C.r)
  have hle : clip (N-C.i) C.l C.r ≤ 2*(N-C.i) := by unfold clip; omega
  unfold X4 upperX
  dsimp only [box]
  rw [Nat.cast_mul,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_ofNat,← hw,← hm]
  ring

theorem Q_le (hl : C.l+C.i ≤ N) :
    2*q^2*upperQ (box C) ≤ (Q2 C:ℝ) := by
  have hm := cast_gap (show C.l ≤ N by omega)
  have hw := clamp_scale qpos hm (coord C.i) (coord C.j)
  let w := projectHalf (819-unitVal C.l) (unitVal C.i) (unitVal C.j)
  have h := area_scale qpos (N-C.l) (clip (N-C.l) C.i C.j) (2*C.a)
    (u := w) (v := 819-unitVal C.l-w) (s := unitVal C.a+1/2)
    (by rw [add_sub_cancel]; exact hm) hw
    (by rw [add_sub_cancel_right,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,coord])
  unfold upperQ Q2
  dsimp only [box]
  rw [Nat.cast_min,mul_min_of_nonneg _ _ (by positivity)]
  apply min_le_min
  · unfold w at h
    linarith only [h]
  · rw [mul_assoc,← squarePos_scale qpos.le,mul_sub,mul_sub,coord,coord,mul_comm q,
      ← Ncast,sub_sub,← Nat.cast_add,sq_cut,Nat.sub_sub,Nat.cast_mul,Nat.cast_ofNat]

theorem divisor : ∀ d ∈ (Icc 2 11 : Finset ℕ), D/(d*d)*(d*d) = D := by
  decide +kernel

theorem term_le (ha : Q ≤ C.a) (hl : C.l ≤ N) (hd : d ∈ Icc 2 11)
    (odd : Bool) (x : ℕ) (X : ℝ) (hx : (x:ℝ) = 4*q^2*X) :
    8*(D:ℝ)*q^2*max (upperA (box C) d) (upperS (box C) odd d - X/(d:ℝ)^2) ≤
      (term C odd x d:ℝ) := by
  have hd' : 0 < d := by have := (mem_Icc.mp hd).1; omega
  have hp : (0:ℝ) < d := by positivity
  have hr : 8*(q*d)^2*(X/(d:ℝ)^2) = 2*x := by
    rw [hx]
    field_simp
    ring
  have h : 8*(q*d)^2*max (upperA (box C) d) (upperS (box C) odd d - X/(d:ℝ)^2) ≤
      ↑(max (A8 C d) (S8 C odd d - 2*x) : ℕ) := by
    rw [mul_max_of_nonneg _ _ (by positivity),Nat.cast_max,mul_sub,hr]
    apply max_le_max (A_le ha hl hd')
    apply le_trans (sub_le_sub (S_le ha hd' odd) le_rfl)
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show S8 C odd d ≤ S8 C odd d-2*x+2*x by omega)
  have he : (↑(D/(d*d) : ℕ):ℝ)*((d:ℝ)*d) = D := by exact_mod_cast divisor d hd
  unfold term
  rw [Nat.cast_mul,show 8*(D:ℝ)*q^2 = ↑(D/(d*d) : ℕ)*(8*(q*d)^2) by
    rw [← he]; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem total_eq (C : Cell) (odd : Bool) (x k : ℕ) :
    total C odd x k = ∑ d ∈ Icc 2 (k+1), term C odd x d := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,show Icc 2 (k.succ+1) = insert (k+2) (Icc 2 (k+1)) by
      ext d; simp only [mem_insert,mem_Icc]; omega, sum_insert (by simp [mem_Icc]),add_comm]

theorem sum_le (ha : Q ≤ C.a) (hl : C.l ≤ N)
    (odd : Bool) (x : ℕ) (X : ℝ) (hx : (x:ℝ) = 4*q^2*X) :
    8*(D:ℝ)*q^2*(∑ d ∈ Icc 2 11,
      max (upperA (box C) d) (upperS (box C) odd d - X/(d:ℝ)^2)) ≤
      (total C odd x 10:ℝ) := by
  rw [total_eq,Nat.cast_sum,mul_sum]
  exact sum_le_sum (fun _ hd => term_le ha hl hd odd x X hx)

#print axioms X_eq
#print axioms Q_le
#print axioms sum_le
end Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid
