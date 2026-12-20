import Nonstarred.Cutoff820.AllOrders.GridSum

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid
open Finset
variable {C : Cell} {odd : Bool} {z t K : ℕ}

theorem dpos : (0:ℝ) < D := by exact_mod_cast (by decide : 0 < D)

theorem box_limits (ha : Q ≤ C.a) (hu : C.b ≤ N) :
    1 ≤ (box C).a ∧ (box C).b ≤ 819 ∧ 0 ≤ (box C).l := by
  have h := qpos
  dsimp only [box,unitVal]
  refine ⟨(le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_,by positivity⟩
  · rw [one_mul]; unfold q; exact_mod_cast ha
  · rw [← Ncast]; exact_mod_cast hu

theorem first_bound (ha : Q ≤ C.a) (hl : C.l+C.i ≤ N) (hf : first C odd = true) :
    firstExcess 819 (box C).b (upperX (box C))
      (upperA (box C) 1 + ∑ d ∈ Icc 2 11, max (upperA (box C) d)
        (upperS (box C) odd d - upperX (box C)/(d:ℝ)^2)) ≤ 0 := by
  have hd := dpos
  have hp := qpos
  have ha₁ := A_le ha (by omega : C.l ≤ N) (by decide : 0 < 1)
  rw [Nat.cast_one,mul_one] at ha₁
  have hs := sum_le ha (by omega) odd _ _ (X_eq hl)
  unfold first at hf
  dsimp only at hf
  have hi := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true hf)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Ncast,X_eq hl,← coord C.b,show (Q:ℝ) = q from rfl] at hi
  refine nonpos_of_mul_nonpos_right ?_ (show 0 < 1600*(D:ℝ)*q^2 by positivity)
  unfold firstExcess
  rw [show (box C).b = unitVal C.b from rfl]
  linarith only [hi,hs,mul_le_mul_of_nonneg_left ha₁ hd.le]

theorem second_bound (ha : Q ≤ C.a) (hu : C.b ≤ N) (hl : C.l+C.i ≤ N)
    (hf : second C odd z t K = true) :
    (z:ℝ)*819 ≤ 100*(box C).i ∧
    secondExcess 819 (box C).l (box C).b (upperQ (box C))
      (∑ d ∈ Icc 2 11, max (upperA (box C) d) (upperS (box C) odd d))
      t K (if odd then ↑(100-2*t : ℕ) else 0) ≤ 0 := by
  have hd := dpos
  have hp := qpos
  unfold second at hf
  dsimp only at hf
  obtain ⟨hz,he⟩ := of_decide_eq_true hf
  constructor
  · have hi := (Nat.cast_le (α := ℝ)).mpr hz
    rw [Nat.cast_mul,Ncast,Nat.cast_mul,Nat.cast_ofNat] at hi
    change _ ≤ 100*((C.i:ℝ)/q)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hp).mpr (by linarith only [hi])
  have hs := sum_le ha (by omega) odd 0 0 (by simp)
  simp only [zero_div,sub_zero,Nat.cast_zero] at hs
  have ht := mul_le_mul_of_nonneg_left (Q_le hl)
    (mul_nonneg hd.le (Nat.cast_nonneg t))
  have hi := (Nat.cast_le (α := ℝ)).mpr he
  have hv : (↑(if odd then 100-2*t else 0 : ℕ):ℝ) =
      (if odd then ↑(100-2*t : ℕ) else 0) := by cases odd <;> simp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sub hu,Nat.cast_sub (show C.l ≤ N by omega),Ncast,← coord C.b,← coord C.l,
    show (Q:ℝ) = q from rfl,hv] at hi
  refine nonpos_of_mul_nonpos_right ?_ (show 0 < 1600*(D:ℝ)*q^2 by exact mul_pos (mul_pos (by norm_num) hd) (sq_pos_of_pos hp))
  unfold secondExcess
  have h₁ : (box C).l = unitVal C.l := rfl
  have h₂ : (box C).b = unitVal C.b := rfl
  rw [h₁,h₂]
  linarith only [hi,hs,ht]

#print axioms first_bound
#print axioms second_bound
end Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid
