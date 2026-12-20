import Nonstarred.Cutoff820.AllOrders.FewCost
import Nonstarred.Cutoff820.AllOrders.FewData
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Few

variable {C : Box} {s x w α : ℝ} {v t k z : ℕ}

def Pass (s x w α : ℝ) : Prop :=
  g s x + base s ≤ 4859/10000*B^2 ∨
  g s x + (1-α)*cost s x w + α*base s ≤ 4859/10000*B^2

private theorem direct_pass (hi : Inside C s x) (hv : valid C v = true)
    (hd : direct C v = true) : Pass s x w α := by
  left
  have he := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true hd)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,show (Q:ℝ)=B from rfl] at he
  unfold base
  linarith only [stock_bound hi hv,volume_bound hi hv,he]

private theorem joint_pass (hi : Inside C s x) (hv : valid C v = true)
    (hw : 0 ≤ w) (hw' : w ≤ B) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hal : 1640*s^2*α ≤ 5*B^2) (hj : joint C v t k z = true) : Pass s x w α := by
  right
  obtain ⟨hz,hk,_,he⟩ := of_decide_eq_true hj
  have hB := B_pos
  have hz' : 5*B^3 ≤ 1640*(C.a:ℝ)^2*z := by exact_mod_cast hz
  have hk' : 4*(k:ℝ) ≤ B+4*v := by exact_mod_cast hk
  have hzl : 0 < (C.a:ℝ) := by
    by_contra! h
    have h₀ := le_antisymm h (Nat.cast_nonneg _)
    rw [h₀] at hz'
    have : 0 < 5*B^3 := by positivity
    linarith
  have hα : α*B ≤ z := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1640*(C.a:ℝ)^2 by positivity)
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hzl.le hi.lo 2) ha
    linarith only [mul_le_mul_of_nonneg_right h hB.le,mul_le_mul_of_nonneg_right hal hB.le,hz']
  have hh := (Nat.cast_le (α := ℝ)).mpr he
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,show (Q:ℝ)=B from rfl] at hh
  unfold base
  linarith only [hh,stock_bound hi hv,
    mul_le_mul_of_nonneg_left (cost_bound hi hv hw hw' hj) (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_left (volume_bound hi hv) ha,
    mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr hk')]

theorem covers (hw : 0 ≤ w) (hw' : w ≤ B) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hal : 1640*s^2*α ≤ 5*B^2) (T : Tree) (ht : check T C = true) (hi : Inside C s x) :
    Pass s x w α := by
  induction T generalizing C with
  | d v =>
    rw [check,Bool.and_eq_true] at ht
    exact direct_pass hi ht.1 ht.2
  | j v t k z =>
    rw [check,Bool.and_eq_true] at ht
    exact joint_pass hi ht.1 hw hw' ha ha' hal ht.2
  | s m u v h₁ h₂ =>
    rw [check,Bool.and_eq_true] at ht
    rcases le_total s (m:ℝ) with h|h
    · exact h₁ ht.1 ⟨hi.lo,h,hi.left,hi.right⟩
    · exact h₂ ht.2 ⟨h,hi.hi,hi.left,hi.right⟩
  | x m u v h₁ h₂ =>
    rw [check,Bool.and_eq_true] at ht
    rcases le_total x (m:ℝ) with h|h
    · exact h₁ ht.1 ⟨hi.lo,hi.hi,hi.left,h⟩
    · exact h₂ ht.2 ⟨hi.lo,hi.hi,h,hi.right⟩

theorem comparison (hs : 75*B ≤ 1000*s) (hu : 10*s ≤ 3*B)
    (hx : 0 ≤ x) (hx' : 2*x ≤ B) (hw : 0 ≤ w) (hw' : w ≤ B)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hal : 1640*s^2*α ≤ 5*B^2) : Pass s x w α := by
  apply covers hw hw' ha ha' hal proofTree passed
  constructor <;> norm_num [B,Q,initial] at * <;> linarith

#print axioms comparison
end Erdos272.Nonstarred.Cutoff820.AllOrders.Few
