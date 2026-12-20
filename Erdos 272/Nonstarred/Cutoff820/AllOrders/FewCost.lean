import Nonstarred.Cutoff820.AllOrders.FewStock
import Mathlib.Tactic.FieldSimp

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Few

variable {C : Box} {s x w : ℝ} {v t k z : ℕ}

private theorem tangent (w s t : ℝ) (ht : 0 ≤ t) :
    2*t*(w-s) ≤ (max 0 (w-s))^2 + t^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (w-s)) ht,
    sq_nonneg (max 0 (w-s)-t)]

private theorem upper (hi : Inside C s x) (hv : valid C v = true)
    (hw : 0 ≤ w) (hw' : w ≤ B) (t : ℕ) :
    let D : ℝ := B+4*v
    let A : ℝ := ↑(Q+4*v-(2*C.l+2*C.a+2*t))
    4*B*cost s x w + D*w^2 ≤
      B*(B^2+4*t*C.b+2*(t:ℝ)^2) + 2*B*w*A := by
  intro D A
  have h := B_pos
  have hc : 0 ≤ 2*w/B-(w/B)^2 := by
    apply sub_nonneg.mpr
    rw [mul_div_assoc]
    have hn := div_nonneg hw h.le
    have hl := (div_le_one h).mpr hw'
    nlinarith only [hn,hl,mul_le_mul_of_nonneg_left hl hn]
  have hvol := mul_le_mul_of_nonneg_left (volume_bound hi hv) hc
  have hlim : cost s x w ≤ B^2/4 + w*(B/2-C.l-C.a) - w^2/4 +
      (2*w/B-(w/B)^2)*(B*v) - t*(w-C.b)+(t:ℝ)^2/2 := by
    unfold cost
    linarith only [hvol,mul_le_mul_of_nonneg_left
      (show B/2-x-s ≤ B/2-C.l-C.a by linarith [hi.left,hi.lo]) hw,
      tangent w s t (Nat.cast_nonneg t),mul_le_mul_of_nonneg_left hi.hi (Nat.cast_nonneg (α := ℝ) t)]
  have hA : B+4*v ≤ A+(2*(C.l:ℝ)+2*C.a+2*t) := by
    unfold B A
    exact_mod_cast (show Q+4*v ≤ Q+4*v-(2*C.l+2*C.a+2*t)+(2*C.l+2*C.a+2*t) by omega)
  have he : B*((2*w/B-(w/B)^2)*(B*v)) = (2*B*w-w^2)*v := by
    field_simp
    ring
  unfold D
  linarith only [mul_le_mul_of_nonneg_left hlim h.le,
    mul_le_mul_of_nonneg_left hA (show 0 ≤ B*w by positivity),he]

theorem cost_bound (hi : Inside C s x) (hv : valid C v = true)
    (hw : 0 ≤ w) (hw' : w ≤ B) (hj : joint C v t k z = true) :
    cost s x w ≤ B*k := by
  obtain ⟨_,_,hc,_⟩ := of_decide_eq_true hj
  let D : ℝ := B+4*v
  let A : ℝ := ↑(Q+4*v-(2*C.l+2*C.a+2*t))
  have h := B_pos
  have hd : 0 < D := by unfold D; positivity
  have h₁ : D*(B^2+4*t*C.b+2*(t:ℝ)^2)+B*A^2 ≤ D*(4*B*k) := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hc
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hh
    exact hh
  have h₂ : 4*B*cost s x w + D*w^2 ≤ B*(B^2+4*t*C.b+2*(t:ℝ)^2) + 2*B*w*A :=
    upper hi hv hw hw' t
  apply le_of_mul_le_mul_left _ (show 0 < 4*B*D by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ h.le,mul_le_mul_of_nonneg_left h₂ hd.le,
    sq_nonneg (D*w-B*A)]

#print axioms cost_bound
end Erdos272.Nonstarred.Cutoff820.AllOrders.Few
