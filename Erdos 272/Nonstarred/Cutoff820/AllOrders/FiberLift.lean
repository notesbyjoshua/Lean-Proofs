import Nonstarred.Cutoff820.AllOrders.FiniteCaps

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

variable {n x h w p q ρ : ℕ}

private theorem twice_triangle (a : ℕ) : 2 * triangleSum a = a*(a+1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [triangle_step,Nat.mul_add,ih]
    ring

/-- At and below the midpoint the only uncertainty after clearing
denominators is one parity bit. -/
theorem midpoint_stock (hh : 1 ≤ h) (hm : 2*h ≤ n+1) :
    4*lengthStock n h + 2*h*(h-1) ≤ (n+1)^2 ∧
    (n+1)^2 ≤ 4*lengthStock n h + 2*h*(h-1)+1 := by
  let a := n/2+1-h
  let b := (n-1)/2+1-h
  have e : n+1 = a+b+2*h := by unfold a b; omega
  have e' : n+1-h = a+b+h := by omega
  have hs : lengthStock n h + triangleSum a + triangleSum b = triangleSum (a+b+h) :=
    (stock_identity n h hh).trans (congrArg triangleSum e')
  have hf := congrArg (fun t : ℕ => 2*t) hs
  simp only [Nat.mul_add,twice_triangle] at hf
  have hk : h-1+1 = h := by omega
  have he : a = b ∨ a = b+1 := by unfold a b; omega
  rw [e]
  rcases he with ha|ha <;> rw [ha] at hf ⊢ <;>
    constructor <;> nlinarith only [hf,congrArg (fun j => 2*h*j) hk]

theorem stock_rise (hx : x ≤ n) (hh : 1 ≤ h) (hm : 2*h ≤ x+1)
    (hp : p + lengthStock n h ≤ q + lengthStock x h) :
    4*p + (n+1)^2 ≤ 4*q + (x+1)^2+1 := by
  have := midpoint_stock hh hm
  have := midpoint_stock (n := n) hh (by omega)
  omega

theorem rectangle_guard (hx : x ≤ n) (hr : 1 ≤ ρ) (hrx : ρ ≤ x)
    (hg : 4*p + (n+1)^2 ≤ 4*q + (x+1)^2+1) (hf : 4*q ≤ (n+1-ρ)^2) :
    4*p ≤ (x+1-ρ)^2 := by
  rcases eq_or_lt_of_le hx with rfl|hlt
  · omega
  have hd : 1 ≤ (n-x)*ρ := Nat.mul_pos (by omega) hr
  have he : (n+1-ρ)^2+(x+1)^2+2*((n-x)*ρ) = (n+1)^2+(x+1-ρ)^2 := by
    have h₁ : n+1 = (x+1-ρ)+ρ+(n-x) := by omega
    have h₂ : n+1-ρ = (x+1-ρ)+(n-x) := by omega
    have h₃ : x+1 = (x+1-ρ)+ρ := by omega
    rw [h₂,h₁]
    conv_lhs => arg 1; arg 2; rw [h₃]
    ring
  omega

set_option maxHeartbeats 700000 in
theorem cut_lift (hx : x ≤ n) (hp : 4*p ≤ (x+1)^2)
    (hg : 4*p + (n+1)^2 ≤ 4*q + (x+1)^2+1)
    (hw : 2*w < x+1) (ha : w*(x+1-w) < p) :
    cutCap n q w ≤ cutCap x p w := by
  rcases eq_or_lt_of_le hx with rfl|hn
  · have h : p ≤ q := by omega
    unfold cutCap
    rw [if_pos (And.intro hw ha),if_pos (And.intro hw (ha.trans_le h))]
    exact Nat.sub_le_sub_left (Nat.sqrt_le_sqrt (by omega)) _
  let a := p-w*(x+1-w)
  let z := Nat.sqrt (4*a-1)
  let d := n-x
  have hd : 0 < d := by unfold d; omega
  have hs : z*z < 4*a := by
    have hh : z*z ≤ 4*a-1 := Nat.le_sqrt.mp le_rfl
    unfold a at *
    omega
  have hsq : (x+1)^2 = (x+1-2*w)^2+4*(w*(x+1-w)) := by
    have e : x+1 = (x+1-2*w)+2*w := by omega
    have e' : x+1-w = (x+1-2*w)+w := by omega
    rw [e']
    conv_lhs => rw [e]
    ring
  have hz : z < x+1-2*w := by
    by_contra! he
    have := Nat.mul_le_mul he he
    rw [← sq,← sq] at this
    rw [← sq] at hs
    unfold a at hs
    omega
  have he : (n+1)^2 + 4*(w*(x+1-w)) =
      (x+1)^2 + 4*(w*(n+1-w)) + 2*d*(x+1-2*w)+d*d := by
    have e : n+1 = (x+1)+d := by unfold d; omega
    have e' : n+1-w = (x+1-2*w)+w+d := by unfold d; omega
    have e'' : x+1-w = (x+1-2*w)+w := by omega
    rw [e',e'',e]
    have e₁ : x+1 = (x+1-2*w)+2*w := by omega
    conv_lhs => arg 1; rw [e₁]
    conv_rhs => arg 1; arg 1; arg 1; rw [e₁]
    ring
  have hz' : 2*d*z+2*d ≤ 2*d*(x+1-2*w) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hz
  have hez : (z+d)*(z+d) = z*z+2*d*z+d*d := by ring
  have he' : (z+d)*(z+d) < 4*(q-w*(n+1-w)) := by
    unfold a at hs
    omega
  have hs' : z+d ≤ Nat.sqrt (4*(q-w*(n+1-w))-1) := Nat.le_sqrt.mpr (by omega)
  unfold cutCap
  rw [if_pos (show 2*w < n+1 ∧ w*(n+1-w) < q by omega),if_pos (And.intro hw ha)]
  change _ ≤ x-2*w-z
  unfold d at hs'
  omega

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
