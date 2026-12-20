import Mathlib.Tactic.Ring
import Nonstarred.Cutoff820.AllOrders.Drift
import Nonstarred.Cutoff820.AllOrders.MiddleData
import Nonstarred.Cutoff820.AllOrders.FirstColumn

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.Columns
open Finset First
variable {a b w r : ℕ}

theorem base_eq (ha : a ≤ 449) (hb : b ≤ 449) :
    base a b = pairs a b - apLoss a b := by
  unfold base
  rw [(row_spec a ha).2.1,(row_spec b hb).2.1,table a a ha ha,table b b hb hb,
    table a b ha hb]
  rfl

theorem lost_eq (hr : r ≤ b) (hb : b ≤ 449) :
    lost r b = (cop (Ioc 0 r) (Ioc r b)).card - 1 := by
  have h := hr.trans hb
  unfold lost
  rw [(row_spec r h).2.1,table r r h h,table r b h hb,cross_partition hr,Nat.add_sub_cancel_left]

theorem balance (ha : a ≤ 449) (hb : b ≤ 449) (hr : r < b) :
    base a b ≤ fullPairs a b (r+1) + lost r b := by
  rw [base_eq ha hb]
  unfold fullPairs
  dsimp only [Nat.add_sub_cancel]
  split
  · rw [Nat.add_sub_cancel,lost_eq hr.le hb,cross_partition hr.le,Nat.add_sub_cancel_left]
    omega
  · omega

theorem mid_bound (hu : a+b ≤ 449) (hr : r < b) :
    304/1000*((a:ℚ)+b)^2 - 615/1000*r*((b:ℚ)-r) - 49/100*((a:ℚ)+b) - 4 ≤
      (fullPairs a b (r+1) : ℚ) := by
  have hh := band_ok a (by omega)
  have gg := band_ok r (by omega)
  rw [band,Bool.and_eq_true] at hh gg
  have h := every_ok _ _ hh.1 b (by omega)
  have g := every_ok _ _ gg.2 (b-r) (by omega)
  rw [decide_eq_true_eq] at h
  rw [decide_eq_true_eq,Nat.add_sub_of_le hr.le] at g
  have h' : 304*((a:ℚ)+b)^2 ≤ 1000*((base a b:ℚ)+4) := by exact_mod_cast h
  have g' : 1000*(lost r b:ℚ) ≤ 615*r*↑(b-r : ℕ) + 490*b := by exact_mod_cast g
  rw [Nat.cast_sub hr.le] at g'
  have e : (base a b:ℚ) ≤ (fullPairs a b (r+1):ℚ) + lost r b := by
    exact_mod_cast balance (by omega : a ≤ 449) (by omega) hr
  linarith only [h',g',e,Nat.cast_nonneg (α := ℚ) a]

/-- Quadratic comparison, with the value and derivative tested at the left endpoint. -/
def test (z l H d u e k P : ℚ) : Prop :=
  let m := 1-z/100*(1-l*u/100)
  let j := 2-l*u/100
  let A := l*d - 25*m^2
  let B := l*e + 50*m*j
  0 ≤ l ∧ l*u ≤ 100 ∧ 0 ≤ u ∧ 0 ≤ A ∧ B ≤ 2*A*H ∧
    B*H + 25*j^2 + l*k ≤ A*H^2 + P

def valid (z l : ℕ) :=
  test z l 165 (304/1000) (615/1000) (49/100) 4 1200 ∧
  test z l 450 (30/100) (6181/10000) (77/100) 132 0

private theorem parabola (A B C P H h : ℚ) (hA : 0 ≤ A) (hb : B ≤ 2*A*H)
    (hc : B*H + C ≤ A*H^2 + P) (hh : H ≤ h) :
    B*h + C ≤ A*h^2 + P := by
  linarith only [hc,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hh),
    mul_nonneg hA (sq_nonneg (h-H))]

set_option maxHeartbeats 800000 in
private theorem compare {z l H d u e k P a b r D : ℚ}
    (h : test z l H d u e k P) (hh : H ≤ a+b) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hrb : r ≤ b) (hz : z/100*(a+b) ≤ r+1)
    (hd : d*(a+b)^2 - u*r*(b-r) - e*(a+b) - k ≤ D) :
    100*((a+1)*(b-r)) ≤ l*D + P := by
  let m := 1-z/100*(1-l*u/100)
  let j := 2-l*u/100
  let x := a+1+l*u/100*r
  let y := b-r
  obtain ⟨hl,hu,hu',hA,hB,hC⟩ := h
  have h₁ : x+y ≤ m*(a+b)+j := by
    unfold x y m j
    linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ 1-l*u/100 by linarith)]
  have h₂ : 0 ≤ x+y := add_nonneg (by unfold x; positivity) (sub_nonneg.mpr hrb)
  have h₃ := pow_le_pow_left₀ h₂ h₁ 2
  have h₄ : 4*x*y ≤ (m*(a+b)+j)^2 := by nlinarith only [h₃,sq_nonneg (x-y)]
  have h₅ := parabola (l*d-25*m^2) (l*e+50*m*j) (25*j^2+l*k) P H (a+b)
    hA hB (by linarith only [show (l*e+50*m*j)*H + 25*j^2 + l*k ≤
      (l*d-25*m^2)*H^2+P from hC]) hh
  unfold x y at h₄
  have e₁ : 100*((a+1)*(b-r)) + l*(u*r*(b-r)) ≤ 25*(m*(a+b)+j)^2 := by
    calc
      _ = 25*(4*(a+1+l*u/100*r)*(b-r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by norm_num)
  have e₂ : 25*(m*(a+b)+j)^2 ≤ l*(d*(a+b)^2 - e*(a+b) - k)+P := by
    nlinarith only [h₅]
  nlinarith only [e₁,e₂,mul_le_mul_of_nonneg_left hd hl]

theorem long_column {z l : ℕ} (ht : valid z l) (hz : z*(a+b) ≤ 100*(r+1))
    (hr : r < b) (hh : 165 ≤ a+b) (hu : a+b ≤ 1599) :
    100*(slots a b (r+1)).card ≤ l*fullPairs a b (r+1) + 1200 := by
  have h₁ : (z:ℚ)/100*((a:ℚ)+b) ≤ (r:ℚ)+1 := by
    have h : (z:ℚ)*((a:ℚ)+b) ≤ 100*((r:ℚ)+1) := by exact_mod_cast hz
    linarith
  have h₂ : (r:ℚ) ≤ b := by exact_mod_cast hr.le
  have hs := slots_le a b (r+1)
  rw [show b+1-(r+1) = b-r by omega] at hs
  have hs' : ((slots a b (r+1)).card:ℚ) ≤ ((a:ℚ)+1)*↑(b-r : ℕ) := by exact_mod_cast hs
  rw [Nat.cast_sub hr.le] at hs'
  have bound : 100*(((slots a b (r+1)).card):ℚ) ≤ (l:ℚ)*fullPairs a b (r+1) + 1200 := by
    by_cases h : a+b ≤ 449
    · have hm := compare ht.1 (by exact_mod_cast hh : (165:ℚ) ≤ (a:ℚ)+b)
        (by positivity) (by positivity) h₂ h₁ (mid_bound h hr)
      linarith only [hm,hs']
    · have h₃ : (450:ℚ) ≤ (a:ℚ)+b := by exact_mod_cast (show 450 ≤ a+b by omega)
      have hd := Drift.improved a b r hr.le hu
      have hres := reserve_le a b (r+1) hr
      rw [Nat.add_sub_cancel] at hres
      have hm := compare ht.2 h₃ (by positivity) (by positivity) h₂ h₁
        (hd.trans (Nat.cast_le.mpr hres))
      linarith only [hm,hs']
  exact_mod_cast bound

#print axioms long_column
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.Columns
