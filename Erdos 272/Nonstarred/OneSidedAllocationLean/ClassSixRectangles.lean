import Nonstarred.OneSidedAllocationLean.OffsetRectangles

namespace Erdos272.Nonstarred

open Finset

def gcdSlots (U V : Finset ℕ) (c d : ℕ) : Finset (ℕ × ℕ) :=
  (U ×ˢ V).filter fun p => (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d

theorem class_six_interval_rectangle {n c d a b u v : ℕ}
    (hc : c ∈ Icc 1 n) (hd : 0 < d) (hdn : d ≤ n-1)
    (hab : a ≤ b) (huv : u ≤ v) (hG : Ioc a b ⊆ noncentralGround n c) :
    let M := (n-1)/d
    let X := (b : ℝ)-a
    let Y := (v : ℝ)-u
    ((gcdSlots (Ioc a b) (Ioc u v) c d).card : ℝ) ≤
      X*Y/(mixedAlpha*(d : ℝ)^2)+(X+Y)*(harmonic M : ℝ)/d+
        M+X*Y/((d : ℝ)^2*M) := by
  dsimp only
  have h₁ : 0 ≤ (b : ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have h₂ : 0 ≤ (v : ℝ)-u := sub_nonneg.mpr (by exact_mod_cast huv)
  have h := gcd_rectangle_upper (Ioc a b) (Ioc u v) (offsetMagnitude c) (offsetMagnitude c)
    hd (Nat.div_pos hdn hd) h₁ h₂ (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (fun x hx y _ hdiv => ground_offset_gcd_cutoff hc (hG hx) hd hdiv)
    (fun k hk => by
      have hk' := Nat.mul_pos hd (mem_Icc.mp hk).1
      simpa only [Nat.cast_mul] using interval_offset_rounding (c := c) hab hk')
    (fun k hk => by
      have hk' := Nat.mul_pos hd (mem_Icc.mp hk).1
      simpa only [Nat.cast_mul] using interval_offset_rounding (c := c) huv hk')
  simpa only [gcdSlots,mul_one,one_mul,add_comm ((v : ℝ)-u) ((b : ℝ)-a)] using h

theorem class_six_split_rectangle {n c d a b u v x y : ℕ}
    (hc : c ∈ Icc 1 n) (hd : 0 < d) (hdn : d ≤ n-1)
    (hab : a ≤ b) (huv : u ≤ v) (hxy : x ≤ y)
    (hdis : Disjoint (Ioc u v) (Ioc x y)) (hG : Ioc a b ⊆ noncentralGround n c) :
    let M := (n-1)/d
    let s := (b : ℝ)-a
    let T := ((v : ℝ)-u)+((y : ℝ)-x)
    ((gcdSlots (Ioc a b) (Ioc u v ∪ Ioc x y) c d).card : ℝ) ≤
      s*T/(mixedAlpha*(d : ℝ)^2)+(T+2*s)*(harmonic M : ℝ)/d+
        2*M+s*T/((d : ℝ)^2*M) := by
  dsimp only
  have h₁ : 0 ≤ (b : ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have h₂ : 0 ≤ ((v : ℝ)-u)+((y : ℝ)-x) :=
    add_nonneg (sub_nonneg.mpr (by exact_mod_cast huv)) (sub_nonneg.mpr (by exact_mod_cast hxy))
  have h := gcd_rectangle_upper (Ioc a b) (Ioc u v ∪ Ioc x y) (offsetMagnitude c) (offsetMagnitude c)
    hd (Nat.div_pos hdn hd) h₁ h₂ (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num)
    (fun x hx y _ hdiv => ground_offset_gcd_cutoff hc (hG hx) hd hdiv)
    (fun k hk => by
      have hk' := Nat.mul_pos hd (mem_Icc.mp hk).1
      simpa only [Nat.cast_mul] using interval_offset_rounding (c := c) hab hk')
    (fun k hk => by
      have hk' := Nat.mul_pos hd (mem_Icc.mp hk).1
      simpa only [Nat.cast_mul] using split_interval_offset_rounding (c := c) huv hxy hdis hk')
  simpa only [gcdSlots,mul_one,one_mul,mul_comm ((b : ℝ)-a) 2] using h

theorem class_six_inside_tail {n c d a b : ℕ}
    (hc : c ∈ Icc 1 n) (hd : 0 < d) (hdn : d ≤ n-1)
    (hab : a ≤ b) (hG : Ioc a b ⊆ noncentralGround n c) :
    let M := (n-1)/d
    let s := (b : ℝ)-a
    ((((Ioc a b) ×ˢ (Ioc a b)).filter fun p => p.1 < p.2 ∧
        (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d).card : ℝ) ≤
      s^2/(2*mixedAlpha*(d : ℝ)^2)+s*(harmonic M : ℝ)/d+
        M/2+s^2/(2*(d : ℝ)^2*M) := by
  dsimp only
  have h := class_six_interval_rectangle hc hd hdn hab hab hG
  dsimp only at h
  have hhalf := ordered_gcd_pairs_half (Ioc a b) c d
  have hh : 2*((((Ioc a b) ×ˢ (Ioc a b)).filter fun p => p.1 < p.2 ∧
        (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d).card : ℝ) ≤
      ((gcdSlots (Ioc a b) (Ioc a b) c d).card : ℝ) := by
    unfold gcdSlots
    exact_mod_cast hhalf
  have he : (1/2 : ℝ)*
      (((b : ℝ)-a)*((b : ℝ)-a)/(mixedAlpha*(d : ℝ)^2)+
        (((b : ℝ)-a)+((b : ℝ)-a))*(harmonic ((n-1)/d) : ℝ)/d+
        ((n-1)/d : ℕ)+((b : ℝ)-a)*((b : ℝ)-a)/((d : ℝ)^2*((n-1)/d : ℕ))) =
      ((b : ℝ)-a)^2/(2*mixedAlpha*(d : ℝ)^2)+
        ((b : ℝ)-a)*(harmonic ((n-1)/d) : ℝ)/d+(((n-1)/d : ℕ) : ℝ)/2+
        ((b : ℝ)-a)^2/(2*(d : ℝ)^2*((n-1)/d : ℕ)) := by ring
  rw [← he]
  linarith only [h,hh]

#print axioms class_six_interval_rectangle
#print axioms class_six_split_rectangle
#print axioms class_six_inside_tail

end Erdos272.Nonstarred
