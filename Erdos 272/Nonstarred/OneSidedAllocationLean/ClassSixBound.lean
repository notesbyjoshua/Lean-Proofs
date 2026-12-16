import Nonstarred.OneSidedAllocationLean.ClassSixAllocation

namespace Erdos272.Nonstarred

open Finset

theorem class_six_nonempty_ap_bound {n c L r R a d : ℕ}
    {F : Finset (Finset ℕ)} {Q T : Finset (ℕ × ℕ)} {B : Finset ℕ}
    (hd : 0 < d) (hdn : d ≤ n-1) (ha₁ : 1 ≤ a) (ha : a ≤ c) (hcL : c ≤ L)
    (hLr : L ≤ r) (hrR : r ≤ R) (hRn : R ≤ n)
    (hQ : ∀ p ∈ Q, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 ≠ c ∧ L < p.2 ∧ p.2 ≤ R ∧
      (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d)
    (hT : T ⊆ Icc a c ×ˢ Ioc L r)
    (hpriv : ∀ p ∈ Q, ¬ CoveredByRootedAP F c {p.1,p.2})
    (hreal : ∀ p ∈ T, ∃ A ∈ F, NonemptyAP A ∧ c ∈ A ∧ p.1 ∈ A ∧ p.2 ∈ A ∧
      APWithStep A d)
    (hBF : B ∈ F) (hBc : c ∈ B) (hBr : r ∈ B) (hBd : APWithStep B d) :
    let s := (R : ℝ)-r
    let z := (r : ℝ)-L
    let M := (n-1)/d
    ((Q.card : ℝ)+T.card) ≤
      c*z/(d : ℝ)^2+(s*(R : ℝ)-s^2/2)/(mixedAlpha*(d : ℝ)^2)+
        ((n : ℝ)/d)*(3*(harmonic M : ℝ)+7) := by
  dsimp only
  let s := (R : ℝ)-r
  let z := (r : ℝ)-L
  let e := ((a-1 : ℕ) : ℝ)
  let y := (c : ℝ)-e
  let M := (n-1)/d
  let H := (harmonic M : ℝ)
  let δ := (d : ℝ)
  let first := ((gcdSlots (Ioc 0 (a-1)) (Ioc L r) c d).card : ℝ)
  let cross := ((gcdSlots (Ioc r R) (Ioc 0 (c-1) ∪ Ioc c r) c d).card : ℝ)
  let inside := (((gcdSlots (Ioc r R) (Ioc r R) c d).filter fun p => p.1 < p.2).card : ℝ)
  let endpoint := (y/δ+1)*(z/δ+1)
  have hs : 0 ≤ s := sub_nonneg.mpr (by exact_mod_cast hrR)
  have hz : 0 ≤ z := sub_nonneg.mpr (by exact_mod_cast hLr)
  have he : 0 ≤ e := by positivity
  have hy : 0 ≤ y := sub_nonneg.mpr (by dsimp only [e]; exact_mod_cast (show a-1 ≤ c by omega))
  have hR : (R : ℝ) ≤ n := by exact_mod_cast hRn
  have hcz : (c : ℝ)+z ≤ r := by
    dsimp [z]
    linarith only [show (c : ℝ) ≤ L by exact_mod_cast hcL]
  have hr : 0 ≤ (r : ℝ) := by positivity
  have hd' : 0 < δ := by dsimp only [δ]; exact_mod_cast hd
  have hmN : 0 < M := Nat.div_pos hdn hd
  have hm : 0 < (M : ℝ) := by exact_mod_cast hmN
  have hnM : (n : ℝ) ≤ 2*δ*M := by
    have hm₁ : 1 ≤ M := hmN
    have hx := Nat.mul_le_mul_left d hm₁
    have hrem := Nat.mod_lt (n-1) hd
    have hdiv := Nat.mod_add_div (n-1) d
    change (n-1)%d+d*M = n-1 at hdiv
    have hN : n ≤ 2*(d*M) := by rw [two_mul]; omega
    dsimp only [δ]
    exact_mod_cast (show n ≤ 2*d*M by simpa only [Nat.mul_assoc] using hN)
  have hmup : (M : ℝ) ≤ (n : ℝ)/δ := by
    apply (le_div_iff₀ hd').mpr
    have hm := (Nat.div_mul_le_self (n-1) d).trans (Nat.sub_le n 1)
    dsimp only [M,δ]
    exact_mod_cast hm
  have hH : 1 ≤ H := by
    have hsub : ({1} : Finset ℕ) ⊆ Icc 1 M := by
      intro x hx
      obtain rfl := mem_singleton.mp hx
      exact mem_Icc.mpr ⟨le_rfl,hmN⟩
    have h : (∑ j ∈ ({1} : Finset ℕ), ((j : ℚ)⁻¹)) ≤
        ∑ j ∈ Icc 1 M, ((j : ℚ)⁻¹) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hq : (1 : ℚ) ≤ harmonic M := by
      simpa only [harmonic_eq_sum_Icc,sum_singleton,Nat.cast_one,inv_one] using h
    dsimp only [H]
    exact_mod_cast hq
  have hc : c ∈ Icc 1 n := mem_Icc.mpr ⟨by omega,by omega⟩
  have hG₁ : Ioc 0 (a-1) ⊆ noncentralGround n c := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hG₂ : Ioc r R ⊆ noncentralGround n c := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hdis : Disjoint (Ioc 0 (c-1)) (Ioc c r) := by
    rw [disjoint_left]
    intro x hx hy
    have := (mem_Ioc.mp hx).2
    have := (mem_Ioc.mp hy).1
    omega
  have halloc := class_six_actual_rectangle_allocation (n := n) hd ha₁ ha hcL hLr hrR
    hQ hT hpriv hreal hBF hBc hBr hBd
  change ((Q.card : ℝ)+T.card) ≤ endpoint+first+cross+inside at halloc
  have hf := class_six_interval_rectangle hc hd hdn (Nat.zero_le (a-1)) hLr hG₁
  dsimp only at hf
  have hf' : first-e*z/(mixedAlpha*δ^2) ≤ (e+z)*H/δ+M+e*z/(δ^2*M) := by
    simp only [Nat.cast_zero,sub_zero] at hf
    change first ≤ e*z/(mixedAlpha*δ^2)+(e+z)*H/δ+M+e*z/(δ^2*M) at hf
    linarith only [hf]
  have hw := class_six_split_rectangle hc hd hdn hrR (Nat.zero_le (c-1))
    (show c ≤ r by omega) hdis hG₂
  dsimp only at hw
  let T' := (((c-1 : ℕ) : ℝ))+((r : ℝ)-c)
  have hTr : T' ≤ r := by
    have hcc : (((c-1 : ℕ) : ℝ)) ≤ c := by exact_mod_cast Nat.sub_le c 1
    dsimp [T']
    linarith only [hcc]
  have hx' : cross-s*(r : ℝ)/(mixedAlpha*δ^2) ≤
      ((r : ℝ)+2*s)*H/δ+2*M+s*r/(δ^2*M) := by
    simp only [Nat.cast_zero,sub_zero] at hw
    change cross ≤ s*T'/(mixedAlpha*δ^2)+(T'+2*s)*H/δ+2*M+s*T'/(δ^2*M) at hw
    have hp := mul_le_mul_of_nonneg_left hTr hs
    have h₁ := div_le_div_of_nonneg_right hp (mul_nonneg mixed_alpha_pos.le (sq_nonneg δ))
    have h₂ := div_le_div_of_nonneg_right hp (show 0 ≤ δ^2*(M : ℝ) by positivity)
    have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_right hTr (2*s)) (show 0 ≤ H by linarith)) hd'.le
    linarith only [hw,h₁,h₂,h₃]
  have hi := class_six_inside_tail hc hd hdn hrR hG₂
  dsimp only at hi
  have hi' : inside-s^2/(2*mixedAlpha*δ^2) ≤ s*H/δ+M/2+s^2/(2*δ^2*M) := by
    have hi' : inside ≤ s^2/(2*mixedAlpha*δ^2)+s*H/δ+M/2+s^2/(2*δ^2*M) := by
      simpa only [inside,gcdSlots,filter_filter,and_comm,s,H,δ,M] using hi
    linarith only [hi']
  have hsum : y+z ≤ n := by
    have hcc : (c : ℝ) ≤ L := by exact_mod_cast hcL
    dsimp [y,z]
    have hrn : (r : ℝ) ≤ n := by exact_mod_cast hrR.trans hRn
    linarith only [hcc,hrn,he]
  have hd1 : (1 : ℝ) ≤ n/δ := (le_div_iff₀ hd').mpr
    (by simpa only [one_mul,δ] using (show (d : ℝ) ≤ n by exact_mod_cast (show d ≤ n by omega)))
  have hep : endpoint-y*z/δ^2 ≤ 2*(n : ℝ)/δ := by
    have h := div_le_div_of_nonneg_right hsum hd'.le
    have heq : endpoint-y*z/δ^2 = (y+z)/δ+1 := by dsimp [endpoint]; ring
    rw [heq]
    have htwo : (2 : ℝ)*n/δ = n/δ+n/δ := by ring
    rw [htwo]
    linarith only [h,hd1]
  have hr' : (R : ℝ)-s = r := by dsimp [s]; ring
  have he' : (c : ℝ)-y = e := by dsimp [y]; ring
  have ht := mixed_class_six_aggregate_rounding (R := (R : ℝ)) (c := (c : ℝ))
    (z := z) (s := s) (y := y) (n := (n : ℝ)) (d := δ) (m := (M : ℝ)) (H := H)
    (first := first-e*z/(mixedAlpha*δ^2)) (cross := cross-s*r/(mixedAlpha*δ^2))
    hs hz (by rwa [he']) (by rwa [hr']) hy hR hd' hH hm hnM
    (by rw [he']; exact hf') (by rw [hr']; exact hx') hi' hep hmup
  have hα : (1 : ℝ) ≤ mixedAlpha := by
    have hs : Summable fun d : ℕ => 1/(d : ℝ)^2 := by
      simpa only [one_div] using (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
    simpa only [mixedAlpha,sum_singleton,Nat.cast_one,one_pow,div_one] using
      hs.sum_le_tsum ({1} : Finset ℕ) (fun _ _ => by positivity)
  have hcoef : e*z/(mixedAlpha*δ^2) ≤ e*z/δ^2 := by
    apply div_le_div_of_nonneg_left (show 0 ≤ e*z by positivity) (sq_pos_of_pos hd')
    exact le_mul_of_one_le_left (sq_nonneg δ) hα
  have hlead : y*z/δ^2+e*z/δ^2+s*r/(mixedAlpha*δ^2)+s^2/(2*mixedAlpha*δ^2) =
      c*z/δ^2+(s*(R : ℝ)-s^2/2)/(mixedAlpha*δ^2) := by dsimp [y,s]; ring
  change ((Q.card : ℝ)+T.card) ≤ c*z/δ^2+
    (s*(R : ℝ)-s^2/2)/(mixedAlpha*δ^2)+((n : ℝ)/δ)*(3*H+7)
  linarith only [halloc,ht,hcoef,hlead]

#print axioms class_six_nonempty_ap_bound

end Erdos272.Nonstarred
