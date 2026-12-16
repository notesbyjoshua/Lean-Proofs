import Nonstarred.OneSidedAssemblyLean.ExceptionGeometry
import Nonstarred.OneSidedAssemblyLean.ReflectWitnesses

namespace Erdos272.Nonstarred

open Finset

def signedPoint (c : ℕ) (right : Bool) (d : ℕ) : ℕ :=
  if right then c+d else c-d

def sideLength (n c : ℕ) (right : Bool) : ℕ :=
  if right then n-c else c-1

def ExceptionalPairShape (n c t : ℕ) (T : Finset ℕ) : Prop :=
  (∃ left right : Bool, ∃ j k : ℕ, 0 < j ∧ 2 ≤ k ∧ j*k ≤ sideLength n c right ∧
    T = {signedPoint c left j, signedPoint c right (j*k)}) ∨
  (∃ side : Bool, ∃ g p q : ℕ, 0 < g ∧ Nat.Prime p ∧ Nat.Prime q ∧
    p < q ∧ q ≤ t ∧ g*p*q ≤ sideLength n c side ∧
    T = {signedPoint c side (g*p), signedPoint c side (g*q)})

private theorem point_by_magnitude {n c x : ℕ} (hc : c ∈ Icc 1 n) (hx : x ∈ Icc 1 n)
    (hne : x ≠ c) : ∃ side : Bool, x = signedPoint c side (offsetMagnitude c x) ∧
      0 < offsetMagnitude c x ∧ offsetMagnitude c x ≤ sideLength n c side := by
  obtain ⟨hc₁,hcn⟩ := mem_Icc.mp hc
  obtain ⟨hx₁,hxn⟩ := mem_Icc.mp hx
  by_cases h : c ≤ x
  · refine ⟨true,?_⟩
    simp only [signedPoint,sideLength,offsetMagnitude,Bool.true_eq,if_true]
    omega
  · refine ⟨false,?_⟩
    simp only [signedPoint,sideLength,offsetMagnitude,Bool.false_eq_true,if_false]
    omega

private theorem equidistant_pair_not_defective {A : Finset ℕ} {c x y : ℕ}
    (h : RootPairDefect A c x y)
    (he : offsetMagnitude c x = offsetMagnitude c y) : False := by
  have hxy := h.1
  have hne := root_pair_defect_distinct h
  obtain ⟨_,a,b,z,hD,hT⟩ := h
  have hxc : x < c := by unfold offsetMagnitude at he; omega
  have hcy : c < y := by unfold offsetMagnitude at he; omega
  have h₁ : a ∈ ({c,x,y} : Finset ℕ) := hT.symm ▸ (by simp : a ∈ ({a,b,z} : Finset ℕ))
  have h₂ : b ∈ ({c,x,y} : Finset ℕ) := hT.symm ▸ (by simp : b ∈ ({a,b,z} : Finset ℕ))
  have h₃ : z ∈ ({c,x,y} : Finset ℕ) := hT.symm ▸ (by simp : z ∈ ({a,b,z} : Finset ℕ))
  simp only [mem_insert,mem_singleton] at h₁ h₂ h₃
  have hs : a = x ∧ b = c ∧ z = y := by
    have := hD.1
    have := hD.2.1
    omega
  rw [hs.1,hs.2.1,hs.2.2] at hD
  apply hD.2.2.2.2.2
  intro t ht
  have hd : 0 < c-x := by omega
  have hyx : y-x = 2*(c-x) := by unfold offsetMagnitude at he; omega
  have hDvd : c-x ∣ y-x := by rw [hyx,mul_comm]; exact dvd_mul_right _ _
  obtain ⟨htI,hh⟩ := mem_filter.mp ht
  obtain ⟨hl,hu⟩ := mem_Icc.mp htI
  change (c-x).gcd (y-x) ∣ t-x at hh
  rw [Nat.gcd_eq_left_iff_dvd.mpr hDvd] at hh
  obtain ⟨k,hk⟩ := hh
  have hle : k ≤ 2 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← hk,mul_comm (c-x) 2,← hyx]
    omega
  have ht' : t = x ∨ t = c ∨ t = y := by
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl <;> omega
  rcases ht' with rfl | rfl | rfl
  · exact hD.2.2.1
  · exact hD.2.2.2.1
  · exact hD.2.2.2.2.1

theorem divisible_defective_pair_shape {n c t x y : ℕ} {A : Finset ℕ}
    (hc : c ∈ Icc 1 n) (hA : A ⊆ Icc 1 n) (hdef : RootPairDefect A c x y)
    (hdiv : offsetMagnitude c x ∣ offsetMagnitude c y ∨
      offsetMagnitude c y ∣ offsetMagnitude c x) :
    ExceptionalPairShape n c t {x,y} := by
  have hne := root_pair_defect_distinct hdef
  have hlat : offsetMagnitude c x ≠ offsetMagnitude c y :=
    equidistant_pair_not_defective hdef
  obtain ⟨sx,hx,hx₀,hxN⟩ := point_by_magnitude hc (hA (root_pair_defect_subset hdef (by simp))) hne.1
  obtain ⟨sy,hy,hy₀,hyN⟩ := point_by_magnitude hc (hA (root_pair_defect_subset hdef (by simp))) hne.2
  left
  rcases hdiv with h | h
  · obtain ⟨k,hk⟩ := h
    have hk₀ : k ≠ 0 := by
      intro he
      rw [he,mul_zero] at hk
      have := hy₀
      omega
    have hk₁ : k ≠ 1 := by
      intro he
      rw [he,mul_one] at hk
      exact hlat hk.symm
    have hk₂ : 2 ≤ k := by omega
    exact ⟨sx,sy,offsetMagnitude c x,k,hx₀,hk₂,by rw [← hk]; exact hyN,by
      conv_lhs => rw [hx,hy]
      rw [← hk]⟩
  · obtain ⟨k,hk⟩ := h
    have hk₀ : k ≠ 0 := by
      intro he
      rw [he,mul_zero] at hk
      have := hx₀
      omega
    have hk₁ : k ≠ 1 := by
      intro he
      rw [he,mul_one] at hk
      exact hlat hk
    have hk₂ : 2 ≤ k := by omega
    exact ⟨sy,sx,offsetMagnitude c y,k,hy₀,hk₂,by rw [← hk]; exact hxN,by
      conv_lhs => rw [hx,hy]
      rw [← hk,pair_comm]⟩

#print axioms divisible_defective_pair_shape

end Erdos272.Nonstarred
