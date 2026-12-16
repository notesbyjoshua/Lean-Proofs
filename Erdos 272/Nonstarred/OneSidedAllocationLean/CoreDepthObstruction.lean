import Nonstarred.OneSidedAllocationLean.LongestCore
import Nonstarred.OneSidedAllocationLean.ClassSixRegions

namespace Erdos272.Nonstarred

open Finset

theorem smaller_step_core_intersection_impossible {A P B : Finset ℕ}
    {a d k i h e : ℕ}
    (hsmall : 0 < e) (hed : e < d) (hdiv : e ∣ d)
    (hBA : B ⊆ A) (hAP : APWithStep B e)
    (hP : ∀ x, x ∈ P ↔ ∃ j < k, x = a+j*d)
    (hclose : (A \ P).card ≤ h)
    (hstart : a+i*d ∈ B) (hend : a+(i+h+1)*d ∈ B) : False := by
  let f := fun j : ℕ => a+(i+j)*d+e
  have hd : 0 < d := hsmall.trans hed
  have h₁ (j : ℕ) (hj : j ∈ range (h+1)) : f j ∈ B := by
    have hj' : j ≤ h := by have := mem_range.mp hj; omega
    have hx : a+i*d ≤ f j := by
      dsimp [f]
      rw [Nat.add_mul]
      omega
    have hspan : (i+j+1)*d ≤ (i+h+1)*d := Nat.mul_le_mul_right d (by omega)
    have hy : f j ≤ a+(i+h+1)*d := by
      dsimp [f]
      rw [Nat.add_mul] at hspan
      omega
    have hdiv' : e ∣ f j-(a+i*d) := by
      have he : f j-(a+i*d) = j*d+e := by
        dsimp [f]
        rw [Nat.add_mul]
        omega
      rw [he]
      exact Nat.dvd_add (hdiv.trans (dvd_mul_left d j)) (dvd_refl e)
    have hmod := (Nat.modEq_iff_dvd' hx).mpr hdiv'
    have hdo : e ∣ offsetMagnitude (a+i*d) (f j) := offset_dvd_iff_modEq.mpr hmod.symm
    have hg : e ∣ (offsetMagnitude (a+i*d) (f j)).gcd (offsetMagnitude (a+i*d) (f j)) :=
      Nat.dvd_gcd hdo hdo
    exact rooted_ap_covers_right_gcd_pair hsmall hAP hstart ⟨_,hend,hy⟩ hx le_rfl hg (by simp)
  have h₂ (j : ℕ) : f j ∉ P := by
    intro hj
    obtain ⟨l,hl,he⟩ := (hP _).mp hj
    have hlt : (i+j)*d < l*d := by dsimp [f] at he; omega
    have hgt : l*d < (i+j+1)*d := by
      rw [Nat.add_mul]
      dsimp [f] at he
      omega
    have := Nat.lt_of_mul_lt_mul_right hlt
    have := Nat.lt_of_mul_lt_mul_right hgt
    omega
  have h := card_le_card_of_injOn f (s := range (h+1)) (t := A \ P) (by
    intro j hj
    exact mem_sdiff.mpr ⟨hBA (h₁ j hj),h₂ j⟩) (by
    intro j hj l hl he
    change f j = f l at he
    dsimp [f] at he
    have hmul : (i+j)*d = (i+l)*d := by omega
    have := (Nat.mul_left_inj hd.ne').mp hmul
    omega)
  rw [card_range] at h
  omega

#print axioms smaller_step_core_intersection_impossible

end Erdos272.Nonstarred
