import Nonstarred.OneSidedAssemblyLean.ClassSixActual
import Nonstarred.MixedAvoiderLean.OneSidedActual

namespace Erdos272.Nonstarred

open Finset

private theorem harmonic_mono_here {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  unfold harmonic
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

theorem one_sided_six_class_sum {n c L R : ℕ}
    {family discarded apDel pairDel exceptional classTwo classThree classFour classFive : ℝ}
    {K : Finset ℕ} (six s : ℕ → ℝ)
    (hn : 1 ≤ n) (hLR : L ≤ R)
    (hK : K ⊆ Icc 1 (n-1))
    (hcover : family ≤ discarded+apDel+pairDel+exceptional+classTwo+classThree+
      classFour+classFive+∑ d ∈ K, six d)
    (hdiscarded : discarded ≤ 105*(n : ℝ))
    (hAP : apDel ≤ 3*(n : ℝ)*(1+Real.log n))
    (hpair : pairDel ≤ 2*(n : ℝ))
    (hEx : exceptional ≤ n*tailExceptions (Real.log n))
    (h₂ : classTwo ≤ (L-c : ℕ)*(n-R : ℕ)+4*(n : ℝ))
    (h₃ : classThree ≤ (mixedAlpha-1)*L*(n-R : ℕ)+2*(n : ℝ)*(1+Real.log n))
    (h₄ : classFour ≤ (R-L : ℕ)*(n-R : ℕ))
    (h₅ : classFive ≤ c*(n-R : ℕ))
    (hcL : c ≤ L)
    (h₆ : ∀ d ∈ K, six d ≤
      c*((R-L : ℕ)-s d)/(d : ℝ)^2+
        (s d*(R : ℝ)-(s d)^2/2)/(mixedAlpha*(d : ℝ)^2)+
          ((n : ℝ)/d)*(3*(harmonic ((n-1)/d) : ℝ)+7)) :
    family ≤ mixedAlpha*L*(n-R : ℕ)+(R-L : ℕ)*(n-R : ℕ) +
      (∑ d ∈ K, (1/(mixedAlpha*(d : ℝ)^2))*
        (mixedAlpha*c*((R-L : ℕ)-s d)+s d*(L+(R-L : ℕ))-(s d)^2/2))+
        n*tailMixedError (Real.log n) := by
  let H := 1+Real.log (n : ℝ)
  let J := H^2/2+H-1/2
  let r := ((R-L : ℕ) : ℝ)
  let x := ((n-R : ℕ) : ℝ)
  let lead := fun d : ℕ => (1/(mixedAlpha*(d : ℝ)^2))*
        (mixedAlpha*c*(r-s d)+s d*(L+r)-(s d)^2/2)
  let e := fun d : ℕ => ((n : ℝ)/d)*(3*(harmonic ((n-1)/d) : ℝ)+7)
  have hterm : ∀ d ∈ K, six d ≤ lead d+e d := by
    intro d hd
    have hr : (L : ℝ)+r = R := by dsimp [r]; rw [Nat.cast_sub hLR]; ring
    have he : c*(r-s d)/(d : ℝ)^2+
        (s d*(R : ℝ)-(s d)^2/2)/(mixedAlpha*(d : ℝ)^2) = lead d := by
      dsimp only [lead]
      rw [hr]
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by have := (mem_Icc.mp (hK hd)).1; omega)
      field_simp [mixed_alpha_pos.ne',hd'] <;> ring
    have h := h₆ d hd
    change six d ≤ _ + e d at h
    rw [he] at h
    exact h
  have hs := sum_le_sum hterm
  rw [sum_add_distrib] at hs
  have he : (∑ d ∈ K, e d) ≤ (n : ℝ)*(3*J+7*H) := by
    apply mixed_class_six_rounding_sum hn K
      (fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp (hK hd)).1,(mem_Icc.mp (hK hd)).2.trans (Nat.sub_le _ _)⟩)
    intro d _
    have hmono := harmonic_mono_here (Nat.div_le_div_right (c := d) (Nat.sub_le n 1))
    have hmono' : (harmonic ((n-1)/d) : ℝ) ≤ harmonic (n/d) := by exact_mod_cast hmono
    dsimp [e]
    exact mul_le_mul_of_nonneg_left (by linarith only [hmono']) (by positivity)
  have err : (n : ℝ)*(111+12*H+3*J+tailExceptions (Real.log n)) =
      n*tailMixedError (Real.log n) := by
    dsimp [H,J,tailMixedError]
    ring
  have htwo : classTwo ≤ ((L : ℝ)-c)*x+4*(n : ℝ) := by
    simpa only [x,Nat.cast_sub hcL] using h₂
  change family ≤ mixedAlpha*L*x+r*x+(∑ d ∈ K, lead d)+_
  rw [← err]
  change classThree ≤ _+2*(n : ℝ)*H at h₃
  change apDel ≤ 3*(n : ℝ)*H at hAP
  change classFour ≤ r*x at h₄
  change classFive ≤ (c : ℝ)*x at h₅
  change classThree ≤ (mixedAlpha-1)*L*x+2*(n : ℝ)*H at h₃
  nlinarith only [hcover,hdiscarded,hAP,hpair,hEx,htwo,h₃,h₄,h₅,hs,he]

#print axioms one_sided_six_class_sum

end Erdos272.Nonstarred
