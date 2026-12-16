import Nonstarred.OneSidedAssemblyLean.ClassSixEmpty

namespace Erdos272.Nonstarred

open Finset

theorem actual_class_six_at_step {n c L R d : ℕ} {F : Finset (Finset ℕ)}
    (hc : 1 ≤ c) (hcL : c ≤ L) (hLR : L ≤ R) (hRn : R ≤ n)
    (hd : 0 < d) (hdn : d ≤ n-1)
    (Q T : Finset (ℕ × ℕ))
    (hQ : ∀ p ∈ Q, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 ≠ c ∧ L < p.2 ∧ p.2 ≤ R ∧
      (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d)
    (hT : T ⊆ Icc 1 c ×ˢ Ioc L R)
    (hpriv : ∀ p ∈ Q, ¬ CoveredByRootedAP F c {p.1,p.2})
    (hreal : ∀ p ∈ T, ∃ A ∈ F, NonemptyAP A ∧ c ∈ A ∧ p.1 ∈ A ∧ p.2 ∈ A ∧
      APWithStep A d) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ (R-L : ℕ) ∧
      ((Q.card : ℝ)+T.card) ≤
        c*((R-L : ℕ)-s)/(d : ℝ)^2+
          (s*(R : ℝ)-s^2/2)/(mixedAlpha*(d : ℝ)^2)+
            ((n : ℝ)/d)*(3*(harmonic ((n-1)/d) : ℝ)+7) := by
  classical
  have hwidth : ((R-L : ℕ) : ℝ) = (R : ℝ)-L := Nat.cast_sub hLR
  by_cases hT' : T.Nonempty
  · obtain ⟨lo,hlo,hlo'⟩ := exists_min_image T Prod.fst hT'
    obtain ⟨hi,hhi,hhi'⟩ := exists_max_image T Prod.snd hT'
    obtain ⟨hloI,_⟩ := mem_product.mp (hT hlo)
    obtain ⟨_,hhiI⟩ := mem_product.mp (hT hhi)
    have hloI' := mem_Icc.mp hloI
    have hhiI' := mem_Ioc.mp hhiI
    obtain ⟨B,hBF,_,hBc,_,hBr,hBd⟩ := hreal hi hhi
    have hT'' : T ⊆ Icc lo.1 c ×ˢ Ioc L hi.2 := by
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hT hp)
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hlo' _ hp,(mem_Icc.mp h₁).2⟩,
        mem_Ioc.mpr ⟨(mem_Ioc.mp h₂).1,hhi' _ hp⟩⟩
    have h := class_six_nonempty_ap_bound hd hdn hloI'.1 hloI'.2 hcL hhiI'.1.le
      hhiI'.2 hRn hQ hT'' hpriv hreal hBF hBc hBr hBd
    refine ⟨(R : ℝ)-hi.2,sub_nonneg.mpr (by exact_mod_cast hhiI'.2),?_,?_⟩
    · rw [hwidth]
      exact sub_le_sub_left (by exact_mod_cast hhiI'.1.le) _
    · rw [hwidth]
      have he : (R : ℝ)-L-((R : ℝ)-hi.2) = (hi.2 : ℝ)-L := by ring
      rw [he]
      exact h
  · have h := class_six_empty_ap_bound hc hcL hLR hRn hd hdn hQ
    refine ⟨(R-L : ℕ),by positivity,le_rfl,?_⟩
    rw [not_nonempty_iff_eq_empty.mp hT',card_empty,Nat.cast_zero,add_zero,hwidth,sub_self, mul_zero,
      zero_div,zero_add]
    exact h

#print axioms actual_class_six_at_step

end Erdos272.Nonstarred
