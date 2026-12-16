import Nonstarred.OneSidedAllocationLean.PrivateCatalogue
import Nonstarred.RefinedTailLean.EndpointCount

namespace Erdos272.Nonstarred

open Finset

theorem class_four_cross_slots {n L R : ℕ} {Q : Finset (ℕ × ℕ)}
    (hQ : Q ⊆ Ioc L R ×ˢ Ioc R n) : Q.card ≤ (R-L)*(n-R) := by
  simpa only [card_product,Nat.card_Ioc] using card_le_card hQ

theorem class_five_joint_slots {n c R : ℕ} {F : Finset (Finset ℕ)} {Q T : Finset (ℕ × ℕ)}
    (hcR : c ≤ R) (hq : Q ⊆ Icc 1 c ×ˢ Ioc R n) (ht : T ⊆ Icc 1 c ×ˢ Ioc R n)
    (hpriv : ∀ p ∈ Q, ¬ CoveredByRootedAP F c {p.1,p.2})
    (hap : ∀ p ∈ T, Icc p.1 p.2 ∈ F) :
    Q.card+T.card ≤ c*(n-R) := by
  have hdis : Disjoint Q T := by
    rw [disjoint_left]
    intro p hp hpt
    obtain ⟨hleft,hright⟩ := mem_product.mp (hq hp)
    have hp₁ := (mem_Icc.mp hleft).2
    have hp₂ := (mem_Ioc.mp hright).1
    apply hpriv p hp
    refine ⟨Icc p.1 p.2,hap p hpt,?_,?_⟩
    · refine ⟨p.1,1,p.2-p.1+1,by decide,by omega,?_⟩
      intro u
      constructor
      · intro h
        have h := mem_Icc.mp h
        exact ⟨u-p.1,by omega,by simp; omega⟩
      · rintro ⟨i,hi,rfl⟩
        simp only [mul_one]
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h := card_le_card (union_subset hq ht)
  rw [card_union_of_disjoint hdis,card_product,Nat.card_Icc,Nat.card_Ioc] at h
  simpa using h

theorem class_three_at_fixed_step {n L R d : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (hd : 0 < d) (hdn : d ≤ n) (hLR : L ≤ R)
    (hends : ∀ A ∈ S, ∃ a k : ℕ, 0 < k ∧ a ∈ Icc 1 L ∧ a+(k-1)*d ∈ Ioc R n ∧
      ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d) :
    (S.card : ℝ) ≤ ((L : ℝ)*(n-R : ℕ))/(d : ℝ)^2 + 2*(n : ℝ)/d := by
  by_cases hR : R < n
  · by_cases hL : 0 < L
    · have h := fixed_step_endpoint_rectangle hF hS hd (a := 1) (b := L) (u := R+1) (v := n)
        (fun A hA => by
          obtain ⟨a,k,hk,ha,hb,hr⟩ := hends A hA
          exact ⟨a,k,hk,ha,mem_Icc.mpr ⟨(mem_Ioc.mp hb).1,(mem_Ioc.mp hb).2⟩,hr⟩)
      have hc : (S.card : ℝ) ≤
          (((((L-1)/d : ℕ) : ℝ)+1))*(((((n-(R+1))/d : ℕ) : ℝ)+1)) := by exact_mod_cast h
      let X : ℝ := (n-R : ℕ)
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hf (t : ℕ) : ((t/d : ℕ) : ℝ) ≤ (t : ℝ)/d :=
        (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self t d)
      have h₁ : (((L-1)/d : ℕ) : ℝ)+1 ≤ (L : ℝ)/d+1 := by
        have hle : ((L-1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
        exact add_le_add_right ((hf _).trans (div_le_div_of_nonneg_right hle hd'.le)) _
      have h₂ : (((n-(R+1))/d : ℕ) : ℝ)+1 ≤ X/d+1 := by
        have hle : ((n-(R+1) : ℕ) : ℝ) ≤ X := by
          dsimp [X]
          exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ R) n
        exact add_le_add_right ((hf _).trans (div_le_div_of_nonneg_right hle hd'.le)) _
      have hprod := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      have hX : 0 ≤ X := by positivity
      have hXL : X+(L : ℝ) ≤ n := by
        dsimp [X]
        exact_mod_cast (show n-R+L ≤ n by omega)
      have hdN : (d : ℝ) ≤ n := by exact_mod_cast hdn
      have hn : (1 : ℝ) ≤ n/d := (le_div_iff₀ hd').mpr (by simpa using hdN)
      have hsum := div_le_div_of_nonneg_right hXL hd'.le
      dsimp [X] at hprod hsum
      have he : ((L : ℝ)/d+1)*(((n-R : ℕ) : ℝ)/d+1) =
          L*(n-R : ℕ)/(d : ℝ)^2+(L+(n-R : ℕ))/(d : ℝ)+1 := by ring
      rw [he,add_div] at hprod
      rw [add_div] at hsum
      have htwo : (2 : ℝ)*n/d = n/d+n/d := by ring
      rw [htwo]
      linarith only [hc,hprod,hsum,hn]
    · have he : S = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro A hA
        obtain ⟨a,k,hk,ha,_,_⟩ := hends A hA
        have := mem_Icc.mp ha
        omega
      rw [he,card_empty,Nat.cast_zero]
      positivity
  · have he : S = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro A hA
      obtain ⟨a,k,hk,_,hb,_⟩ := hends A hA
      have := mem_Ioc.mp hb
      omega
    rw [he,card_empty,Nat.cast_zero]
    positivity

#print axioms class_four_cross_slots
#print axioms class_five_joint_slots
#print axioms class_three_at_fixed_step

end Erdos272.Nonstarred
