import Nonstarred.NearStarLean.ExceptionalCatalogue
import Mathlib.Data.Finset.Prod

namespace Erdos272.Nonstarred

open Finset

theorem interval_forbids_defective_endpoint_charge {n c u v : ℕ} {F : Finset (Finset ℕ)}
    {A : Finset ℕ} (hF : Admissible n F) (hA : A ∈ F)
    (hcu : u ≤ c) (hcv : c ≤ v) (hdef : DefectCharge A c {u,v}) :
    Icc u v ∉ F := by
  obtain ⟨_,x,y,z,he,ht⟩ := hdef
  have hcap : ({x,y,z} : Finset ℕ) ⊆ Icc u v := by
    rw [← he]
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hAP : NonemptyAP (Icc u v) := by
    refine ⟨u,1,v-u+1,by decide,by omega,fun w => ?_⟩
    rw [mem_Icc]
    constructor
    · intro hw
      exact ⟨w-u,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  intro hI
  by_cases h : A = Icc u v
  · have hmem₁ : x ∈ Icc u v := hcap (by simp)
    have hmem₂ : y ∈ Icc u v := hcap (by simp)
    have hmem₃ : z ∈ Icc u v := hcap (by simp)
    exact ht.2.2.2.2.2 (h.symm ▸ tripleHull_subset_of_AP hAP hmem₁ hmem₂ hmem₃)
  · exact defectiveTriple_private hF.1.1 hA hI h ht
      ⟨hcap (by simp),hcap (by simp),hcap (by simp)⟩

theorem mixed_class_five_slots {n c : ℕ} {F : Finset (Finset ℕ)}
    {C X : Finset ℕ} {intervals witnesses : Finset (ℕ × ℕ)}
    (hF : Admissible n F)
    (hInt : intervals ⊆ C ×ˢ X) (hW : witnesses ⊆ C ×ˢ X)
    (hC : ∀ x ∈ C, x ≤ c) (hX : ∀ x ∈ X, c ≤ x)
    (hi : ∀ p ∈ intervals, Icc p.1 p.2 ∈ F)
    (hw : ∀ p ∈ witnesses, ∃ A ∈ F, DefectCharge A c {p.1,p.2}) :
    intervals.card+witnesses.card ≤ C.card*X.card := by
  have hd : Disjoint intervals witnesses := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hInt hp)
    obtain ⟨A,hA,hdef⟩ := hw p hq
    exact interval_forbids_defective_endpoint_charge hF hA (hC _ h₁) (hX _ h₂) hdef
      (hi p hp)
  have h := card_le_card (union_subset hInt hW)
  rwa [card_union_of_disjoint hd,card_product] at h

theorem mixed_class_two_paired_budget {R ell p n : ℕ}
    {A I D : Finset ℕ}
    (hR : R ≤ ell) (he : ell ≤ p) (hp : p ≤ n+1)
    (hA : A ⊆ Ioc R ell) (hI : I ⊆ Ico ell p) (hD : D ⊆ Icc p n) :
    A.card+I.card+D.card ≤ n-R+1 := by
  have h₁ := card_le_card hA
  have h₂ := card_le_card hI
  have h₃ := card_le_card hD
  rw [Nat.card_Ioc] at h₁
  rw [Nat.card_Ico] at h₂
  rw [Nat.card_Icc] at h₃
  omega

#print axioms mixed_class_five_slots
#print axioms mixed_class_two_paired_budget

end Erdos272.Nonstarred
