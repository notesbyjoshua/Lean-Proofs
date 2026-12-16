import Nonstarred.OneSidedAllocationLean.ShorterCrossPair
import Nonstarred.EndpointAnchors.EndpointBounds

namespace Erdos272.Nonstarred

open Finset

private theorem nonempty_interval_ap {a b : ℕ} (hab : a ≤ b) : NonemptyAP (Icc a b) := by
  refine ⟨a,1,b-a+1,by decide,by omega,?_⟩
  intro x
  simp only [mem_Icc,mul_one]
  constructor
  · intro h
    exact ⟨x-a,by omega,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨by omega,by omega⟩

theorem class_two_pair_only_end_bound {n i j p l : ℕ} {F : Finset (Finset ℕ)}
    {A : Finset ℕ} (hF : Admissible n F) (hA : A ∈ F) (hB : Icc j l ∈ F)
    (hij : i < j) (hjl : j ≤ l) (hi : i ∈ A)
    (hpair : A ∩ Icc i p = {i,p}) : p ≤ l := by
  by_contra! hp
  have hne : A ≠ Icc j l := fun he => by
    have := (mem_Icc.mp (he ▸ hi)).1
    omega
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
    (nonemptyAP_ne_empty (hF.1.1.2 A hA _ hB hne))
  obtain ⟨hxA,hxI⟩ := mem_inter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hxI
  have hxp : x ∈ ({i,p} : Finset ℕ) := hpair ▸ mem_inter.mpr
    ⟨hxA,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  simp only [mem_insert,mem_singleton] at hxp
  omega

theorem class_two_non_ap_end_bound {n i p l : ℕ} {F : Finset (Finset ℕ)}
    {A : Finset ℕ} (hF : Admissible n F) (hA : A ∈ F) (hB : Icc i l ∈ F)
    (hip : i ≤ p) (hi : i ∈ A) (hne : A ≠ Icc i l)
    (hNA : ¬ NonemptyAP (A ∩ Icc i p)) : l < p := by
  by_contra! hpl
  have hsub : Icc i p ⊆ Icc i l := Icc_subset_Icc le_rfl hpl
  have he : (A ∩ Icc i l) ∩ Icc i p = A ∩ Icc i p := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hsub h.2⟩,h.2⟩⟩
  have hne' : ((A ∩ Icc i l) ∩ Icc i p).Nonempty := by
    rw [he]
    exact ⟨i,mem_inter.mpr ⟨hi,mem_Icc.mpr ⟨le_rfl,hip⟩⟩⟩
  apply hNA
  rw [← he]
  exact nonemptyAP_inter (hF.1.1.2 A hA _ hB hne) (nonempty_interval_ap hip) hne'

#print axioms class_two_pair_only_end_bound
#print axioms class_two_non_ap_end_bound

end Erdos272.Nonstarred
