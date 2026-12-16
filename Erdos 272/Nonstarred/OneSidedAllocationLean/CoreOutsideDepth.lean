import Nonstarred.OneSidedAllocationLean.LongestCore

namespace Erdos272.Nonstarred

open Finset

noncomputable def coreGapStarts (A : Finset ℕ) (a d k : ℕ) : Finset ℕ :=
  ((range (k-1)) \ progressionGapIndices a d k A).image (fun j => a+j*d)

theorem core_gap_start_count {A P : Finset ℕ} {a d k h L : ℕ}
    (hd : 0 < d) (hP : ∀ x, x ∈ P ↔ ∃ i < k, x = a+i*d)
    (hx : (A \ P).card ≤ h) (hlen : L+h ≤ k-1) : L ≤ (coreGapStarts A a d k).card := by
  have hi : Function.Injective (fun j : ℕ => a+j*d) := fun i j he =>
    (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel he)
  rw [coreGapStarts,card_image_of_injective _ hi]
  have h := usable_progression_gap_count hd hP (A := A)
  omega

theorem core_gap_start_witness {A P : Finset ℕ} {a d k u z : ℕ}
    (hd : 0 < d) (hP : LongestAPCore A P)
    (hrep : ∀ x, x ∈ P ↔ ∃ i < k, x = a+i*d)
    (hu : u ∈ coreGapStarts A a d k) (hz : z ∈ A \ P) :
    u ∈ A ∧ u+d ∈ A ∧ (DefectiveTriple A z u (u+d) ∨ DefectiveTriple A u (u+d) z) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  obtain ⟨h₁,h₂,h₃,hgap⟩ := usable_progression_gaps_are_consecutive hd hP.1 hrep hj
  have he : a+(j+1)*d = (a+j*d)+d := by ring
  rw [he] at h₂ h₃ hgap
  have hj₁ := mem_range.mp (mem_sdiff.mp hj).1
  have hk₁ : a+j*d ∈ P := (hrep _).mpr ⟨j,by omega,rfl⟩
  have hk₂ : (a+j*d)+d ∈ P := (hrep _).mpr ⟨j+1,by omega,he.symm⟩
  obtain ⟨hzA,hzP⟩ := mem_sdiff.mp hz
  exact ⟨h₁,h₂,longest_core_gap_private_witness hP hk₁ hk₂ h₃ hgap hzA hzP⟩

theorem selected_core_outside_multiplicity_in_slots {n d L h z : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (hd : 0 < d)
    (P : Finset ℕ → Finset ℕ) (a k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (hlen : ∀ A ∈ S, L+h ≤ k A-1)
    (hz : ∀ A ∈ S, z ∈ A \ P A)
    (U : Finset ℕ) (hU : ∀ A ∈ S, coreGapStarts A (a A) d (k A) ⊆ U) :
    S.card*L ≤ U.card := by
  classical
  let G := fun A => coreGapStarts A (a A) d (k A)
  have hspec {A : Finset ℕ} (hA : A ∈ S) {u : ℕ} (hu : u ∈ G A) :
      u ∈ A ∧ u+d ∈ A ∧ (DefectiveTriple A z u (u+d) ∨ DefectiveTriple A u (u+d) z) :=
    core_gap_start_witness hd (hcore A hA) (hrep A hA) hu (hz A hA)
  have hdis : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint (G A) (G B) := by
    intro A hA B hB hne
    rw [disjoint_left]
    intro u hu hv
    obtain ⟨hbu,hbd,_⟩ := hspec hB hv
    have hzB := (mem_sdiff.mp (hz B hB)).1
    rcases (hspec hA hu).2.2 with h | h
    · exact defectiveTriple_private hF.1.1 (hS hA) (hS hB) hne h ⟨hzB,hbu,hbd⟩
    · exact defectiveTriple_private hF.1.1 (hS hA) (hS hB) hne h ⟨hbu,hbd,hzB⟩
  have hsub : S.biUnion G ⊆ U := by
    intro u hu
    obtain ⟨A,hA,huA⟩ := mem_biUnion.mp hu
    exact hU A hA huA
  have hsum : (∑ A ∈ S, L) ≤ ∑ A ∈ S, (G A).card :=
    sum_le_sum (fun A hA => core_gap_start_count hd (hrep A hA) (hclose A hA) (hlen A hA))
  rw [← card_biUnion hdis,sum_const,nsmul_eq_mul] at hsum
  exact hsum.trans (card_le_card hsub)

theorem selected_core_outside_multiplicity {n d L h z : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (hd : 0 < d)
    (P : Finset ℕ → Finset ℕ) (a k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (hlen : ∀ A ∈ S, L+h ≤ k A-1)
    (hz : ∀ A ∈ S, z ∈ A \ P A) :
    S.card*L ≤ n := by
  have h := selected_core_outside_multiplicity_in_slots hF hS hd P a k hcore hrep hclose hlen hz
    (Icc 1 n) (by
      intro A hA u hu
      have h := core_gap_start_witness hd (hcore A hA) (hrep A hA) hu (hz A hA)
      exact mem_Icc.mpr (hF.1.1.1 A (hS hA) _ h.1))
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h

theorem selected_core_outside_multiplicity_in_residue {n d L h z r : ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hS : S ⊆ F)
    (hd : 0 < d) (hdn : d ≤ n)
    (P : Finset ℕ → Finset ℕ) (a k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (hlen : ∀ A ∈ S, L+h ≤ k A-1)
    (hz : ∀ A ∈ S, z ∈ A \ P A) (hr : ∀ A ∈ S, a A % d = r) :
    S.card*L ≤ n/d := by
  let U := (Icc 1 (n-d)).filter fun x => x % d = r
  have h := selected_core_outside_multiplicity_in_slots hF hS hd P a k hcore hrep hclose hlen hz
    U (by
      intro A hA u hu
      have hs := core_gap_start_witness hd (hcore A hA) (hrep A hA) hu (hz A hA)
      have hl := (hF.1.1.1 A (hS hA) _ hs.1).1
      have huv := (hF.1.1.1 A (hS hA) _ hs.2.1).2
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,by omega⟩,by simpa [Nat.add_mod] using hr A hA⟩)
  have hU := residue_interval_card (a := 1) (b := n-d) (d := d) (r := r)
  change U.card ≤ _ at hU
  have hN : ((n-d-1)/d)+1 ≤ n/d := by
    rw [← Nat.add_div_right _ hd]
    exact Nat.div_le_div_right (by omega)
  exact h.trans (hU.trans hN)

#print axioms core_gap_start_count
#print axioms selected_core_outside_multiplicity

end Erdos272.Nonstarred
