import Nonstarred.Cutoff820.AllOrders.Deficiencies
import Nonstarred.Cutoff820.AllOrders.SieveLines
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

def gapSize (c x : ℕ) := (c-x)+(x-c)
def Near (A : Finset ℕ) (c x : ℕ) :=
  x ∈ A ∧ x ≠ c ∧ ∀ y ∈ A, y ≠ c → gapSize c x ≤ gapSize c y

variable {A P : Finset ℕ} {c x y z d : ℕ}

theorem gap_pos (h : x ≠ c) : 0 < gapSize c x := by unfold gapSize; omega

theorem gap_mod : c ≡ x [MOD d] ↔ d ∣ gapSize c x := by
  unfold gapSize
  rcases le_total c x with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.modEq_iff_dvd' h]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,← Nat.modEq_iff_dvd' h]
    exact ⟨fun h => h.symm,fun h => h.symm⟩

theorem first_step (hl : Line P d) (hd : 0 < d) (hc : c ∈ P)
    (hy : y ∈ P) (hne : y ≠ c) :
    ∃ t ∈ P, gapSize c t = d ∧ ((y < c ∧ t < c) ∨ (c < y ∧ c < t)) := by
  have h := hl c hc y hy
  have hh := Nat.le_of_dvd (gap_pos hne) (gap_mod.mp h.residue)
  unfold gapSize at hh
  rcases lt_or_gt_of_ne hne with h'|h'
  · have hcd : c-d ≤ c := by omega
    have hm : c-d ≡ c [MOD d] :=
      (Nat.modEq_iff_dvd' hcd).mpr (by rw [show c-(c-d) = d by omega])
    exact ⟨c-d,h.fill _ (by omega) (by omega) hm.symm,by unfold gapSize; omega,by omega⟩
  · exact ⟨c+d,h.fill _ (by omega) (by omega) (by simp [Nat.ModEq]),
      by unfold gapSize; omega,by omega⟩

theorem near_component (h : Near A c x) (hp : P ⊆ A) (hap : NonemptyAP P)
    (hc : c ∈ P) (hx : x ∈ P) : P ⊆ component A c (gapSize c x) := by
  obtain ⟨e,he,hl⟩ := line_of_ap hap
  obtain ⟨t,ht,ht',_⟩ := first_step hl he hc hx h.2.1
  have h₁ := h.2.2 t (hp ht) (by unfold gapSize at ht'; omega)
  have h₂ := Nat.le_of_dvd (gap_pos h.2.1) (gap_mod.mp (hl c hc x hx).residue)
  rw [show gapSize c x = e by omega]
  exact component_contains hp hl hc (dvd_refl _) (fun _ hz => (hl c hc _ hz).residue)

theorem near_defect (hc : c ∈ A) (h : Near A c x)
    (hz : z ∈ A \ component A c (gapSize c x)) :
    ({x,z} : Finset ℕ) ∈ deficiencies A c := by
  have hx : x ∈ component A c (gapSize c x) := by
    have hsub : ({c,x} : Finset ℕ) ⊆ A := insert_subset hc (singleton_subset_iff.mpr h.1)
    exact near_component h hsub (nonemptyAP_of_card_le_two ⟨c,by simp⟩ card_le_two)
      (by simp) (by simp) (by simp)
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  have hz₁ : z ≠ c := fun e => hz' (e.symm ▸ component_root hc _)
  have hz₂ : z ≠ x := fun e => hz' (e.symm ▸ hx)
  have he : ({x,z} : Finset ℕ) ⊆ A.erase c :=
    insert_subset (mem_erase.mpr ⟨h.2.1,h.1⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hz₁,hz⟩))
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨he,card_pair hz₂.symm⟩,
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hc (he.trans (erase_subset _ _)),?_⟩,?_⟩⟩
  · rw [card_insert_of_not_mem (by simp [h.2.1.symm,hz₁.symm]),card_pair hz₂.symm]
  · intro P hp hap hs
    exact hz' (near_component h hp hap (hs (by simp)) (hs (by simp)) (hs (by simp)))

theorem single_support (hc : c ∈ A) (ha : ¬NonemptyAP A)
    (hs : (deficiencies A c).card = 1) (h : Near A c x) :
    ∃ z ∈ A \ component A c (gapSize c x), deficiencies A c = {({x,z} : Finset ℕ)} ∧
      ∀ y ∈ A, y ≠ z → y ∈ component A c (gapSize c x) := by
  let d := gapSize c x
  have hne : (A \ component A c d).Nonempty := by
    by_contra he
    have hsub : A ⊆ component A c d := fun t ht => by
      by_contra h'
      exact he ⟨t,mem_sdiff.mpr ⟨ht,h'⟩⟩
    have heq := Subset.antisymm hsub (filter_subset _ _)
    have hl := component_line A c d
    rw [← heq] at hl
    exact ha (full_track_ap (gap_pos h.2.1) le_rfl hc (hl c hc))
  obtain ⟨z,hz⟩ := hne
  have heq := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (near_defect hc h hz))
    (by rw [card_singleton,hs])).symm
  refine ⟨z,hz,heq,?_⟩
  intro y hy hne
  by_contra hh
  have hm := near_defect hc h (mem_sdiff.mpr ⟨hy,hh⟩)
  rw [heq,mem_singleton] at hm
  have hxy : x ≠ y := by
    intro e
    have ht := (mem_powersetCard.mp (mem_filter.mp (near_defect hc h
      (mem_sdiff.mpr ⟨hy,hh⟩))).1).2
    simp [e] at ht
  have ht : y ∈ ({x,z} : Finset ℕ) := by rw [← hm]; simp
  simp [hxy.symm,hne] at ht

#print axioms single_support
end Erdos272.Nonstarred.Cutoff820.AllOrders
