import Nonstarred.NearStarLean.Reserved
import Nonstarred.InducedPaths.Gap
import Mathlib.Data.Finset.Max

namespace Erdos272.Nonstarred

open Finset

theorem exceptional_interval_missing {n c u w v : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) {A : Finset ℕ} (hA : A ∈ F)
    (hcu : c < u) (huw : u < w) (hwv : w < v)
    (hcA : c ∈ A) (huA : u ∈ A) (hwA : w ∈ A) (hvA : v ∈ A)
    (hgap : ∀ t ∈ A, u < t → t < w → False)
    (hsmall : tripleHull c u w ⊆ A) (hbad : ¬ tripleHull c u v ⊆ A) :
    Icc u v ∉ F := by
  intro hI
  have hne : A ≠ Icc u v := fun he => by
    have := (mem_Icc.mp (he ▸ hcA)).1
    omega
  have hAP := hF.1.1.2 A hA (Icc u v) hI hne
  have hm {x : ℕ} (hx : x ∈ A) (hu : u ≤ x) (hv : x ≤ v) : x ∈ A ∩ Icc u v :=
    mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨hu,hv⟩⟩
  have htail : tripleHull u w v ⊆ A :=
    (tripleHull_subset_of_AP hAP (hm huA le_rfl (by omega))
       (hm hwA huw.le hwv.le) (hm hvA (by omega) le_rfl)).trans inter_subset_left
  have hd₁ := left_gap_hull_step huw hcu hgap hsmall
  have hd₂ := right_gap_hull_step huw hwv hgap htail
  have hu : w-u ∣ u-c := hd₁ ▸ Nat.gcd_dvd_left (u-c) (w-c)
  have hvu : w-u ∣ v-u := hd₂ ▸ Nat.gcd_dvd_right (w-u) (v-u)
  have hvc : w-u ∣ v-c := by
    have he : (u-c)+(v-u) = v-c := by omega
    exact he ▸ Nat.dvd_add hu hvu
  apply hbad
  intro t ht
  obtain ⟨hctv,hdiv⟩ := mem_filter.mp ht
  obtain ⟨hct,htv⟩ := mem_Icc.mp hctv
  have hdt := dvd_trans (Nat.dvd_gcd hu hvc) hdiv
  by_cases htw : t ≤ w
  · apply hsmall
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨hct,htw⟩, hd₁.symm ▸ hdt⟩
  · apply htail
    apply mem_filter.mpr
    have he : (t-c)-(u-c) = t-u := by omega
    have htu : w-u ∣ t-u := he ▸ Nat.dvd_sub hdt hu
    exact ⟨mem_Icc.mpr ⟨by omega,htv⟩, hd₂.symm ▸ htu⟩

theorem exceptional_interval_missing_of_min_gap {n c u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) {A B : Finset ℕ} (hA : A ∈ F) (hB : B ∈ F)
    (hcu : c < u) (hcA : c ∈ A) (huA : u ∈ A) (hvA : v ∈ A)
    (hinside : B ⊆ Ioo u v) (hbad : ¬ tripleHull c u v ⊆ A)
    (hmin : ∀ w ∈ A, u < w → w < v → tripleHull c u w ⊆ A) :
    Icc u v ∉ F := by
  have hne : A ≠ B := fun he => by
    have := (mem_Ioo.mp (hinside (he ▸ hcA))).1
    omega
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
    (nonemptyAP_ne_empty (hF.1.1.2 A hA B hB hne))
  let S := A.filter fun t => u < t ∧ t < v
  have hS : S.Nonempty := by
    have hx' := mem_Ioo.mp (hinside (mem_inter.mp hx).2)
    exact ⟨x,mem_filter.mpr ⟨(mem_inter.mp hx).1,hx'⟩⟩
  let w := S.min' hS
  obtain ⟨hwA,huw,hwv⟩ := mem_filter.mp (min'_mem S hS)
  have hgap : ∀ t ∈ A, u < t → t < w → False := by
    intro t ht htu htw
    have h := min'_le S t (mem_filter.mpr ⟨ht,htu,htw.trans hwv⟩)
    exact (not_lt_of_ge h) htw
  exact exceptional_interval_missing hF hA hcu huw hwv hcA huA hwA hvA hgap
    (hmin w hwA huw hwv) hbad

#print axioms exceptional_interval_missing_of_min_gap

end Erdos272.Nonstarred
