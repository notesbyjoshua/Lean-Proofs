import Nonstarred.OneSidedAllocationLean.GapWeightSupply
import Nonstarred.MixedAvoiderLean.LargeCrooked
import Nonstarred.RefinedTailLean.CenterSelection

namespace Erdos272.Nonstarred

open Finset

noncomputable def deepLargeMembers (F : Finset (Finset ℕ)) (t h : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (largeMembers (crookedMembers F) t).filter fun A =>
    ∀ P, LongestAPCore A P → h+1 ≤ (A \ P).card

noncomputable def shallowLargeMembers (F : Finset (Finset ℕ)) (t h : ℕ) : Finset (Finset ℕ) :=
  largeMembers (crookedMembers F) t \ deepLargeMembers F t h

theorem shallow_large_member_core {F : Finset (Finset ℕ)} {A : Finset ℕ} {t h : ℕ}
    (hA : A ∈ shallowLargeMembers F t h) :
    ∃ P, LongestAPCore A P ∧ 1 ≤ (A \ P).card ∧ (A \ P).card ≤ h ∧
      t+1 ≤ P.card+h := by
  classical
  obtain ⟨hlarge,hnot⟩ := mem_sdiff.mp hA
  have hc : A ∈ F ∧ ¬ NonemptyAP A := mem_filter.mp (mem_filter.mp hlarge).1
  have hsize := (mem_filter.mp hlarge).2
  have hnot' : ¬ ∀ P, LongestAPCore A P → h+1 ≤ (A \ P).card := by
    intro h
    exact hnot (mem_filter.mpr ⟨hlarge,h⟩)
  push_neg at hnot'
  obtain ⟨P,hP,hsmall⟩ := hnot'
  have hne : A ≠ P := fun he => hc.2 (he.symm ▸ hP.2.1)
  have hss : P ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hP.1,Ne.symm hne⟩
  have hlt := card_lt_card hss
  have hcount := card_sdiff_add_card_eq_card hP.1
  exact ⟨P,hP,by omega,by omega,by omega⟩

theorem shallow_core_at_most_twelve_steps {n : ℕ} {F : Finset (Finset ℕ)}
    {A : Finset ℕ} (hn : 1220000 ≤ n) (hF : Admissible n F)
    (hA : A ∈ shallowLargeMembers F (n/12) 1000) :
    ∃ P a d k, LongestAPCore A P ∧ 1 ≤ (A \ P).card ∧ (A \ P).card ≤ 1000 ∧
      0 < d ∧ d ≤ 12 ∧ n/12+1 ≤ k+1000 ∧
      ∀ x, x ∈ P ↔ ∃ j < k, x = a+j*d := by
  classical
  obtain ⟨P,hP,h₁,h₂,hk⟩ := shallow_large_member_core hA
  obtain ⟨a,d,k,hd,hk₀,hr⟩ := hP.2.1
  have hcard : P.card = k := by
    have he : P = (range k).image (fun j => a+j*d) := by
      ext x
      simp only [hr,mem_image,mem_range]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    rw [he,card_image_of_injective,card_range]
    intro i j hij
    exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel hij)
  rw [hcard] at hk
  have hAF : A ∈ F := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hA).1).1).1
  have hhigh : a+(k-1)*d ≤ n := by
    have hp : a+(k-1)*d ∈ P := (hr _).mpr ⟨k-1,by omega,rfl⟩
    exact (hF.1.1.1 A hAF _ (hP.1 hp)).2
  have hd' : d ≤ 12 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (k-1) (show 13 ≤ d by omega)
    omega
  exact ⟨P,a,d,k,hP,h₁,h₂,hd,hd',hk,hr⟩

theorem large_crooked_105_from_selected_core_counts {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (core : ℕ → ℝ)
    (hcore : ∀ d ∈ Icc 1 12, core d ≤ min (4*(n : ℝ)) ((n : ℝ)^2/((((n/12 : ℕ) : ℝ)-2000)*d)) +
      (2*(n : ℝ)/(((n/12 : ℕ) : ℝ)-2000))*((n : ℝ)/(d : ℝ)+1)+
      1000*(n : ℝ)/(((n/12 : ℕ) : ℝ)-2000))
    (hsum : ((shallowLargeMembers F (n/12) 1000).card : ℝ) ≤ ∑ d ∈ Icc 1 12, core d) :
    ((largeMembers (crookedMembers F) (n/12)).card : ℝ) < 105*n := by
  classical
  let D := deepLargeMembers F (n/12) 1000
  let S := largeMembers (crookedMembers F) (n/12)
  have hDS : D ⊆ S := filter_subset _ _
  have hD := deep_large_member_bound (n := n) (t := n/12) (h := 1001) (S := D)
    (by omega) (by omega) (by decide) hF
    (fun A hA => (mem_filter.mp (mem_filter.mp (hDS hA)).1).1)
    (fun A hA => (mem_filter.mp (hDS hA)).2)
    (fun A hA => (mem_filter.mp hA).2)
  have hG : (S.card : ℝ) ≤ D.card+∑ d ∈ Icc 1 12, core d := by
    have he := card_sdiff_add_card_eq_card hDS
    have h' : (S.card : ℝ) = ((shallowLargeMembers F (n/12) 1000).card : ℝ)+D.card := by
      exact_mod_cast he.symm
    linarith only [h',hsum]
  have hn' : (1220000 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (n : ℝ)/12-1 ≤ ((n/12 : ℕ) : ℝ) := by
    have ht := Nat.mod_add_div n 12
    have hcast := congrArg (fun i : ℕ => (i : ℝ)) ht
    push_cast at hcast
    have h : ((n%12 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast (Nat.mod_lt n (by decide : 0 < 12)).le
    linarith only [h,hcast]
  exact large_crooked_105_from_core_counts core hn' hs hD hcore hG

#print axioms shallow_core_at_most_twelve_steps
#print axioms large_crooked_105_from_selected_core_counts

end Erdos272.Nonstarred
