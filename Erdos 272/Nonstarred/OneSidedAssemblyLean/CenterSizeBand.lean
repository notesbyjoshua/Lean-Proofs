import Nonstarred.OneSidedAllocationLean.SelectedCoreBound
import Nonstarred.OneSidedAllocationLean.LargeMemberSplit

namespace Erdos272.Nonstarred

open Finset

noncomputable def shallowSizeBand (F : Finset (Finset ℕ)) (s t h : ℕ) : Finset (Finset ℕ) :=
  (shallowLargeMembers F s h).filter fun A => A.card ≤ t

theorem shallow_size_band_step_sum {n s t h : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hs : 3*h+2 ≤ s) :
    let L := s-2*h
    ((shallowSizeBand F s t h).card : ℝ) ≤
      ∑ d ∈ Icc 1 (n/L),
        (min (4*(n : ℝ)) ((n : ℝ)^2/((L : ℝ)*d))+
          (2*(n : ℝ)/L)*min (t : ℝ) ((n : ℝ)/d+1)+(n : ℝ)*h/L) := by
  dsimp only
  classical
  let L := s-2*h
  let S := shallowSizeBand F s t h
  have hL : 0 < L := by dsimp [L]; omega
  have hhex (A : Finset ℕ) : ∃ P : Finset ℕ, ∃ a d k : ℕ, A ∈ S →
      LongestAPCore A P ∧ (A \ P).Nonempty ∧ (A \ P).card ≤ h ∧
      L+h ≤ k-1 ∧ 2*h+3 ≤ k ∧ 0 < d ∧ d ≤ n/L ∧
      ∀ x, x ∈ P ↔ ∃ j < k, x = a+j*d := by
    by_cases hA : A ∈ S
    · have hf : A ∈ F := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hA).1).1).1).1
      obtain ⟨P,hP,hout,hclose,hlen⟩ := shallow_large_member_core (mem_filter.mp hA).1
      obtain ⟨a,d,k,hd,hk,hrep⟩ := hP.2.1
      have hcard : P.card = k := by
        have he : P = (range k).image (fun j => a+j*d) := by
          ext x
          simp only [hrep,mem_image,mem_range]
          exact exists_congr fun _ => and_congr_right fun _ => eq_comm
        rw [he,card_image_of_injective,card_range]
        intro i j he
        exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel he)
      rw [hcard] at hlen
      have hh : L+h ≤ k-1 := by dsimp [L]; omega
      have hhi := (hF.1.1.1 A hf _ (hP.1 ((hrep _).mpr ⟨k-1,by omega,rfl⟩))).2
      have hdL : d ≤ n/L := by
        apply (Nat.le_div_iff_mul_le hL).2
        have hm := Nat.mul_le_mul_left d (show L ≤ k-1 by omega)
        rw [Nat.mul_comm d (k-1)] at hm
        omega
      exact ⟨P,a,d,k,fun _ => ⟨hP,card_pos.mp hout,hclose,hh,by omega,hd,hdL,hrep⟩⟩
    · exact ⟨∅,0,0,0,fun h => (hA h).elim⟩
  choose P a d k hp using hhex
  let K := Icc 1 (n/L)
  let T := fun j => S.filter fun A => d A = j
  have hcov : S ⊆ K.biUnion T := by
    intro A hA
    have h := hp A hA
    exact mem_biUnion.mpr ⟨d A,mem_Icc.mpr ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩,
      mem_filter.mpr ⟨hA,rfl⟩⟩
  have hcard : (S.card : ℝ) ≤ ∑ d ∈ K, ((T d).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  apply hcard.trans
  apply sum_le_sum
  intro j hj
  have hj' := mem_Icc.mp hj
  have hjn : j ≤ n := hj'.2.trans (Nat.div_le_self _ _)
  have hT {A : Finset ℕ} (hA : A ∈ T j) : A ∈ S ∧ d A = j := mem_filter.mp hA
  have hTF : T j ⊆ F := by
    intro A hA
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (hT hA).1).1).1).1).1
  have hRep (A : Finset ℕ) (hA : A ∈ T j) : ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*j := by
    intro x
    rw [← (hT hA).2]
    exact (hp A (hT hA).1).2.2.2.2.2.2.2 x
  by_cases hh : (t : ℝ) ≤ (n : ℝ)/j+1
  · rw [min_eq_left hh]
    exact selected_core_step_count_capped hF hTF hj'.1 hjn hL P a k
      (fun A hA => (hp A (hT hA).1).1) hRep
      (fun A hA => (hp A (hT hA).1).2.2.1)
      (fun A hA => (hp A (hT hA).1).2.1)
      (fun A hA => (hp A (hT hA).1).2.2.2.1)
      (fun A hA => (hp A (hT hA).1).2.2.2.2.1)
      (Nat.cast_nonneg t) (fun A hA => by
        exact_mod_cast (card_le_card (hp A (hT hA).1).1.1).trans (mem_filter.mp (hT hA).1).2)
  · rw [min_eq_right (le_of_not_ge hh)]
    exact selected_core_step_count hF hTF hj'.1 hjn hL P a k
      (fun A hA => (hp A (hT hA).1).1) hRep
      (fun A hA => (hp A (hT hA).1).2.2.1)
      (fun A hA => (hp A (hT hA).1).2.1)
      (fun A hA => (hp A (hT hA).1).2.2.2.1)
      (fun A hA => (hp A (hT hA).1).2.2.2.2.1)

#print axioms shallow_size_band_step_sum

end Erdos272.Nonstarred
