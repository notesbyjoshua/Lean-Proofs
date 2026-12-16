import Nonstarred.OneSidedAllocationLean.LargeMemberSplit
import Nonstarred.OneSidedAllocationLean.SelectedCoreBound
import Nonstarred.MixedAvoiderLean.ParityStraddling

namespace Erdos272.Nonstarred

open Finset

theorem actual_large_crooked_105 {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) :
    ((largeMembers (crookedMembers F) (n/12)).card : ℝ) < 105*n := by
  classical
  let S := shallowLargeMembers F (n/12) 1000
  let L := n/12-2000
  have hL : 0 < L := by dsimp [L]; omega
  have he A : ∃ P : Finset ℕ, ∃ a d k : ℕ, A ∈ S →
      LongestAPCore A P ∧ 1 ≤ (A \ P).card ∧ (A \ P).card ≤ 1000 ∧
      0 < d ∧ d ≤ 12 ∧ n/12+1 ≤ k+1000 ∧
      ∀ x, x ∈ P ↔ ∃ j < k, x = a+j*d := by
    by_cases hA : A ∈ S
    · obtain ⟨P,a,d,k,hc⟩ := shallow_core_at_most_twelve_steps hn hF hA
      exact ⟨P,a,d,k,fun _ => hc⟩
    · exact ⟨∅,0,0,0,fun h => (hA h).elim⟩
  choose P a d k hdata using he
  let K := Icc 1 12
  let T := fun j => S.filter fun A => d A = j
  have hT {j : ℕ} {A : Finset ℕ} (hA : A ∈ T j) : A ∈ S ∧ d A = j := mem_filter.mp hA
  have hcover : S ⊆ K.biUnion T := by
    intro A hA
    obtain ⟨_,_,_,hd,hdu,_,_⟩ := hdata A hA
    exact mem_biUnion.mpr ⟨d A,mem_Icc.mpr ⟨hd,hdu⟩,mem_filter.mpr ⟨hA,rfl⟩⟩
  have hcounts (j : ℕ) (hj : j ∈ K) :
      ((T j).card : ℝ) ≤ min (4*(n : ℝ)) ((n : ℝ)^2/((L : ℝ)*j))+
        (2*(n : ℝ)/L)*((n : ℝ)/j+1)+(n : ℝ)*1000/L := by
    have hh := mem_Icc.mp hj
    have hTF : T j ⊆ F := by
      intro A hA
      exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (hT hA).1).1).1).1
    apply selected_core_step_count (h := 1000) hF hTF hh.1 (by omega) hL P a k
    · exact fun A hA => (hdata A (hT hA).1).1
    · intro A hA x
      have hr := (hdata A (hT hA).1).2.2.2.2.2.2 x
      rw [(hT hA).2] at hr
      exact hr
    · exact fun A hA => (hdata A (hT hA).1).2.2.1
    · intro A hA
      exact card_pos.mp (hdata A (hT hA).1).2.1
    · intro A hA
      have hk := (hdata A (hT hA).1).2.2.2.2.2.1
      dsimp [L]
      omega
    · intro A hA
      have hk := (hdata A (hT hA).1).2.2.2.2.2.1
      omega
  have hsum : (S.card : ℝ) ≤ ∑ j ∈ K, ((T j).card : ℝ) := by
    exact_mod_cast ((card_le_card hcover).trans card_biUnion_le)
  have hLr : (L : ℝ) = ((n/12 : ℕ) : ℝ)-2000 := by
    dsimp [L]
    exact Nat.cast_sub (by omega)
  refine large_crooked_105_from_selected_core_counts hn hF (fun j => ((T j).card : ℝ)) ?_ hsum
  intro j hj
  have h := hcounts j hj
  rwa [hLr,mul_comm (n : ℝ) 1000] at h

theorem actual_non_ap_avoider_bound {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F)
    (hlarge : ∀ A ∈ F, c ∉ A → (n : ℝ)/12 < (A.card : ℝ)) :
    ((nonAPAvoiders F c).card : ℝ) < 105*n := by
  classical
  have hfloor : ((n/12 : ℕ) : ℝ) ≤ (n : ℝ)/12 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr
      (by exact_mod_cast Nat.div_mul_le_self n 12)
  have hsub : nonAPAvoiders F c ⊆ largeMembers (crookedMembers F) (n/12) := by
    intro A hA
    obtain ⟨hAv,hAP⟩ := mem_filter.mp hA
    obtain ⟨hAF,hc⟩ := mem_filter.mp hAv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hAF,hAP⟩,by exact_mod_cast hfloor.trans_lt (hlarge A hAF hc)⟩
  have h : ((nonAPAvoiders F c).card : ℝ) ≤ (largeMembers (crookedMembers F) (n/12)).card :=
    by exact_mod_cast card_le_card hsub
  exact h.trans_lt (actual_large_crooked_105 hn hF)

theorem refined_straddling_avoider_bound_from_large_avoiders {n c : ℕ}
    {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card)
    (hlarge : ∀ A ∈ F, c ∉ A → (n : ℝ)/12 < (A.card : ℝ))
    (hstraddle : ∀ A ∈ apAvoiders F c, (∃ x ∈ A, x < c) ∧ ∃ y ∈ A, c < y)
    (hE : ∀ B ∈ apAvoiders F c, ∃ E : Finset (Finset ℕ),
      (E.card : ℝ) ≤ n*tailExceptions (Real.log n) ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c) :
    ((F.filter fun A => c ∉ A).card : ℝ) ≤ n*tailAvoiderRatio n (Real.log n) :=
  refined_straddling_or_no_ap_avoider_budget hn hF hc hsize hstraddle hE
    (actual_non_ap_avoider_bound hn hF hlarge).le

#print axioms refined_straddling_avoider_bound_from_large_avoiders
#print axioms actual_large_crooked_105
#print axioms actual_non_ap_avoider_bound

end Erdos272.Nonstarred
