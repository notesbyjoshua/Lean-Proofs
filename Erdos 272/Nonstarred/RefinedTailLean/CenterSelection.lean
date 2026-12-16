import Nonstarred.NearStarLean.RootedBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

namespace Erdos272.Nonstarred

open Finset

noncomputable def crookedMembers (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact F.filter fun A => ¬ NonemptyAP A

def largeMembers (S : Finset (Finset ℕ)) (u : ℕ) : Finset (Finset ℕ) :=
  S.filter fun A => u < A.card

theorem rooted_degree_from_anchor {n : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) {A : Finset ℕ} (hA : A ∈ F) :
    ∃ c ∈ A, S.card ≤ A.card*(rootedMembers S c).card := by
  have hAn := nonempty_iff_ne_empty.mpr (hF.1.2 A hA)
  obtain ⟨c,hc,hmax⟩ := exists_max_image A (fun c => (rootedMembers S c).card) hAn
  have hcover : S ⊆ A.biUnion (rootedMembers S) := by
    intro B hB
    by_cases he : A = B
    · exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hB,he ▸ hc⟩⟩
    · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
        (nonemptyAP_ne_empty (hF.1.1.2 A hA B (hSF hB) he))
      exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,mem_filter.mpr ⟨hB,(mem_inter.mp hx).2⟩⟩
  exact ⟨c,hc,(card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ hmax)⟩

theorem center_from_small_anchor {n : ℕ} {F S : Finset (Finset ℕ)} {m v e : ℝ}
    (hF : Admissible n F) (hSF : S ⊆ F) {A : Finset ℕ} (hA : A ∈ F)
    (hm : (A.card : ℝ) ≤ m) (hm0 : 0 ≤ m)
    (hn : 0 ≤ (n : ℝ))
    (hgap : m*(n : ℝ)*(v+e) < S.card)
    (hhit : ∀ c ∈ A, ∀ B ∈ F, c ∉ B →
      ((rootedMembers S c).card : ℝ) ≤ (n : ℝ)*(B.card+e)) :
    ∃ c ∈ Icc 1 n, ∀ B ∈ F, c ∉ B → v < (B.card : ℝ) := by
  obtain ⟨c,hc,hN⟩ := rooted_degree_from_anchor hF hSF hA
  refine ⟨c,mem_Icc.mpr (hF.1.1.1 A hA c hc),?_⟩
  intro B hB hcB
  by_contra! hB'
  have hNc : (S.card : ℝ) ≤ A.card*((rootedMembers S c).card : ℝ) := by
    exact_mod_cast hN
  have h₁ := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (rootedMembers S c).card)
  have h₂ := mul_le_mul_of_nonneg_left (hhit c hc B hB hcB) hm0
  have h₃ := mul_le_mul_of_nonneg_left
    (show (B.card : ℝ)+e ≤ v+e by linarith) (mul_nonneg hm0 hn)
  nlinarith

theorem avoider_bootstrap {n c u : ℕ} {F S : Finset (Finset ℕ)} {e U target : ℝ}
    (hSF : S ⊆ F)
    (hlarge : ∀ A ∈ F, c ∉ A → u < A.card)
    (hc : ((largeMembers S u).card : ℝ) ≤ U)
    (hgap : (n : ℝ)*(target+e)+U < S.card)
    (hhit : ∀ B ∈ F, c ∉ B → ((rootedMembers S c).card : ℝ) ≤ (n : ℝ)*(B.card+e)) :
    ∀ B ∈ F, c ∉ B → target < (B.card : ℝ) := by
  have hsub : S.filter (fun A => c ∉ A) ⊆ largeMembers S u := by
    intro A hA
    obtain ⟨hA,hcA⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨hA,hlarge A (hSF hA) hcA⟩
  have hpart : (rootedMembers S c).card+(S.filter fun A => c ∉ A).card = S.card :=
    filter_card_add_filter_neg_card_eq_card (fun A => c ∈ A)
  have hp : ((rootedMembers S c).card : ℝ)+((S.filter fun A => c ∉ A).card : ℝ) = S.card := by
    exact_mod_cast hpart
  have hC : ((S.filter fun A => c ∉ A).card : ℝ) ≤ (largeMembers S u).card := by
    exact_mod_cast card_le_card hsub
  intro B hB hcB
  by_contra! hB'
  have hle := mul_le_mul_of_nonneg_left (show (B.card : ℝ)+e ≤ target+e by linarith)
    (Nat.cast_nonneg (α := ℝ) n)
  linarith [hhit B hB hcB]

theorem center_selection_from_count_estimates {n v t u : ℕ} {F : Finset (Finset ℕ)}
    {e m0 boundV boundU lowerS upperS : ℝ}
    (hF : Admissible n F) (hm : 0 ≤ m0)
    (hsmall : m0*(n : ℝ)*(v+e) < (crookedMembers F).card)
    (hfirst : (n : ℝ)*(u+e)+boundV < (crookedMembers F).card)
    (hsecond : (n : ℝ)*((n : ℝ)/12+e)+boundU < (crookedMembers F).card)
    (hcountV : ((largeMembers (crookedMembers F) v).card : ℝ) ≤ boundV)
    (hcountU : ((largeMembers (crookedMembers F) u).card : ℝ) ≤ boundU)
    (hlower : lowerS ≤ (((crookedMembers F).filter fun A => A.card ≤ t).card : ℝ))
    (hgap : upperS < lowerS)
    (hshort : (∀ c ∈ Icc 1 n, ∃ B ∈ F, c ∉ B ∧ B.card ≤ v) →
      (∀ A ∈ crookedMembers F, m0 < (A.card : ℝ)) →
      (((crookedMembers F).filter fun A => A.card ≤ t).card : ℝ) ≤ upperS)
    (hhit : ∀ c ∈ Icc 1 n, ∀ B ∈ F, c ∉ B →
      ((rootedMembers (crookedMembers F) c).card : ℝ) ≤ (n : ℝ)*(B.card+e)) :
    ∃ c ∈ Icc 1 n, ∀ B ∈ F, c ∉ B → (n : ℝ)/12 < B.card := by
  classical
  have hsub : crookedMembers F ⊆ F := filter_subset _ _
  have hcenter : ∃ c ∈ Icc 1 n, ∀ B ∈ F, c ∉ B → v < B.card := by
    by_contra! hshortAll
    have hmin : ∀ A ∈ crookedMembers F, m0 < (A.card : ℝ) := by
      intro A hA
      by_contra! hsmallA
      obtain ⟨c,hc,hB⟩ := center_from_small_anchor hF hsub (hsub hA)
        hsmallA hm (Nat.cast_nonneg _) hsmall
        (fun c hc B hB hcB => hhit c (mem_Icc.mpr (hF.1.1.1 A (hsub hA) c hc)) B hB hcB)
      obtain ⟨B,hBF,hBc,hBv⟩ := hshortAll c hc
      exact (not_lt_of_ge (by exact_mod_cast hBv : (B.card : ℝ) ≤ v)) (hB B hBF hBc)
    exact (not_lt_of_ge (hlower.trans (hshort hshortAll hmin))) hgap
  obtain ⟨c,hc,hv'⟩ := hcenter
  have hu := avoider_bootstrap hsub hv' hcountV hfirst (hhit c hc)
  have hu' : ∀ B ∈ F, c ∉ B → u < B.card := by
    intro B hB hcB
    exact_mod_cast hu B hB hcB
  exact ⟨c,hc,avoider_bootstrap hsub hu' hcountU hsecond (hhit c hc)⟩

#print axioms rooted_degree_from_anchor
#print axioms center_selection_from_count_estimates

end Erdos272.Nonstarred
