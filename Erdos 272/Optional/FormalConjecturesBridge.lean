import Optional.FormalConjecturesDefinitions
import Optional.SetStatement

namespace Erdos272

open Finset

private theorem nonemptyAP_iff_isAPOfLength (A : Finset ℕ) :
    NonemptyAP A ↔ ∃ l > 0, (A : Set ℕ).IsAPOfLength l := by
  constructor
  · rintro ⟨a, d, k, hd, hk, hA⟩
    have hImage : A = (Finset.range k).image (fun i => a + i * d) := by
      ext x
      simpa [Finset.mem_image, Finset.mem_range, eq_comm] using hA x
    have hcard : A.card = k := by
      rw [hImage, Finset.card_image_of_injective, Finset.card_range]
      intro i j h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    refine ⟨(k : ℕ∞), by exact_mod_cast hk, a, d, ?_, ?_⟩
    · change (A : Set ℕ).encard = (k : ℕ∞)
      simp [hcard]
    · ext x
      simpa [nsmul_eq_mul, eq_comm] using hA x
  · rintro ⟨l, hl, a, d, hcard, hA⟩
    change (A : Set ℕ).encard = l at hcard
    have he : l = (A.card : ℕ∞) := by simpa using hcard.symm
    subst l
    have hk : 0 < A.card := by exact_mod_cast hl
    have hmem (x : ℕ) : x ∈ A ↔ ∃ i < A.card, x = a + i * d := by
      simpa [nsmul_eq_mul, eq_comm] using Set.ext_iff.mp hA x
    by_cases hd : d = 0
    · refine ⟨a, 1, 1, by decide, by decide, fun x => ?_⟩
      have hIndex : ∃ i, i < A.card := ⟨0, hk⟩
      simpa [hd, hIndex] using hmem x
    · exact ⟨a, d, A.card, Nat.pos_of_ne_zero hd, hk, hmem⟩

theorem setValid_iff_isArithInterSet (n : ℕ) (F : Finset (Finset ℕ)) :
    SetValid n F ↔ IsArithInterSet n F := by
  simp only [SetValid, IsArithInterSet, InGround, Finset.subset_iff, Finset.mem_powerset,
    Finset.mem_Icc, Set.Pairwise, Finset.mem_coe, nonemptyAP_iff_isAPOfLength]

theorem SetExactValue.maxArithInterCard_eq {n B : ℕ} (h : SetExactValue n B) :
    maxArithInterCard n = B := by
  obtain ⟨⟨F, hF, rfl⟩, hupper⟩ := h
  let sizes : Set ℕ := {#A | (A : Finset (Finset ℕ)) (_ : IsArithInterSet n A)}
  change sSup sizes = F.card
  have hmem : F.card ∈ sizes := ⟨F, (setValid_iff_isArithInterSet n F).mp hF, rfl⟩
  have hbound : ∀ b ∈ sizes, b ≤ F.card := by
    rintro _ ⟨A, hA, rfl⟩
    exact hupper A ((setValid_iff_isArithInterSet n A).mpr hA)
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨_, hbound⟩ hmem)

end Erdos272

#print axioms Erdos272.SetExactValue.maxArithInterCard_eq
