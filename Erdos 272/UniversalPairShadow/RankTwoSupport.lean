import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Omega

/-!
An abstract Lean check of the finite-cardinality step behind the rank-two
class-support inequality.  The matching hypothesis is deliberately explicit:
the omitted quotient classes have no capacity for a shared pair, so every
resource in `R` injects into the classes outside the two omitted ones.
-/

namespace UniversalPairShadow

theorem rank_two_support_bound
    {α : Type*} [Fintype α] [DecidableEq α]
    (R U : Finset α)
    (hmatch : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∃ f : {q // q ∈ R} → {v // v ∈ (U.erase i).erase j}, Function.Injective f)
    (hTwo : ∃ i ∈ U, ∃ j ∈ U, i ≠ j) :
    R.card + 2 ≤ U.card := by
  obtain ⟨i, hi, j, hj, hij⟩ := hTwo
  obtain ⟨f, hf⟩ := hmatch i hi j hj hij
  have hcard := Fintype.card_le_of_injective f hf
  have hR : Fintype.card {q // q ∈ R} = R.card := by simp
  have hU : Fintype.card {v // v ∈ (U.erase i).erase j} = ((U.erase i).erase j).card := by
    simp
  have hiErase : i ∈ U := hi
  have hjErase : j ∈ U.erase i := by simp [hj, hij]
  rw [hR, hU, Finset.card_erase_of_mem hjErase,
      Finset.card_erase_of_mem hiErase] at hcard
  omega

end UniversalPairShadow
