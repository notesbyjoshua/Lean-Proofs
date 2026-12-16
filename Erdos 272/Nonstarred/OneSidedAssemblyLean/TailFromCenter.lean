import Nonstarred.OneSidedAssemblyLean.ExceptionCatalogue
import Nonstarred.RootedPackingLean.Packing
import Nonstarred.NearStarLean.TailClosure

namespace Erdos272.Nonstarred

open Finset

theorem refined_tail_from_selected_center_and_exceptions (n : ℕ) (hn : 1220000 ≤ n)
    (hcenter : ∀ F : Finset (Finset ℕ), Admissible n F → n.choose 2+2 ≤ F.card →
      ∃ c ∈ Icc 1 n, (∀ B ∈ F, c ∉ B → (n : ℝ)/12 < (B.card : ℝ)) ∧ CenterExceptions n c F) :
    ExactValue n (n.choose 2+1) := by
  apply refined_tail_closure n hn (fun _ _ _ => nearStar_bound)
  intro F hF hsize
  obtain ⟨c,hc,hlarge,hExc⟩ := hcenter F hF hsize
  have hbudget := actual_mixed_avoider_budget hn hF hc hsize hlarge hExc
  exact ⟨c,hc,refined_deficit_from_avoider_and_exception_budgets hn hF hc hsize hbudget hExc⟩

theorem refined_tail_from_selected_center (n : ℕ) (hn : 1220000 ≤ n)
    (hcenter : ∀ F : Finset (Finset ℕ), Admissible n F → n.choose 2+2 ≤ F.card →
      ∃ c ∈ Icc 1 n, ∀ B ∈ F, c ∉ B → (n : ℝ)/12 < (B.card : ℝ)) :
    ExactValue n (n.choose 2+1) := by
  apply refined_tail_from_selected_center_and_exceptions n hn
  intro F hF hsize
  obtain ⟨c,hc,hlarge⟩ := hcenter F hF hsize
  exact ⟨c,hc,hlarge,actual_center_exceptions hn hF hc⟩

#print axioms refined_tail_from_selected_center

end Erdos272.Nonstarred
