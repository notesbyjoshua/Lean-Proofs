import Nonstarred.Cutoff820.AllOrders.Generated.Direct
import Nonstarred.Cutoff820.AllOrders.Generated.Wide
import Nonstarred.OneSidedAssemblyLean.CenterAnchor

namespace Erdos272.Nonstarred
open Finset
open Cutoff820.AllOrders.Normalized.Fiber

theorem upper_820_window (n : ℕ) (hn : 820 ≤ n) (_hu : n < 1220000)
    (F : Finset (Finset ℕ)) (hF : Admissible n F) :
    F.card ≤ n.choose 2 + 1 :=
  upper_of_numbers Batch.directRowsDone Batch.wideRowsDone wideHeaders hn hF

theorem exact_cutoff_820 (n : ℕ) (hn : 820 ≤ n) :
    ExactValue n (n.choose 2 + 1) := by
  by_cases ht : 1220000 ≤ n
  · exact exact_refined_tail n ht
  exact ⟨lowerBound n (by omega), upper_820_window n hn (by omega)⟩

#print axioms upper_820_window
#print axioms exact_cutoff_820
end Erdos272.Nonstarred
