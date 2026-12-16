import Nonstarred.OneSidedAllocationLean.LongestCore

namespace Erdos272.Nonstarred

open Finset

private def brokenRunExample : Finset ℕ := {1,3,5,6,7,9,11,13}

theorem broken_run_gap_has_one_witness :
    markedGapWitnesses brokenRunExample 1 3 = {6} := by
  classical
  ext x
  rw [mem_singleton]
  constructor
  · intro hx
    have hxA := (mem_filter.mp hx).1
    have hd := (mem_filter.mp hx).2
    simp only [brokenRunExample,mem_insert,mem_singleton] at hxA
    rcases hxA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact False.elim (by
      rcases hd with h | h
      · have := h.1
        omega
      · first | exact h.2.2.2.2.2 (by decide +kernel) | have := h.2.1; omega)
  · rintro rfl
    apply mem_filter.mpr
    exact ⟨by decide,Or.inr ⟨by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩⟩

#print axioms broken_run_gap_has_one_witness

end Erdos272.Nonstarred
