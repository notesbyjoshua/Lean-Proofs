import Nonstarred.OneSidedAllocationLean.LargeMemberSplit

namespace Erdos272.Nonstarred

open Finset

theorem center_deep_large_budget {n t : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1 < n) (ht : 0 < t) (hF : Admissible n F) :
    ((deepLargeMembers F t (t/5)).card : ℝ) ≤ 10*(n : ℝ)^3/(t : ℝ)^3 := by
  classical
  let S := deepLargeMembers F t (t/5)
  have hS : S ⊆ largeMembers (crookedMembers F) t := filter_subset _ _
  have hb := deep_large_member_bound (S := S) hn ht (show 0 < t/5+1 by omega) hF
    (fun _ hA => (mem_filter.mp (mem_filter.mp (hS hA)).1).1)
    (fun _ hA => (mem_filter.mp (hS hA)).2)
    (fun _ hA => (mem_filter.mp hA).2)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hcast : (t : ℝ) ≤ 5*((t/5+1 : ℕ) : ℝ) := by
    exact_mod_cast (show t ≤ 5*(t/5+1) by omega)
  have he : (10*(n : ℝ)^3/(t : ℝ)^3)*((t : ℝ)^2*((t/5+1 : ℕ) : ℝ)) =
      (2*(n : ℝ)^3/(t : ℝ))*(5*((t/5+1 : ℕ) : ℝ)) := by
    field_simp <;> ring
  refine hb.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  rw [he]
  have hmul := mul_le_mul_of_nonneg_left hcast
    (show 0 ≤ 2*(n : ℝ)^3/(t : ℝ) by positivity)
  rw [div_mul_cancel₀ _ ht'.ne'] at hmul
  exact hmul

#print axioms center_deep_large_budget

end Erdos272.Nonstarred
