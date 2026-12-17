import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum

namespace Erdos272.Nonstarred.Cutoff820

def consecutiveIntervals (start pastEnd : ℕ) : List (ℕ × ℕ) → Bool
  | [] => start == pastEnd
  | (lo, hi) :: rest =>
      start == lo && decide (lo ≤ hi) && consecutiveIntervals (hi+1) pastEnd rest

theorem consecutiveIntervals_sound {start pastEnd x : ℕ} {rows : List (ℕ × ℕ)}
    (hc : consecutiveIntervals start pastEnd rows = true) (hl : start ≤ x) (hh : x < pastEnd) :
    ∃ row ∈ rows, row.1 ≤ x ∧ x ≤ row.2 := by
  induction rows generalizing start with
  | nil =>
      simp [consecutiveIntervals] at hc
      omega
  | cons head tail ih =>
      rcases head with ⟨lo,hi⟩
      simp only [consecutiveIntervals,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
      obtain ⟨⟨he,_⟩,ht⟩ := hc
      by_cases h : x ≤ hi
      · exact ⟨(lo,hi),List.mem_cons_self,he ▸ hl,h⟩
      · obtain ⟨row,hrow,hlo,hhi⟩ := ih ht (by omega)
        exact ⟨row,List.mem_cons_of_mem _ hrow,hlo,hhi⟩

def repairedTerminalGroups : List (ℕ × ℕ) :=
  [(820,820), (821,821), (822,822), (823,824), (825,826), (827,827),
   (828,829), (830,832), (833,834), (835,836), (837,837), (838,839),
   (840,841), (842,842), (843,844), (845,846), (847,847), (848,849),
   (850,852), (853,854), (855,857), (858,859), (860,862), (863,864),
   (865,867), (868,869), (870,872), (873,874), (875,877), (878,879),
   (880,882), (883,884), (885,887), (888,889), (890,894), (895,899),
   (900,904), (905,909), (910,914), (915,919), (920,924), (925,929),
   (930,934), (935,939), (940,944), (945,949), (950,954), (955,959),
   (960,964), (965,969), (970,974), (975,979), (980,984), (985,989),
   (990,994), (995,999)]

theorem repairedTerminalGroups_cover {n : ℕ} (h₁ : 820 ≤ n) (h₂ : n < 1000) :
    ∃ row ∈ repairedTerminalGroups, row.1 ≤ n ∧ n ≤ row.2 :=
  consecutiveIntervals_sound (by decide +kernel) h₁ h₂

#print axioms consecutiveIntervals_sound
#print axioms repairedTerminalGroups_cover

end Erdos272.Nonstarred.Cutoff820
