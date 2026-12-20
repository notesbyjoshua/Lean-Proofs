import Nonstarred.Cutoff820.AllOrders.FiberSteps
import Nonstarred.Cutoff820.AllOrders.FiberRanks

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

variable {a g h k z : ℕ}

theorem anchor_decreasing (a i : ℕ) (hi : 1 ≤ i) :
    anchorTerm a (i+1) ≤ anchorTerm a i := by
  unfold anchorTerm
  rw [if_neg (show i+1 ≠ 1 by omega)]
  by_cases ha : i+2 ≤ a
  · rw [show a-i-1 = a-(i+1)-1+1 by omega,tri_step]
    split <;> omega
  rw [show a-(i+1)-1 = 0 by omega]
  exact Nat.zero_le _

theorem gap_increment (a g i : ℕ) :
    gapSum a g (i+1) + ranks g i * anchorTerm a (i+1) =
    gapSum a g i + ranks g (i+1) * anchorTerm a (i+1) := by
  rw [gapSum,ranks]
  by_cases he : g % (i+1) = 0 <;>
    simp [Nat.dvd_iff_mod_eq_zero,he,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Summation by parts for the declining separation weights. -/
theorem gap_order (a : ℕ) (hc : ∀ i ≤ k, ranks g i ≤ ranks h i) :
    gapSum a g k ≤ gapSum a h k := by
  have aux (j : ℕ) (hj : j ≤ k) :
      gapSum a g j + ranks h j * anchorTerm a (j+1) ≤
      gapSum a h j + ranks g j * anchorTerm a (j+1) := by
    induction j with
    | zero => simp [ranks,gapSum]
    | succ j ih =>
      have hi := ih (by omega)
      have h₁ := gap_increment a g j
      have h₂ := gap_increment a h j
      have hm := Nat.mul_le_mul_right (anchorTerm a (j+1)-anchorTerm a (j+1+1))
        (hc _ hj)
      have hw := anchor_decreasing a (j+1) (by omega)
      have eq (b : ℕ) :
          b*(anchorTerm a (j+1)-anchorTerm a (j+1+1)) + b*anchorTerm a (j+1+1) =
            b*anchorTerm a (j+1) := by rw [← Nat.mul_add,Nat.sub_add_cancel hw]
      have := eq (ranks g (j+1))
      have := eq (ranks h (j+1))
      omega
  have := aux k le_rfl
  have := Nat.mul_le_mul_right (anchorTerm a (k+1)) (hc k le_rfl)
  omega

def gapCeiling (a z : ℕ) :=
  max (gapSum a 720 (a-2)) (gapSum a (if z < 840 then 420 else 840) (a-2))

theorem candidate_multiple (a k : ℕ) : gapSum a 420 k ≤ gapSum a 840 k := by
  induction k with
  | zero => exact le_rfl
  | succ i ih =>
    rw [gapSum,gapSum]
    apply Nat.add_le_add ih
    split
    next h => rw [if_pos (dvd_trans h (by decide : 420 ∣ 840))]
    exact Nat.zero_le _

theorem gap_ceiling (ha : a ≤ 34) (hz : z ≤ 998) :
    maxGap a z ≤ gapCeiling a z := by
  suffices ∀ m ≤ z, maxGap a m ≤ gapCeiling a z from this z le_rfl
  intro m hm
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [maxGap]
    refine max_le (ih (by omega)) ?_
    have h := rankRun_sound all_ranks (m+1) (by omega) (by omega)
    rw [Bool.or_eq_true] at h
    unfold gapCeiling
    rcases h with hc|hc
    · exact (gap_order (k := a-2) a (fun i hi => dominates_sound hc i (by omega))).trans
        (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    have hh : gapSum a (m+1) (a-2) ≤ gapSum a (candidate (m+1)) (a-2) :=
      gap_order a (fun i hi => dominates_sound hc i (by omega))
    apply hh.trans
    unfold candidate
    split <;> split
    · exact le_rfl
    · exact candidate_multiple a _
    · omega
    exact le_rfl

theorem max_gap_eq (ha : a ≤ 34) (hl : 720 ≤ z) (hz : z ≤ 998) :
    maxGap a z = gapCeiling a z := by
  refine le_antisymm (gap_ceiling ha hz) (max_le (max_gap _ _ _ (by decide) hl) ?_)
  split
  · exact max_gap _ _ _ (by decide) (by omega)
  exact max_gap _ _ _ (by decide) (by omega)

#print axioms max_gap_eq
#print axioms dominates_sound
#print axioms rankRun_sound
#print axioms anchor_decreasing
#print axioms gap_increment
#print axioms gap_order
#print axioms candidate_multiple
#print axioms gap_ceiling

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
