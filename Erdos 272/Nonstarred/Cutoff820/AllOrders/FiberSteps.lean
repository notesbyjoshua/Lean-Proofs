import Nonstarred.Cutoff820.AllOrders.FiberStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset

def tri (x : ℕ) := x*(x+1)/2

def value (n a : ℕ) :=
  tri (n+1-a) - tri (n/2+1-a) - tri ((n-1)/2+1-a)

/-- A run of pitches with the same quotient contributes just once.
The fuel is bounded by the number of remaining pitches. -/
def blocks (M a endAt : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | d, fuel+1 =>
    if d < endAt then
      let q := M/d
      let b := min endAt (M/q+1)
      (b-d)*value (q+1) a + blocks M a endAt b fuel
    else 0

def nonunit (n a : ℕ) :=
  let e := (n-1)/(a-1)+1
  blocks (n-1) a e 2 e

theorem blocks_eq (M a e : ℕ) (he : e ≤ M+1) (d fuel : ℕ)
    (hd : 0 < d) (hf : e ≤ d+fuel) :
    blocks M a e d fuel = ∑ t ∈ Ico d e, value (M/t+1) a := by
  induction fuel generalizing d with
  | zero =>
    rw [blocks,Ico_eq_empty_of_le (by omega : e ≤ d),sum_empty]
  | succ fuel ih =>
    rw [blocks]
    split
    next h =>
      let q := M/d
      let b := min e (M/q+1)
      have hq : 0 < q := Nat.div_pos (by omega) hd
      have hh : d ≤ M/q := by
        apply (Nat.le_div_iff_mul_le hq).mpr
        rw [mul_comm]
        exact Nat.div_mul_le_self M d
      have hb : d < b := by unfold b; omega
      have hbe : b ≤ e := min_le_left _ _
      have hconst (t : ℕ) (ht : t ∈ Ico d b) : M/t = q := by
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht
        apply le_antisymm (Nat.div_le_div_left h₁ hd)
        apply (Nat.le_div_iff_mul_le (hd.trans_le h₁)).mpr
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hq).mp (by unfold b at h₂; omega)
      rw [← sum_Ico_consecutive _ hb.le hbe,← ih b (by omega) (by omega)]
      have hc : (∑ t ∈ Ico d b, value (M/t+1) a) = (b-d)*value (q+1) a := by
        rw [sum_congr rfl (g := fun _ => value (q+1) a)
          (fun t ht => by rw [hconst t ht]),sum_const,Nat.card_Ico]
        rfl
      rw [hc]
    next h =>
      rw [Ico_eq_empty_of_le (by omega : e ≤ d),sum_empty]

theorem nonunit_eq (n a : ℕ) :
    nonunit n a = ∑ t ∈ Icc 2 ((n-1)/(a-1)), value ((n-1)/t+1) a := by
  unfold nonunit
  rw [blocks_eq _ _ _ (Nat.succ_le_succ (Nat.div_le_self _ _)) _ _ (by decide)
    (by omega),Nat.Ico_succ_right]

def anchorTerm (a i : ℕ) := tri (a-i-1) - (if i = 1 then 1 else 0)
def gapSum (a g : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => gapSum a g i + if i+1 ∣ g then anchorTerm a (i+1) else 0

theorem tri_step (n : ℕ) : tri (n+1) = tri n+(n+1) := by
  unfold tri
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

theorem anchor_term (a i : ℕ) (ha : 3 ≤ a) (hi : 1 ≤ i) :
    (∑ l ∈ Ico 3 a, (l-i)) = anchorTerm a i := by
  induction a, ha using Nat.le_induction with
  | base =>
    rw [Ico_self,sum_empty,anchorTerm]
    rcases eq_or_lt_of_le hi with rfl|h
    · decide
    rw [show 3-i-1 = 0 by omega]
    simp [tri]
  | succ a ha ih =>
    rw [sum_Ico_succ_top ha,ih,anchorTerm,anchorTerm]
    by_cases he : i < a
    · rw [show a+1-i-1 = a-i-1+1 by omega,tri_step]
      split
      next h =>
        subst i
        have hp : 1 ≤ tri (a-1-1) := by
          rw [show a-1-1 = a-3+1 by omega,tri_step]
          omega
        omega
      omega
    rw [show a+1-i-1 = a-i-1 by omega,show a-i=0 by omega,add_zero]

theorem gap_sum (a g k : ℕ) :
    gapSum a g k = ∑ i ∈ (Icc 1 k).filter (fun i => i ∣ g), anchorTerm a i := by
  rw [sum_filter,← Nat.Ico_succ_right]
  induction k with
  | zero => simp [gapSum]
  | succ k ih => rw [gapSum,sum_Ico_succ_top (by omega : 1 ≤ k+1),ih]

def maxGap (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | g+1 => max (maxGap a g) (gapSum a (g+1) (a-2))

theorem max_gap (a g z : ℕ) (hg : 0 < g) (hz : g ≤ z) :
    gapSum a g (a-2) ≤ maxGap a z := by
  induction z with
  | zero => omega
  | succ z ih =>
    rw [maxGap]
    rcases eq_or_lt_of_le hz with rfl|h
    · exact le_max_right _ _
    exact (ih (by omega)).trans (le_max_left _ _)

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
