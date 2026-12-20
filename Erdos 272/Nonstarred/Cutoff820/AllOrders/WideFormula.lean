import Nonstarred.Cutoff820.AllOrders.WideArithmetic
import Nonstarred.Cutoff820.AllOrders.FiberSteps
import Mathlib.Tactic.Ring

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Wide
open Finset

variable {q M T : ℕ}

theorem full_step (hq : 5 ≤ q) : full (q+1) = full q + (q+9-6)/2 := by
  change (q+1+2)*(q+1+2)/4-6 = (q+2)*(q+2)/4-6+(q+9-6)/2
  let b := q/2
  have e : q = 2*b ∨ q = 2*b+1 := by unfold b; omega
  rcases e with he|he <;> rw [he] at hq ⊢ <;> ring_nf <;> omega

theorem value_step (hq : 5 ≤ q) :
    value (q+1+1) 4 = value (q+1) 4 + (q+3)/2 := by
  rcases eq_or_lt_of_le hq with rfl|hq
  · decide
  unfold value
  simp only [Nat.add_sub_cancel]
  rw [show q+1+1+1-4 = q+1+1-4+1 by omega,tri_step,
    show (q+1+1)/2+1-4 = q/2+1-4+1 by omega,tri_step]
  have he : tri (q/2+1-4) + tri ((q+1)/2+1-4) ≤ tri (q+1+1-4) := by
    have h : Monotone tri := fun _ _ e =>
      Nat.div_le_div_right (Nat.mul_le_mul e (Nat.succ_le_succ e))
    have hm := h (show q/2+1-4+((q+1)/2+1-4) ≤ q+1+1-4 by omega)
    apply le_trans _ hm
    generalize q/2+1-4 = x
    generalize (q+1)/2+1-4 = y
    unfold tri
    rw [show (x+y)*(x+y+1) = x*(x+1)+y*(y+1)+2*(x*y) by ring]
    omega
  omega

theorem full_eq (hq : 5 ≤ q) : full q = value (q+1) 4 := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [full_step h,value_step h,ih,show q+9-6=q+3 by omega]

def rise (i : ℕ) := if i < 6 then i-2 else (i+2)/2

theorem rise_eq (hq : 3 ≤ q) : value (q+1) 4 = ∑ i ∈ Icc 3 q, rise i := by
  rw [← Nat.Ico_succ_right]
  induction q,hq using Nat.le_induction with
  | base =>
    rw [show Ico 3 4 = {3} by decide,sum_singleton]
    decide
  | succ q h ih =>
    rw [sum_Ico_succ_top (by omega : 3 ≤ q+1),← ih]
    by_cases e : 5 ≤ q
    · rw [value_step e,rise,if_neg (by omega : ¬q+1 < 6)]
    have hh : q = 3 ∨ q = 4 := by omega
    rcases hh with rfl|rfl <;> decide

theorem first_eq (M j : ℕ) (hj : 5 ≤ M/(j+1)) :
    first M j = ∑ d ∈ Icc 2 (j+1), value (M/d+1) 4 := by
  induction j with
  | zero => simp [first]
  | succ j ih =>
    rw [first,ih (hj.trans (Nat.div_le_div_left (by omega) (by omega))),
      ← Nat.Ico_succ_right,← Nat.Ico_succ_right,sum_Ico_succ_top (by omega : 2 ≤ j+1+1),
      ← full_eq hj]
    rfl

theorem rest_eq (M T j : ℕ) :
    short M T + rest M T j = ∑ i ∈ Icc 3 (j+5), rise i * (M/i-T) := by
  rw [← Nat.Ico_succ_right]
  induction j with
  | zero =>
    rw [show Ico 3 (0+5+1) = {3,4,5} by decide]
    simp [short,rest,rise,add_assoc]
  | succ j ih =>
    rw [Nat.succ_add,sum_Ico_succ_top (by omega : 3 ≤ j+5+1),← ih,rest]
    rw [rise,if_neg (by omega : ¬j+5+1 < 6)]
    exact (Nat.add_assoc _ _ _).symm

theorem transpose (ht : 1 ≤ T) (M : ℕ) :
    (∑ d ∈ Icc (T+1) (M/3), value (M/d+1) 4) =
    ∑ i ∈ Icc 3 (M/(T+1)), rise i * (M/i-T) := by
  let D := Icc (T+1) (M/3)
  let I := Icc 3 (M/(T+1))
  have row (d) (hd : d ∈ D) : value (M/d+1) 4 =
      ∑ i ∈ I, if d ≤ M/i then rise i else 0 := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    have hd' : 0 < d := by omega
    have he : 3 ≤ M/d := by
      rw [Nat.le_div_iff_mul_le hd',mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp h₂
    rw [rise_eq he,← sum_filter]
    have eq : I.filter (fun i => d ≤ M/i) = Icc 3 (M/d) := by
      ext i
      simp only [I,mem_filter,mem_Icc]
      by_cases hi : 3 ≤ i
      · rw [Nat.le_div_iff_mul_le hd',Nat.le_div_iff_mul_le (show 0 < i by omega),
          Nat.le_div_iff_mul_le (show 0 < T+1 by omega),mul_comm d i]
        have := Nat.mul_le_mul_left i h₁
        omega
      omega
    rw [eq]
  change (∑ d ∈ D, _) = ∑ i ∈ I, _
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro i hi
  have h₁ := (mem_Icc.mp hi).1
  have eq : D.filter (fun d => d ≤ M/i) = Icc (T+1) (M/i) := by
    have : M/i ≤ M/3 := Nat.div_le_div_left h₁ (by decide)
    ext d
    simp only [D,mem_filter,mem_Icc]
    omega
  rw [← sum_filter,eq,sum_const,Nat.card_Icc,Nat.add_sub_add_right,mul_comm]
  rfl

theorem compute_eq (ht : 1 ≤ T) (hq : 5 ≤ M/(T+1)) :
    compute M T = nonunit (M+1) 4 := by
  have hr := (Nat.le_div_iff_mul_le (by omega : 0 < T+1)).mp hq
  have he : T+1 ≤ M/3+1 := by omega
  have hq' : 5 ≤ M/(T-1+1) := hq.trans (Nat.div_le_div_left (by omega) (by omega))
  rw [compute,add_assoc,rest_eq,show M/(T+1)-5+5=M/(T+1) by omega,← transpose ht,
    first_eq M _ hq',show T-1+1=T by omega,nonunit_eq,Nat.add_sub_cancel]
  change _ = ∑ d ∈ Icc 2 (M/3), value (M/d+1) 4
  simp only [← Nat.Ico_succ_right]
  exact sum_Ico_consecutive _ (by omega : 2 ≤ T+1) he

theorem pivot_ok (M : ℕ) (hm : 999 ≤ M) : 1 ≤ pivot M ∧ 5 ≤ M/(pivot M+1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  unfold pivot
  split_ifs <;> omega

#print axioms compute_eq
#print axioms pivot_ok
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Wide
