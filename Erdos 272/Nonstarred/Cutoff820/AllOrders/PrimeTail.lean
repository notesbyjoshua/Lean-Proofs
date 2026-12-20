import Nonstarred.Cutoff820.AllOrders.Primitive
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset

def small : List ℕ := [2,3,5,7,11,13]

def rough (d : ℕ) : Prop := 1 < d ∧ ∀ p ∈ small, ¬p ∣ d
instance (d : ℕ) : Decidable (rough d) := by unfold rough; infer_instance

def fee (d : ℕ) : ℕ := if rough d then 10000000/(d*d)+1 else 0

def fees : ℕ → ℕ
  | 0 => 0
  | n+1 => fees n + fee n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem fees_cert : fees 251 ≤ 160000 := by decide +kernel

def charge (d : ℕ) : ℚ := if rough d then 1/(d : ℚ)^2 else 0

theorem rounded (n : ℕ) :
    (∑ d ∈ range n, charge d)*10000000 ≤ (fees n : ℚ) := by
  induction n with
  | zero => simp [fees]
  | succ n ih =>
    rw [sum_range_succ,fees,Nat.cast_add,add_mul]
    apply add_le_add ih
    unfold charge fee
    split
    · next h =>
      have hp : 0 < n := lt_trans (by decide : 0 < 1) h.1
      have hm := Nat.mod_add_div 10000000 (n*n)
      have hn := Nat.mod_lt 10000000 (show 0 < n*n by positivity)
      have hl : 10000000 ≤ (n*n)*(10000000/(n*n)+1) := by rw [mul_add,mul_one]; omega
      have hq : (10000000 : ℚ) ≤ ((n : ℚ)*n)*↑(10000000/(n*n)+1 : ℕ) := by
        exact_mod_cast hl
      have hn' : (0 : ℚ) < n := by exact_mod_cast hp
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),sq,mul_comm]
      exact hq
    · simp

theorem even_zero (k : ℕ) : charge (2*k) = 0 := by
  unfold charge
  exact if_neg fun h => h.2 2 (by decide) (dvd_mul_right _ _)

theorem partial_bound (k : ℕ) (hk : 125 ≤ k) :
    (∑ d ∈ range (2*k+1), charge d) + 1/(4*(k : ℚ)) ≤ 9/500 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := rounded 251
    have hb : (fees 251 : ℚ) ≤ 160000 := by exact_mod_cast fees_cert
    change (∑ d ∈ range 251, charge d) + 1/(4*(↑(125 : ℕ) : ℚ)) ≤ 9/500
    norm_num only [Nat.cast_ofNat]
    linarith
  | succ k hk ih =>
    rw [sum_range_succ,even_zero,add_zero,show 2*(k+1) = 2*k+1+1 by omega,
      sum_range_succ,Nat.cast_add,Nat.cast_one]
    have hp : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    have h : charge (2*k+1) ≤ 1/(2*(k : ℚ)+1)^2 := by
      unfold charge
      split
      · push_cast; exact le_rfl
      · positivity
    have hl : 1/(2*(k : ℚ)+1)^2 + 1/(4*(k+1 : ℚ)) ≤ 1/(4*(k : ℚ)) := by
      rw [div_add_div 1 1 (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hp]
    linarith

theorem tail_sum (n : ℕ) : ∑ d ∈ range n, charge d ≤ 9/500 := by
  have h := partial_bound (n+125) (by omega)
  have hs : ∑ d ∈ range n, charge d ≤ ∑ d ∈ range (2*(n+125)+1), charge d := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro d _ _
    unfold charge
    split <;> positivity
  exact hs.trans ((le_add_of_nonneg_right (by positivity)).trans h)

#print axioms tail_sum
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
