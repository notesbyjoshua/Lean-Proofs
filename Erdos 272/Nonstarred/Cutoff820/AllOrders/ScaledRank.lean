import Nonstarred.Cutoff820.AllOrders.Rank
import Nonstarred.Cutoff820.AllOrders.LossPrice
import Nonstarred.Cutoff820.AllOrders.TripleDeficit

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
open Finset

private def prefixPhi (k : ℕ) := ∑ b ∈ Ico 2 k, b.totient

private theorem recurrences {k : ℕ} (hk : 2 ≤ k) :
    prefixPhi (k+1) = prefixPhi k + k.totient ∧
    runValue (k+1) = runValue k + prefixPhi (k+1) := by
  have e : prefixPhi (k+1) = prefixPhi k + k.totient := by
    unfold prefixPhi
    rw [sum_Ico_succ_top hk]
  refine ⟨e,?_⟩
  rw [e,runValue,runValue,sum_Ico_succ_top hk,← add_assoc,Nat.add_sub_cancel_left,one_mul]
  unfold prefixPhi
  rw [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro b hb
  have := (mem_Ico.mp hb).2
  rw [show k+1-b=k-b+1 by omega,Nat.add_mul,one_mul]

/-- The totient at an even argument is at most half that argument. -/
private theorem even_phi (k : ℕ) : (2*k).totient ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases e : k = 0
    · simp [e]
    by_cases h : 2 ∣ k
    · obtain ⟨i,rfl⟩ := h
      rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right _ _)]
      exact Nat.mul_le_mul_left _ (ih i (by omega))
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]
    simpa using Nat.totient_le k

private theorem parity (k : ℕ) (hk : 2 ≤ k) :
    (k%2 = 0 → 8*prefixPhi k+6*k ≤ 3*k^2 ∧ 8*runValue k+2*k^2 ≤ k^3) ∧
    (k%2 = 1 → 8*prefixPhi k+8*k ≤ 3*k^2+5 ∧ 8*runValue k+2*k^2+k ≤ k^3+2) := by
  induction k,hk using Nat.le_induction with
  | base => norm_num [prefixPhi,runValue]
  | succ k hk ih =>
    obtain ⟨h₁,h₂⟩ := recurrences hk
    constructor
    · intro he
      obtain ⟨a,b⟩ := ih.2 (by omega)
      have := Nat.totient_lt k (by omega)
      constructor <;> nlinarith only [h₁,h₂,a,b,this]
    · intro he
      obtain ⟨a,b⟩ := ih.1 (by omega)
      have ht : 2*k.totient ≤ k := by
        have e : k = 2*(k/2) := by omega
        conv_lhs => rw [e]
        exact (Nat.mul_le_mul_left 2 (even_phi _)).trans e.ge
      constructor <;> nlinarith only [h₁,h₂,a,b,ht]

theorem parity_bound (k : ℕ) (hk : 2 ≤ k) : 8*runValue k ≤ k^2*(k-2) := by
  have h := parity k hk
  have he : k^2*(k-2)+2*k^2=k^3 := by
    nlinarith only [congrArg (fun t => k^2*t) (show k-2+2=k by omega)]
  rcases Nat.mod_two_eq_zero_or_one k with l|r
  · have := (h.1 l).2
    omega
  have := (h.2 r).2
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem small_runs : runValue 16 = 402 ∧ runValue 17 = 481 ∧
    runValue 18 = 576 ∧ runValue 19 = 677 := by decide +kernel

#print axioms parity_bound
#print axioms small_runs
end Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled

private theorem rank_ineq {a k I v : ℕ} (hr : plainRank a k ≤ I)
    (hv : 8*runValue k ≤ v*(k-2)) :
    32*a.choose 3 ≤ 32*I+(a-1)^2*v := by
  unfold plainRank at hr
  by_cases hk : k ≤ 2
  · rw [Nat.sub_eq_zero_of_le hk,Nat.div_zero] at hr
    omega
  let q := rankStock a * runValue k / (k-2)
  have he : a.choose 3 ≤ I+q := by unfold q; omega
  have hq : q*(k-2) ≤ rankStock a * runValue k := Nat.div_mul_le_self _ _
  have ha : 4*rankStock a ≤ (a-1)^2 := by unfold rankStock; omega
  have hb : 32*q ≤ (a-1)^2*v := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k-2)
    nlinarith only [hq,Nat.mul_le_mul_right (runValue k) ha,
      Nat.mul_le_mul_left ((a-1)^2) hv]
  omega

private theorem rank_close {a k I v : ℕ} (hr : plainRank a k ≤ I)
    (hv : 8*runValue k ≤ v*(k-2)) (hs : 15*v+672 ≤ 80*a) :
    9*a^2 ≤ 10*I := by
  have h := rank_ineq hr hv
  nlinarith only [h,choose3_eq a,Nat.mul_le_mul_right (a^2) hs,
    Nat.mul_le_mul_right v (Nat.pow_le_pow_left (Nat.sub_le a 1) 2),Nat.zero_le a]

private theorem middle_sieve {a k I : ℕ} (hs : (a-k)*k^2 ≤ 4*I)
    (hk : 20 ≤ k) (ha : 2*k ≤ a) (hv : 24*a ≤ 5*k^2) :
    9*a^2 ≤ 10*I := by
  by_cases he : 4*k ≤ a
  · nlinarith only [hs,Nat.mul_le_mul_right (k^2) (show 3*a ≤ 4*(a-k) by omega),
      Nat.mul_le_mul_right a hv]
  have h : 3*a^2 ≤ 16*k*(a-k) := by
    have hp := Nat.mul_le_mul_right (4*k-a) (show a ≤ 4*(a-k) by omega)
    have eq : 4*k-a+a=4*k := by omega
    nlinarith only [hp,congrArg (fun t => a*t) eq,congrArg (fun t => (a-k)*t) eq,
      congrArg (fun t => a*t) (show a-k+k=a by omega),Nat.mul_le_mul_right a ha]
  nlinarith only [hs,Nat.mul_le_mul_right (k*(a-k)) hk,h,Nat.zero_le (a^2)]

private theorem short_sieve {a k I : ℕ} (hs : (a-k)*k^2 ≤ 4*I)
    (ha : 54 ≤ a) (hk : a ≤ 2*k) :
    9*a^2*min 5 (a-k) ≤ 50*I := by
  by_cases h : a-k ≤ 6
  · have ht := Nat.pow_le_pow_left (show 6*a ≤ 7*k by omega) 2
    nlinarith only [hs,Nat.mul_le_mul_right (a-k) ht,
      Nat.mul_le_mul_left (a^2) (min_le_right 5 (a-k)),Nat.zero_le I]
  have hh : 9*a^2 ≤ 10*I := by
    by_cases he : 15 ≤ a-k
    · nlinarith only [hs,Nat.mul_le_mul_right (k^2) he,Nat.pow_le_pow_left hk 2,Nat.zero_le I]
    have ht := Nat.pow_le_pow_left (show 8*a ≤ 11*k by omega) 2
    nlinarith only [hs,Nat.mul_le_mul_right (k^2) (show 7 ≤ a-k by omega),ht,Nat.zero_le I]
  rw [min_eq_left (by omega : 5 ≤ a-k)]
  nlinarith only [hh]

private theorem narrow {a k I : ℕ} (ha : 54 ≤ a) (hk : 17 ≤ k) (hu : k ≤ 19)
    (hr : plainRank a k ≤ I) (hs : (a-k)*k^2 ≤ 4*I) :
    9*a^2 ≤ 10*I := by
  obtain ⟨_,b,c,d⟩ := small_runs
  have edge (m : ℕ) (hm : a ≤ m) : a^2+54*m ≤ (54+m)*a := by
    nlinarith only [Nat.mul_le_mul_right (m-a) ha,
      congrArg (fun t => a*t) (show m-a+a=m by omega),show m-a+a=m by omega]
  interval_cases k
  · by_cases h : 57 ≤ a
    · exact rank_close hr (v := 257) (by omega) (by omega)
    by_cases he : a = 56
    · subst a
      have := rank_ineq hr (v := 257) (by omega)
      have h56 := choose3_eq 56
      norm_num at h56 this ⊢
      omega
    have h' := edge 55 (by omega)
    norm_num at hs
    omega
  · by_cases h : 63 ≤ a
    · exact rank_close hr (v := 288) (by omega) (by omega)
    have h' := edge 62 (by omega)
    norm_num at hs
    omega
  · by_cases h : 69 ≤ a
    · exact rank_close hr (v := 320) (by omega) (by omega)
    have h' := edge 68 (by omega)
    norm_num at hs
    omega

theorem row_scalar {a k I : ℕ} (ha : 54 ≤ a)
    (hr : plainRank a k ≤ I) (hs : (a-k)*sieveUnit k ≤ I) :
    9*a^2*min 5 (a-k) ≤ 50*I := by
  have base (h : 9*a^2 ≤ 10*I) : 9*a^2*min 5 (a-k) ≤ 50*I := by
    nlinarith only [Nat.mul_le_mul h (min_le_left 5 (a-k))]
  by_cases hk : k ≤ 16
  · apply base
    apply rank_close hr (v := 232) _ (by omega)
    by_cases hl : 3 ≤ k
    · have h := run_ratio hl hk
      rw [small_runs.1] at h
      omega
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [runValue]
  have hv : (a-k)*k^2 ≤ 4*I := by
    nlinarith only [Nat.mul_le_mul_left (a-k) (sieve_quarter (by omega : 16 ≤ k)),hs]
  by_cases he : a ≤ 2*k
  · exact short_sieve hv ha he
  apply base
  by_cases hu : k ≤ 19
  · exact narrow ha (by omega) hu hr hv
  by_cases hh : 24*a ≤ 5*k^2
  · exact middle_sieve hv (by omega) (by omega) hh
  have := Nat.pow_le_pow_left (by omega : 20 ≤ k) 2
  exact rank_close hr (parity_bound k (by omega)) (by omega)

theorem row_price (A : Finset ℕ) (ha : 54 ≤ A.card) :
    9*A.card^2*min 5 (deficit A) ≤ 50*(intrinsic A).card :=
  row_scalar ha (plain_rank_price A) (sieve_price A)

#print axioms row_scalar
#print axioms row_price
end Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
