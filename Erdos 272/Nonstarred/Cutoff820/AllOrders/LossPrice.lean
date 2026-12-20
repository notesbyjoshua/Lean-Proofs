import Nonstarred.Cutoff820.AllOrders.LossBound
import Nonstarred.Cutoff820.AllOrders.SieveCover

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset DenseChecks

theorem loss_le_mask {T : Finset ℕ} {f : Bool} {k : ℕ}
    (hsub : T ⊆ Icc 1 (max 160 k)) (hkeep : ∀ p ∈ T, Loss.keep f p) :
    ∑ p ∈ T, ((k+p-1)/p).choose 2 ≤ addUp (Loss.mask f (Loss.pairs k)) (max 160 k) := by
  rw [Loss.sum_eq]
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro p hp
  rw [Loss.mask,if_pos (hkeep p hp),Nat.choose_two_right]
  exact le_rfl

private theorem prime_keep {p : ℕ} (hp : p.Prime) : Loss.keep false p := by
  have ht := hp.two_le
  have h (d : ℕ) (hd : 2 ≤ d) : p%d ≠ 0 ∨ d = p := by
    by_cases hz : p%d = 0
    · exact Or.inr ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hz)).resolve_left (by omega))
    · exact Or.inl hz
  have := h 2 (by decide)
  have := h 3 (by decide)
  have := h 5 (by decide)
  simp only [Loss.keep,Bool.false_eq_true,↓reduceIte]
  omega

theorem sieve_quarter {k : ℕ} (hk : 16 ≤ k) : k^2 ≤ 4*sieveUnit k := by
  have hl : sieveLoss k ≤ addUp (Loss.mask false (Loss.pairs k)) (max 160 k) := by
    apply loss_le_mask
    · intro p hp
      obtain ⟨hr,hpr⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨hpr.pos,(mem_range.mp hr).le.trans (le_max_right _ _)⟩
    · exact fun _ hp => prime_keep (mem_filter.mp hp).2
  have h := Loss.universal false k hk
  simp only [Bool.false_eq_true,↓reduceIte] at h
  unfold sieveUnit
  rw [Nat.choose_two_right]
  have hdiv : 2 ∣ k*(k-1) := by
    rcases (show 2 ∣ k ∨ 2 ∣ k-1 by omega) with h₁|h₁
    · exact dvd_mul_of_dvd_left h₁ _
    · exact dvd_mul_of_dvd_right h₁ _
  obtain ⟨t,ht⟩ := hdiv
  omega

private theorem combine {a k I : ℕ} (hs : 39 ≤ a) (hd : 1 ≤ a-k)
    (h : (a-1)*(a-k) ≤ I+(a-2)) (hu : (a-k)*sieveUnit k ≤ I) :
    7*a^2 ≤ 30*I ∧ (2 ≤ a-k → 2*a^2 ≤ 5*I) := by
  suffices a-k = 1 ∧ 7*a^2 ≤ 30*I ∨ 2*a^2 ≤ 5*I by
    rcases this with ⟨he,hl⟩|hl
    · exact ⟨hl,by omega⟩
    · constructor <;> omega
  by_cases hb : 2*k ≤ a
  · right
    have e := Nat.mul_le_mul_left (a-1) (show a ≤ 2*(a-k) by omega)
    have e' := congrArg (fun z => z*a) (show a-1+1 = a by omega)
    dsimp only at e'
    nlinarith only [h,e,e',show a-2+2=a by omega,Nat.mul_le_mul_right a hs,hs]
  have hm : (a-k)*k^2 ≤ 4*I := by
    linarith only [Nat.mul_le_mul_left (a-k) (sieve_quarter (by omega : 16 ≤ k)),hu]
  by_cases h₁ : a-k = 1
  · left
    refine ⟨h₁,?_⟩
    rw [h₁,one_mul] at hm
    have ht : 38 ≤ k := by omega
    rw [show a = k+1 by omega]
    nlinarith only [hm,ht,Nat.mul_le_mul_right k ht]
  right
  by_cases h₇ : 7 ≤ a-k
  · nlinarith only [hm,Nat.mul_le_mul_right (k^2) h₇,
      Nat.pow_le_pow_left (show a ≤ 2*k by omega) 2,Nat.zero_le (k^2)]
  by_cases h₂ : a-k = 2
  · rw [h₂] at hm
    have ht : 37 ≤ k := by omega
    rw [show a = k+2 by omega]
    nlinarith only [hm,ht,Nat.mul_le_mul_right k ht]
  have ht : 33 ≤ k := by omega
  nlinarith only [hm,ht,Nat.mul_le_mul_right k ht,
    Nat.mul_le_mul_right (k^2) (show 3 ≤ a-k by omega),
    Nat.pow_le_pow_left (show a ≤ k+6 by omega) 2]

theorem omitter_price {A : Finset ℕ} (hs : 39 ≤ A.card) (hd : 1 ≤ A.card-longest A) :
    7*A.card^2 ≤ 30*(intrinsic A).card ∧
      (2 ≤ A.card-longest A → 2*A.card^2 ≤ 5*(intrinsic A).card) :=
  combine hs hd (consecutive_price A) (sieve_price A)

#print axioms sieve_quarter
#print axioms omitter_price
end Erdos272.Nonstarred.Cutoff820.AllOrders
