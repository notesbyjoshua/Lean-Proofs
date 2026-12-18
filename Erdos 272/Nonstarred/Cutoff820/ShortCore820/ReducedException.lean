import Nonstarred.Cutoff820.ShortCore820.ExactException
import Mathlib.Data.Nat.Sqrt

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private def trialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23]

private def passesTrial (p : ℕ) : Bool :=
  trialDivisors.all (fun d => p == d || p % d != 0)

private theorem prime_passesTrial {p : ℕ} (hp : p.Prime) : passesTrial p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have hd₂ : 2 ≤ d := by
    simp only [trialDivisors,List.mem_cons,List.not_mem_nil,or_false] at hd
    omega
  by_cases h : d ∣ p
  · have he := (hp.eq_one_or_self_of_dvd d h).resolve_left (by omega)
    simp [he]
  · have he : p % d ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    simp [he]

private def trialSites (m : ℕ) : Finset ℕ :=
  (Icc 2 m).filter (fun p => passesTrial p = true)

private def smallPrimeProducts : Finset (ℕ × ℕ) :=
  (trialSites 36 ×ˢ trialSites 674).filter (fun p => p.1 < p.2 ∧ p.1*p.2 ≤ 1348)

private def roundedReciprocal (p : ℕ × ℕ) : ℕ :=
  (10000+p.1*p.2-1)/(p.1*p.2)

theorem finite_sum_icc_as_list (a b : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ Icc a b, f k) = ((List.range' a (b+1-a)).map f).sum := by
  rw [Nat.Icc_eq_range']
  change ((↑(List.range' a (b+1-a)) : Multiset ℕ).map f).sum = _
  rw [Multiset.map_coe,Multiset.sum_coe]

private def trialWeight (p q : ℕ) : ℕ :=
  if passesTrial p && passesTrial q && decide (p < q ∧ p*q ≤ 1348) then
    roundedReciprocal (p,q) else 0

private theorem trial_sum_eq :
    (∑ p ∈ smallPrimeProducts, roundedReciprocal p) =
      ∑ p ∈ Icc 2 36, ∑ q ∈ Icc 2 674, trialWeight p q := by
  rw [smallPrimeProducts,sum_filter,sum_product]
  simp only [trialSites,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : passesTrial p = true
  · simp only [hp,if_true]
    apply sum_congr rfl
    intro q _
    by_cases hq : passesTrial q = true <;> simp [trialWeight,hp,hq]
  · simp [trialWeight,hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rounded_trial_bound :
    (∑ p ∈ smallPrimeProducts, roundedReciprocal p) ≤ 17000 := by
  rw [trial_sum_eq]
  simp only [finite_sum_icc_as_list]
  decide +kernel

def reducedExceptionBound (n : ℕ) : ℕ :=
  2 * (∑ k ∈ Icc 2 n, (n-1)/k) + 17*(n-1)/10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The prime contribution on the finite window is bounded by a single
rounded reciprocal sum over small prime products. -/
theorem floor_exception_le_reduced {n : ℕ} (hn : n ≤ 1349) :
    floorExceptionBound n ≤ reducedExceptionBound n := by
  let T := (primeIndexPairs n).filter (fun p => p.1*p.2 ≤ n-1)
  have hsub : T ⊆ smallPrimeProducts := by
    intro p hp
    obtain ⟨hpair,hprod⟩ := mem_filter.mp hp
    obtain ⟨hmem,hlt⟩ := mem_filter.mp hpair
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hmem
    have hprime₁ := (mem_filter.mp hp₁).2
    have hprime₂ := (mem_filter.mp hp₂).2
    have h₁ := hprime₁.two_le
    have h₂ : p.1*p.2 ≤ 1348 := by omega
    have hl := Nat.mul_le_mul_left p.1 hlt.le
    have hr := Nat.mul_le_mul_right p.2 h₁
    have hsq : p.1^2 ≤ 1348 := by simpa only [pow_two] using hl.trans h₂
    have hp36 : p.1 ≤ 36 := by
      have h := Nat.le_sqrt'.mpr hsq
      exact h.trans (by decide)
    have hp674 : p.2 ≤ 674 := by omega
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,hp36⟩,prime_passesTrial hprime₁⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime₂.two_le,hp674⟩,prime_passesTrial hprime₂⟩⟩,hlt,h₂⟩
  have hsum : (∑ p ∈ T, roundedReciprocal p) ≤ 17000 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans rounded_trial_bound
  have hpoint p (hp : p ∈ T) :
      10000*((n-1)/(p.1*p.2)) ≤ (n-1)*roundedReciprocal p := by
    let d := p.1*p.2
    have hd : 0 < d := by
      have h := mem_filter.mp (hsub hp)
      have hpair := mem_product.mp h.1
      exact Nat.mul_pos (by have := (mem_Icc.mp (mem_filter.mp hpair.1).1).1; omega)
        (by have := (mem_Icc.mp (mem_filter.mp hpair.2).1).1; omega)
    have hr : 10000 ≤ roundedReciprocal p*d := by
      have hmod := Nat.mod_lt (10000+d-1) hd
      have hadd := Nat.div_add_mod (10000+d-1) d
      change d*((10000+d-1)/d)+(10000+d-1)%d = 10000+d-1 at hadd
      rw [Nat.mul_comm d] at hadd
      change 10000 ≤ ((10000+d-1)/d)*d
      omega
    have hh := Nat.mul_le_mul (Nat.div_mul_le_self (n-1) d) (le_refl (roundedReciprocal p))
    have hh' := Nat.mul_le_mul_left ((n-1)/d) hr
    change 10000*((n-1)/d) ≤ _
    calc
      _ ≤ ((n-1)/d)*(roundedReciprocal p*d) := by simpa only [Nat.mul_comm 10000] using hh'
      _ = (((n-1)/d)*d)*roundedReciprocal p := by ring
      _ ≤ _ := hh
  have hb := sum_le_sum hpoint
  rw [← mul_sum,← mul_sum] at hb
  have h := hb.trans (Nat.mul_le_mul_left (n-1) hsum)
  have hT : (∑ p ∈ T, (n-1)/(p.1*p.2)) ≤ 17*(n-1)/10 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
    omega
  have he : (∑ p ∈ primeIndexPairs n, (n-1)/(p.1*p.2)) =
      ∑ p ∈ T, (n-1)/(p.1*p.2) := by
    rw [show T = (primeIndexPairs n).filter (fun p => p.1*p.2 ≤ n-1) from rfl,sum_filter]
    apply sum_congr rfl
    intro p _
    split
    · rfl
    · exact Nat.div_eq_of_lt (by omega)
  unfold floorExceptionBound reducedExceptionBound
  rw [he]
  exact Nat.add_le_add_left hT _

#print axioms floor_exception_le_reduced

end Erdos272.Nonstarred.Cutoff820
