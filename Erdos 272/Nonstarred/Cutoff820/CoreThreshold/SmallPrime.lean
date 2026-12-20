import Nonstarred.Cutoff820.ShortCore820.ReducedException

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
  (trialSites 28 ×ˢ trialSites 410).filter (fun p => p.1 < p.2 ∧ p.1*p.2 ≤ 820)

private def trialWeight (p q : ℕ) : ℕ :=
  if passesTrial p && passesTrial q && decide (p < q ∧ p*q ≤ 820) then
    820/(p*q) else 0

private theorem trial_sum_eq :
    (∑ p ∈ smallPrimeProducts, 820/(p.1*p.2)) =
      ∑ p ∈ Icc 2 28, ∑ q ∈ Icc 2 410, trialWeight p q := by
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
private theorem trial_bound :
    (∑ p ∈ smallPrimeProducts, 820/(p.1*p.2)) ≤ 1164 := by
  rw [trial_sum_eq]
  simp only [finite_sum_icc_as_list]
  decide +kernel

theorem small_exception_saving {n : ℕ} (hn : 820 ≤ n) (hu : n ≤ 821) :
    floorExceptionBound n + 228 ≤ reducedExceptionBound n := by
  let T := (primeIndexPairs n).filter (fun p => p.1*p.2 ≤ n-1)
  have hsub : T ⊆ smallPrimeProducts := by
    intro p hp
    obtain ⟨hpair,hprod⟩ := mem_filter.mp hp
    obtain ⟨hmem,hlt⟩ := mem_filter.mp hpair
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hmem
    have hprime₁ := (mem_filter.mp hp₁).2
    have hprime₂ := (mem_filter.mp hp₂).2
    have h₁ := hprime₁.two_le
    have h₂ : p.1*p.2 ≤ 820 := by omega
    have hl := Nat.mul_le_mul_left p.1 hlt.le
    have hr := Nat.mul_le_mul_right p.2 h₁
    have hsq : p.1^2 ≤ 820 := by simpa only [pow_two] using hl.trans h₂
    have hp28 : p.1 ≤ 28 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 29 ≤ p.1 by omega) 2
      omega
    have hp410 : p.2 ≤ 410 := by omega
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,hp28⟩,prime_passesTrial hprime₁⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime₂.two_le,hp410⟩,prime_passesTrial hprime₂⟩⟩,hlt,h₂⟩
  have hT : (∑ p ∈ T, (n-1)/(p.1*p.2)) ≤ 1164 := by
    refine le_trans ?_ trial_bound
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    exact sum_le_sum (fun _ _ => Nat.div_le_div_right (by omega : n-1 ≤ 820))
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
  omega

#print axioms small_exception_saving
end Erdos272.Nonstarred.Cutoff820
