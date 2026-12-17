import Nonstarred.Cutoff820.TwelveGap
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private def primeLoad (b : ℕ) : ℕ := ∑ q ∈ b.primeFactors, (q-1)/2

private def GoodCapacity (b : ℕ) : Prop :=
  2*(b.divisors.card-1)+primeLoad b ≤ b.totient

private theorem smallerPrimes_card_le {q : ℕ} (hq : q % 2 = 1) :
    (smallerPrimes q).card ≤ (q-1)/2 := by
  have hc : (smallerPrimes q).card ≤ (Icc 1 ((q-1)/2)).card := by
    apply card_le_card_of_injOn (fun p : ℕ => (p+1)/2)
    · intro p hp
      obtain ⟨hb,hp⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ico.mp hb
      rcases hp.eq_two_or_odd with rfl | he
      · exact mem_Icc.mpr ⟨by decide,by omega⟩
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro p hp q hq he
      change (p+1)/2 = (q+1)/2 at he
      obtain ⟨_,hp⟩ := mem_filter.mp hp
      obtain ⟨_,hq⟩ := mem_filter.mp hq
      have hp₂ := hp.two_le
      have hq₂ := hq.two_le
      rcases hp.eq_two_or_odd with rfl | hp' <;>
        rcases hq.eq_two_or_odd with hq' | hq' <;> omega
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using hc

private theorem prime_slots_le_load (b : ℕ) :
    (primeRunSlots b).card ≤ primeLoad b := by
  rw [primeRunSlots,card_sigma,primeLoad]
  apply sum_le_sum
  intro q hq
  rcases (Nat.mem_primeFactors.mp hq).1.eq_two_or_odd with rfl | hodd
  · simp [smallerPrimes]
  · exact smallerPrimes_card_le hodd

private theorem prime_load_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    primeLoad (p^k) = (p-1)/2 := by
  simp only [primeLoad,Nat.primeFactors_prime_pow hk.ne' hp,sum_singleton]

private theorem prime_load_prime {p : ℕ} (hp : p.Prime) : primeLoad p = (p-1)/2 := by
  simpa only [pow_one] using prime_load_pow (k := 1) hp (by decide)

private theorem divisors_pow_card {p k : ℕ} (hp : p.Prime) : (p^k).divisors.card = k+1 := by
  rw [Nat.divisors_prime_pow hp,card_map,card_range]

private theorem prime_load_mul {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) :
    primeLoad (a*b) = primeLoad a + primeLoad b := by
  simp only [primeLoad,Nat.primeFactors_mul ha hb,sum_union h.disjoint_primeFactors]

private theorem prime_load_fifteen : primeLoad 15 = 3 := by
  rw [show 15 = 3*5 by decide,
    prime_load_mul (show Nat.Coprime 3 5 by decide) (by decide) (by decide),
    prime_load_prime Nat.prime_three,prime_load_prime Nat.prime_five]

private theorem linear_le_power_mul {a r p : ℕ} (har : r ≤ a) (hp : 2 ≤ p) (k : ℕ) :
    a+r*k ≤ p^k*a := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hg : 2*(p^k*a) ≤ p*(p^k*a) := Nat.mul_le_mul_right _ hp
      have ht : p^(k+1)*a = p*(p^k*a) := by rw [pow_succ']; ac_rfl
      rw [ht]
      have hmul := Nat.mul_le_mul_left 2 ih
      rw [Nat.mul_succ]
      omega

private theorem prime_pow_good {p k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hk : 0 < k) :
    GoodCapacity (p^k) := by
  rw [GoodCapacity,prime_load_pow hp hk,divisors_pow_card hp,Nat.add_sub_cancel,
    Nat.totient_prime_pow hp hk]
  have hg := linear_le_power_mul (a := p-1) (r := 2) (p := p) (by omega) hp.two_le (k-1)
  omega

private theorem three_pow_good {k : ℕ} (hk : 2 ≤ k) : GoodCapacity (3^k) := by
  have hpos : 0 < k := by omega
  rw [GoodCapacity,prime_load_pow Nat.prime_three hpos,divisors_pow_card Nat.prime_three,
    Nat.add_sub_cancel,Nat.totient_prime_pow Nat.prime_three hpos]
  have hg := linear_le_power_mul (a := 6) (r := 2) (p := 3) (by decide) (by decide) (k-2)
  have h : 3^(k-1)*2 = 3^(k-2)*6 := by rw [show k-1 = (k-2)+1 by omega,pow_succ,Nat.mul_assoc]
  rw [h]
  omega

private theorem prime_load_pos {a : ℕ} (ha : 1 < a) (ho : Odd a) : 1 ≤ primeLoad a := by
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have h2 : p ≠ 2 := fun he => Nat.not_even_iff_odd.2 ho (even_iff_two_dvd.2 (he ▸ hpa))
  have hterm : 1 ≤ (p-1)/2 := by have := hp.two_le; omega
  exact hterm.trans (single_le_sum (f := fun q => (q-1)/2) (fun _ _ => Nat.zero_le _)
    (Nat.mem_primeFactors.mpr ⟨hp,hpa,by omega⟩))

private theorem divisors_card_ge_two {a : ℕ} (ha : 1 < a) : 2 ≤ a.divisors.card := by
  have hsub : ({1,a} : Finset ℕ) ⊆ a.divisors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · rw [mem_singleton.mp hx]
      exact Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have h := card_le_card hsub
  rw [card_pair (show 1 ≠ a by omega)] at h
  exact h

private theorem good_mul {a b : ℕ} (h : a.Coprime b) (ha : 1 < a) (hb : 1 < b)
    (hA : GoodCapacity a) (hB : GoodCapacity b)
    (hEa : 1 ≤ primeLoad a) (hEb : 1 ≤ primeLoad b) : GoodCapacity (a*b) := by
  let A := a.divisors.card-1
  let B := b.divisors.card-1
  let E := primeLoad a-1
  let F := primeLoad b-1
  have hApos : 1 ≤ A := by have := divisors_card_ge_two ha; dsimp [A]; omega
  have hBpos : 1 ≤ B := by have := divisors_card_ge_two hb; dsimp [B]; omega
  have haD : a.divisors.card = A+1 := by have := divisors_card_ge_two ha; dsimp [A]; omega
  have hbD : b.divisors.card = B+1 := by have := divisors_card_ge_two hb; dsimp [B]; omega
  have hEA : primeLoad a = E+1 := by dsimp [E]; omega
  have hFB : primeLoad b = F+1 := by dsimp [F]; omega
  change 2*A+primeLoad a ≤ a.totient at hA
  change 2*B+primeLoad b ≤ b.totient at hB
  rw [hEA] at hA
  rw [hFB] at hB
  have hprod := Nat.mul_le_mul hA hB
  have hAB : 1 ≤ A*B := Nat.mul_le_mul hApos hBpos
  have hmain : 2*((A+1)*(B+1))+E+F ≤ a.totient*b.totient := by
    nlinarith only [hprod,hAB,Nat.zero_le (A*F),Nat.zero_le (B*E),Nat.zero_le (E*F)]
  rw [GoodCapacity,h.card_divisors_mul,prime_load_mul h (by omega) (by omega),Nat.totient_mul h,
    haD,hbD,hEA,hFB]
  have hpos : 1 ≤ (A+1)*(B+1) := Nat.mul_le_mul (Nat.succ_pos _) (Nat.succ_pos _)
  omega

private theorem good_no_two_three {b : ℕ} (hb : 1 < b) (ho : Odd b) (h3 : ¬ 3 ∣ b) :
    GoodCapacity b ∧ 2 ≤ primeLoad b ∧
      (primeLoad b < 3 → ∃ k, 0 < k ∧ b = 5^k) := by
  revert hb ho h3
  induction b using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => omega
  | hp p k hp hk =>
      intro _ ho h3
      have h2n : p ≠ 2 := fun he => Nat.not_even_iff_odd.2 ho (even_iff_two_dvd.2
        (he ▸ dvd_pow_self p hk.ne'))
      have h3n : p ≠ 3 := fun he => h3 (he ▸ dvd_pow_self p hk.ne')
      have hop := hp.eq_two_or_odd.resolve_left h2n
      have hp5 : 5 ≤ p := by have := hp.two_le; omega
      refine ⟨prime_pow_good hp hp5 hk,?_⟩
      rw [prime_load_pow hp hk]
      exact ⟨by omega, fun h => ⟨k,hk,by rw [show p = 5 by omega]⟩⟩
  | h a b ha hb hcop ihA ihB =>
      intro _ ho h3
      obtain ⟨hoA,hoB⟩ := Nat.odd_mul.mp ho
      obtain ⟨hA,hEa,_⟩ := ihA ha hoA (fun h => h3 (h.trans (dvd_mul_right a b)))
      obtain ⟨hB,hEb,_⟩ := ihB hb hoB (fun h => h3 (h.trans (dvd_mul_left b a)))
      refine ⟨good_mul hcop ha hb hA hB (by omega) (by omega),?_⟩
      rw [prime_load_mul hcop (by omega) (by omega)]
      exact ⟨by omega,fun h => (by omega : False).elim⟩

private theorem three_times_good {b : ℕ} (hb : 1 < b) (ho : Odd b)
    (h3 : ¬ 3 ∣ b) (hne : 3*b ≠ 15) : GoodCapacity (3*b) := by
  have hcop := (Nat.prime_three.coprime_iff_not_dvd).2 h3
  obtain ⟨hB,hEb,h5⟩ := good_no_two_three hb ho h3
  have h3card : (3 : ℕ).divisors.card = 2 := by decide
  have h3load : primeLoad 3 = 1 := prime_load_prime Nat.prime_three
  have h3tot : Nat.totient 3 = 2 := by decide
  rw [GoodCapacity,hcop.card_divisors_mul,prime_load_mul hcop (by decide) (by omega),
    Nat.totient_mul hcop,h3card,h3load,h3tot]
  by_cases he : 3 ≤ primeLoad b
  · have hB' := hB
    unfold GoodCapacity at hB'
    have hone : 1 ≤ b.divisors.card := card_pos.mpr
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
    omega
  · obtain ⟨k,hk,rfl⟩ := h5 (by omega)
    have hnot : k ≠ 1 := fun he => hne (by simp [he])
    have hk₂ : 2 ≤ k := by omega
    rw [divisors_pow_card Nat.prime_five,prime_load_pow Nat.prime_five hk,
      Nat.totient_prime_pow Nat.prime_five hk]
    have hg := linear_le_power_mul (a := 40) (r := 4) (p := 5) (by decide) (by decide) (k-2)
    have h : 2*(5^(k-1)*(5-1)) = 5^(k-2)*40 := by
      rw [show k-1 = (k-2)+1 by omega,pow_succ]
      ring
    rw [h]
    omega

private theorem fifteen_times_good {b : ℕ} (hb : 1 < b) (ho : Odd b)
    (h3 : ¬ 3 ∣ b) (hcop : Nat.Coprime 15 b) : GoodCapacity (15*b) := by
  obtain ⟨hB,hEb,_⟩ := good_no_two_three hb ho h3
  unfold GoodCapacity at hB
  have h15card : (15 : ℕ).divisors.card = 4 := by decide
  have h15load : primeLoad 15 = 3 := prime_load_fifteen
  have h15tot : Nat.totient 15 = 8 := by decide
  have hone : 1 ≤ b.divisors.card := card_pos.mpr
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
  rw [GoodCapacity,hcop.card_divisors_mul,prime_load_mul hcop (by decide) (by omega),
    Nat.totient_mul hcop,h15card,h15load,h15tot]
  omega

private theorem odd_good_except {b : ℕ} (hb : 1 < b) (ho : Odd b) (h3 : b ≠ 3)
    (h15 : b ≠ 15) : GoodCapacity b := by
  revert hb ho h3 h15
  induction b using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => omega
  | hp p k hp hk =>
      intro _ ho h3 _
      have h2n : p ≠ 2 := fun he => Nat.not_even_iff_odd.2 ho (even_iff_two_dvd.2
        (he ▸ dvd_pow_self p hk.ne'))
      have hop := hp.eq_two_or_odd.resolve_left h2n
      by_cases he : p = 3
      · subst p
        have hk₂ : 2 ≤ k := by
          by_contra! hs
          have hk₁ : k = 1 := by omega
          exact h3 (by simp [hk₁])
        exact three_pow_good hk₂
      · exact prime_pow_good hp (by have := hp.two_le; omega) hk
  | h a b ha hb hcop ihA ihB =>
      intro _ ho _ h15
      obtain ⟨hoA,hoB⟩ := Nat.odd_mul.mp ho
      by_cases ha3 : a = 3
      · subst a
        exact three_times_good hb hoB ((Nat.prime_three.coprime_iff_not_dvd).1 hcop) h15
      by_cases hb3 : b = 3
      · subst b
        rw [Nat.mul_comm]
        exact three_times_good ha hoA ((Nat.prime_three.coprime_iff_not_dvd).1 hcop.symm)
          (by rwa [Nat.mul_comm] at h15)
      by_cases ha15 : a = 15
      · subst a
        have hcop3 := hcop.coprime_dvd_left (show 3 ∣ 15 by decide)
        exact fifteen_times_good hb hoB ((Nat.prime_three.coprime_iff_not_dvd).1 hcop3) hcop
      by_cases hb15 : b = 15
      · subst b
        rw [Nat.mul_comm]
        have hcop3 := hcop.symm.coprime_dvd_left (show 3 ∣ 15 by decide)
        exact fifteen_times_good ha hoA ((Nat.prime_three.coprime_iff_not_dvd).1 hcop3) hcop.symm
      exact good_mul hcop ha hb (ihA ha hoA ha3 ha15) (ihB hb hoB hb3 hb15)
        (prime_load_pos ha hoA) (prime_load_pos hb hoB)

private theorem odd_run_slot_capacity {b : ℕ} (hb : 1 < b) (ho : Odd b) :
    runSlotCapacity {3,15} b ≤ b.totient := by
  have hp := prime_slots_le_load b
  by_cases h : b ∈ ({3,15} : Finset ℕ)
  · rw [runSlotCapacity, if_pos h,Nat.add_zero]
    rcases mem_insert.mp h with rfl | hb'
    · exact hp.trans (show primeLoad 3 ≤ (3 : ℕ).totient by rw [prime_load_prime Nat.prime_three]; decide)
    · have he : b = 15 := mem_singleton.mp hb'
      subst b
      exact hp.trans (show primeLoad 15 ≤ (15 : ℕ).totient by rw [prime_load_fifteen]; decide)
  · rw [runSlotCapacity,if_neg h]
    have hg := odd_good_except hb ho (fun he => h (by simp [he])) (fun he => h (by simp [he]))
    unfold GoodCapacity at hg
    omega

theorem fixed_pair_odd_gap_board_bound {n u v : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hodd : Odd (v-u)) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card-2 := by
  refine fixed_pair_from_run_reserve_capacity (free := {3,15}) hF hSF huv hu hv hU hpair hNA ?_ ?_
  · intro b hb c hc
    simp only [mem_insert,mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide
  · intro b hbm hb
    have ho : Odd b := by
      obtain ⟨k,hk⟩ := hbm
      rw [hk] at hodd
      exact (Nat.odd_mul.mp hodd).1
    exact odd_run_slot_capacity hb ho

private theorem two_coprime_pow {p k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    Nat.Coprime 2 (p^k) := by
  apply (Nat.prime_two.coprime_iff_not_dvd).2
  intro hd
  have he := Nat.prime_two.dvd_of_dvd_pow hd
  exact (by omega : 2 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 he)

private theorem two_times_pow_good {p k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hk : 2 ≤ k) :
    GoodCapacity (2*p^k) := by
  have hk0 : 0 < k := by omega
  have hc := two_coprime_pow (k := k) hp h5
  have hd₂ : (2 : ℕ).divisors.card = 2 := by decide
  have hl₂ : primeLoad 2 = 0 := prime_load_prime Nat.prime_two
  rw [GoodCapacity,hc.card_divisors_mul,divisors_pow_card hp,hd₂,
    prime_load_mul hc (by decide) (pow_ne_zero _ hp.ne_zero),hl₂,prime_load_pow hp hk0,
    Nat.totient_mul hc,Nat.totient_two,one_mul,Nat.totient_prime_pow hp hk0]
  have hmul : 5*(p-1) ≤ p*(p-1) := Nat.mul_le_mul_right _ h5
  have hp' : 4 ≤ p*(p-1) := by omega
  have hg := linear_le_power_mul (a := p*(p-1)) (r := 4) (p := p) hp' hp.two_le (k-2)
  have h : p^(k-1)*(p-1) = p^(k-2)*(p*(p-1)) := by
    rw [show k-1 = (k-2)+1 by omega,pow_succ,Nat.mul_assoc]
  rw [h]
  omega

private theorem capacity_of_good {free : Finset ℕ} {b : ℕ} (h : GoodCapacity b) :
    runSlotCapacity free b ≤ b.totient := by
  have hs := prime_slots_le_load b
  unfold GoodCapacity at h
  by_cases hb : b ∈ free <;> simp only [runSlotCapacity,hb,if_true,if_false] <;> omega

theorem fixed_pair_twice_large_prime_power_gap_board_bound {n u v p k : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hp : p.Prime) (h5 : 5 ≤ p) (hgap : v-u = 2*p^k)
    (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A) : S.card ≤ U.card-2 := by
  refine fixed_pair_from_run_reserve_capacity (free := {2,2*p}) hF hSF huv hu hv hU hpair hNA ?_ ?_
  · intro b hb c hc
    simp only [mem_insert,mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact Or.inl (dvd_refl _)
    · exact Or.inl (dvd_mul_right _ _)
    · exact Or.inr (dvd_mul_right _ _)
    · exact Or.inl (dvd_refl _)
  · intro b hb hpos
    rw [hgap] at hb
    obtain ⟨a,c,ha,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hc
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl
    · rw [one_mul] at hpos ⊢
      have hi : 0 < i := by
        by_contra! hi
        have he : i = 0 := by omega
        simp [he] at hpos
      exact capacity_of_good (prime_pow_good hp h5 hi)
    · by_cases hi : 2 ≤ i
      · exact capacity_of_good (two_times_pow_good hp h5 hi)
      · have he : i = 0 ∨ i = 1 := by omega
        rcases he with rfl | rfl
        · have hsmall : runSlotCapacity ({2,2*p} : Finset ℕ) 2 ≤ (2 : ℕ).totient := by
            have hload : primeLoad 2 = 0 := prime_load_prime Nat.prime_two
            have hs := (prime_slots_le_load 2).trans_eq hload
            rw [runSlotCapacity,if_pos (by simp),Nat.add_zero,Nat.totient_two]
            omega
          simpa only [pow_zero,Nat.mul_one] using hsmall
        · have hs := prime_slots_le_load (2*p)
          have hload : primeLoad (2*p) = (p-1)/2 := by
            have hh : primeLoad p = (p-1)/2 := by
              simpa only [pow_one] using prime_load_pow (k := 1) hp (by decide)
            have hload₂ : primeLoad 2 = 0 := prime_load_prime Nat.prime_two
            have hc : Nat.Coprime 2 p := by simpa only [pow_one] using two_coprime_pow (k := 1) hp h5
            rw [prime_load_mul hc (by decide) hp.ne_zero,hload₂,hh,zero_add]
          rw [pow_one,runSlotCapacity,if_pos (by simp),Nat.add_zero]
          have hc : Nat.Coprime 2 p := by simpa only [pow_one] using two_coprime_pow (k := 1) hp h5
          rw [Nat.totient_mul hc,Nat.totient_two,one_mul,Nat.totient_prime hp]
          omega

private def twiceThreeFree (side : Bool) : Finset ℕ :=
  if side then {2,6,18} else {3,6,18}

private theorem twiceThreeFree_chain (side : Bool) {b c : ℕ}
    (hb : b ∈ twiceThreeFree side) (hc : c ∈ twiceThreeFree side) : b ∣ c ∨ c ∣ b := by
  cases side <;>
    simp only [twiceThreeFree, Bool.false_eq_true, if_false, if_true, mem_insert, mem_singleton]
      at hb hc <;>
    rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> decide

private theorem sided_capacity_of_good {free : Bool → Finset ℕ} {b : ℕ}
    (h : GoodCapacity b) : sidedRunSlotCapacity free b ≤ b.totient := by
  have hs := prime_slots_le_load b
  unfold GoodCapacity at h
  rw [sidedRunSlotCapacity_eq]
  by_cases hl : b ∈ free true <;> by_cases hr : b ∈ free false <;>
    simp only [hl,hr,if_true,if_false,Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.one_mul] <;> omega

private theorem twice_three_pow_values {i : ℕ} (hi : 0 < i) :
    (2*3^i : ℕ).divisors.card = 2*(i+1) ∧
    primeLoad (2*3^i) = 1 ∧ (2*3^i : ℕ).totient = 3^(i-1)*2 := by
  have hc : Nat.Coprime 2 (3^i) := (show Nat.Coprime 2 3 by decide).pow_right _
  have hcard : (2 : ℕ).divisors.card = 2 := by decide
  have hload : primeLoad 2 = 0 := prime_load_prime Nat.prime_two
  rw [hc.card_divisors_mul,hcard,divisors_pow_card Nat.prime_three,
    prime_load_mul hc (by decide) (pow_ne_zero _ (by decide)),hload,
    prime_load_pow Nat.prime_three hi,Nat.totient_mul hc,Nat.totient_two,one_mul,
    Nat.totient_prime_pow Nat.prime_three hi]
  exact ⟨rfl,rfl,rfl⟩

private theorem twice_three_good {i : ℕ} (hi : 3 ≤ i) : GoodCapacity (2*3^i) := by
  obtain ⟨hcard,hload,htot⟩ := twice_three_pow_values (show 0 < i by omega)
  rw [GoodCapacity,hcard,hload,htot]
  have hg := linear_le_power_mul (a := 18) (r := 4) (p := 3) (by decide) (by decide) (i-3)
  have he : 3^(i-1)*2 = 3^(i-3)*18 := by
    rw [show i-1 = i-3+2 by omega,pow_add,Nat.mul_assoc]
    rfl
  rw [he]
  omega

private theorem twice_three_small_capacity {b : ℕ} (hb : b = 2 ∨ b = 3 ∨ b = 6 ∨ b = 18) :
    sidedRunSlotCapacity twiceThreeFree b ≤ b.totient := by
  have hs := prime_slots_le_load b
  have h2 : primeLoad 2 = 0 := prime_load_prime Nat.prime_two
  have h3 : primeLoad 3 = 1 := prime_load_prime Nat.prime_three
  have h6 : primeLoad 6 = 1 := (twice_three_pow_values (i := 1) (by decide)).2.1
  have h18 : primeLoad 18 = 1 := (twice_three_pow_values (i := 2) (by decide)).2.1
  rw [sidedRunSlotCapacity_eq]
  rcases hb with rfl | rfl | rfl | rfl
  · rw [h2] at hs
    have hcap : (if 2 ∈ twiceThreeFree false then 0 else 1) +
        (if 2 ∈ twiceThreeFree true then 0 else 1) = 1 := by decide
    rw [hcap,show (2 : ℕ).divisors.card = 2 by decide,Nat.totient_two]
    omega
  · rw [h3] at hs
    have hcap : (if 3 ∈ twiceThreeFree false then 0 else 1) +
        (if 3 ∈ twiceThreeFree true then 0 else 1) = 1 := by decide
    rw [hcap,show (3 : ℕ).divisors.card = 2 by decide,show Nat.totient 3 = 2 by decide]
    omega
  · rw [h6] at hs
    have hcap : (if 6 ∈ twiceThreeFree false then 0 else 1) +
        (if 6 ∈ twiceThreeFree true then 0 else 1) = 0 := by decide
    rw [hcap,Nat.zero_mul,Nat.add_zero,show Nat.totient 6 = 2 by decide]
    omega
  · rw [h18] at hs
    have hcap : (if 18 ∈ twiceThreeFree false then 0 else 1) +
        (if 18 ∈ twiceThreeFree true then 0 else 1) = 0 := by decide
    rw [hcap,Nat.zero_mul,Nat.add_zero,show Nat.totient 18 = 6 by decide]
    omega

theorem fixed_pair_twice_three_power_gap_board_bound {n u v k : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hgap : v-u = 2*3^k) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A) : S.card ≤ U.card-2 := by
  refine fixed_pair_from_sided_run_reserve_capacity (free := twiceThreeFree)
    hF hSF huv hu hv hU hpair hNA (fun side _ hb _ hc => twiceThreeFree_chain side hb hc) ?_
  intro b hb hpos
  rw [hgap] at hb
  obtain ⟨a,c,ha,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hc
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl
  · rw [one_mul] at hpos ⊢
    by_cases hi : 2 ≤ i
    · exact sided_capacity_of_good (three_pow_good hi)
    · have he : i = 0 ∨ i = 1 := by omega
      rcases he with rfl | rfl
      · simp at hpos
      · exact twice_three_small_capacity (Or.inr (Or.inl rfl))
  · by_cases hi : 3 ≤ i
    · exact sided_capacity_of_good (twice_three_good hi)
    · have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases he with rfl | rfl | rfl <;> apply twice_three_small_capacity <;> decide

private theorem two_pow_good {i : ℕ} (hi : 4 ≤ i) : GoodCapacity (2^i) := by
  have hp : 0 < i := by omega
  rw [GoodCapacity,divisors_pow_card Nat.prime_two,prime_load_pow Nat.prime_two hp,
    Nat.add_sub_cancel,Nat.totient_prime_pow Nat.prime_two hp]
  have hg := linear_le_power_mul (a := 8) (r := 2) (p := 2) (by decide) (by decide) (i-4)
  have he : 2^(i-1)*1 = 2^(i-4)*8 := by
    rw [show i-1 = i-4+3 by omega,pow_add,Nat.mul_one]
    rfl
  change 2*i+0 ≤ 2^(i-1)*1
  rw [he]
  omega

private def mixedFree (p : ℕ) (side : Bool) : Finset ℕ :=
  if side then {2,4,8} else {2,2*p,4*p}

private theorem mixedFree_chain (p : ℕ) (side : Bool) {x y : ℕ}
    (hx : x ∈ mixedFree p side) (hy : y ∈ mixedFree p side) : x ∣ y ∨ y ∣ x := by
  cases side <;>
    simp only [mixedFree,Bool.false_eq_true,if_false,if_true,mem_insert,mem_singleton] at hx hy
  · have h₁ : 2 ∣ 2*p := dvd_mul_right _ _
    have h₂ : 2*p ∣ 4*p := ⟨2,by ring⟩
    have h₃ := h₁.trans h₂
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact Or.inl (dvd_refl _) | exact Or.inl h₁ | exact Or.inr h₁ |
        exact Or.inl h₂ | exact Or.inr h₂ | exact Or.inl h₃ | exact Or.inr h₃
  · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

private def mixedCatalogue (p c : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  if p ∣ c then {⟨p,2⟩} else ∅

private theorem mixedCatalogue_card (p c : ℕ) :
    (mixedCatalogue p c).card = if p ∣ c then 1 else 0 := by
  by_cases h : p ∣ c <;> simp [mixedCatalogue,h]

private theorem prime_dvd_mixed_power {r p a b : ℕ} (hr : r.Prime) (hp : p.Prime)
    (h : r ∣ 2^a*p^b) : r = 2 ∨ r = p := by
  rcases hr.dvd_mul.mp h with hl | hr'
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hl))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hr'))

private def mixedDemand (i j : ℕ) : ℕ := 2*((i+2)*(j+2)-1)+1

private theorem mixedDemand_swap (i j : ℕ) : mixedDemand i j = mixedDemand j i := by
  rw [mixedDemand,mixedDemand,Nat.mul_comm (i+2)]

private theorem mixedDemand_succ (i j : ℕ) : mixedDemand (i+1) j ≤ 2*mixedDemand i j := by
  unfold mixedDemand
  rw [show (i+1+2)*(j+2) = (i+2)*(j+2)+(j+2) by ring]
  have hm : 2*(j+2) ≤ (i+2)*(j+2) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem mixed_capacity_rectangle {p i₀ j₀ i j : ℕ} (hp : 2 ≤ p)
    (hi : i₀ ≤ i) (hj : j₀ ≤ j)
    (hbase : mixedDemand i₀ j₀ ≤ 2^i₀*p^j₀*(p-1)) :
    mixedDemand i j ≤ 2^i*p^j*(p-1) := by
  have hj' : mixedDemand i₀ j ≤ 2^i₀*p^j*(p-1) := by
    induction j, hj using Nat.le_induction with
    | base => exact hbase
    | succ j _ ih =>
      have hstep : mixedDemand i₀ (j+1) ≤ 2*mixedDemand i₀ j := by
        rw [mixedDemand_swap i₀ (j+1),mixedDemand_swap i₀ j]
        exact mixedDemand_succ j i₀
      calc
        _ ≤ 2*mixedDemand i₀ j := hstep
        _ ≤ 2*(2^i₀*p^j*(p-1)) := Nat.mul_le_mul_left _ ih
        _ ≤ p*(2^i₀*p^j*(p-1)) := Nat.mul_le_mul_right _ hp
        _ = _ := by rw [pow_succ]; ac_rfl
  induction i, hi using Nat.le_induction with
  | base => exact hj'
  | succ i _ ih =>
    calc
      _ ≤ 2*mixedDemand i j := mixedDemand_succ i j
      _ ≤ 2*(2^i*p^j*(p-1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl

private theorem mixed_pow_capacity {p i j : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    catalogueRunSlotCapacity (mixedCatalogue p) (mixedFree p) (2^(i+1)*p^(j+1)) ≤
      (2^(i+1)*p^(j+1)).totient := by
  let c := 2^(i+1)*p^(j+1)
  have hcop := (two_coprime_pow (k := j+1) hp h5).pow_left (i+1)
  have hcard : c.divisors.card = (i+2)*(j+2) := by
    dsimp [c]
    rw [hcop.card_divisors_mul,divisors_pow_card Nat.prime_two,divisors_pow_card hp]
  have htot : c.totient = 2^i*p^j*(p-1) := by
    dsimp [c]
    rw [Nat.totient_mul hcop,Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos _),
      Nat.totient_prime_pow hp (Nat.succ_pos _)]
    simp only [Nat.succ_sub_one,show 2-1=1 by decide,Nat.mul_one,Nat.mul_assoc]
  have hmem : p ∣ c := (dvd_pow_self p (Nat.succ_ne_zero _)).trans (dvd_mul_left _ _)
  rw [catalogueRunSlotCapacity_eq,mixedCatalogue_card,if_pos hmem,hcard,htot]
  have hfull (h : mixedDemand i j ≤ 2^i*p^j*(p-1)) :
      1+((if c ∈ mixedFree p false then 0 else 1)+(if c ∈ mixedFree p true then 0 else 1))*
        ((i+2)*(j+2)-1) ≤ 2^i*p^j*(p-1) := by
    unfold mixedDemand at h
    by_cases hl : c ∈ mixedFree p true <;> by_cases hr : c ∈ mixedFree p false <;>
      simp only [hl,hr,if_true,if_false,Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.one_mul] <;> omega
  by_cases hj : 1 ≤ j
  · apply hfull
    apply mixed_capacity_rectangle (i₀ := 0) (j₀ := 1) hp.two_le (Nat.zero_le _) hj
    have hm := Nat.mul_le_mul (show 5 ≤ p by omega) (show 4 ≤ p-1 by omega)
    simp only [mixedDemand,pow_zero,one_mul,pow_one]
    omega
  have hj0 : j = 0 := by omega
  by_cases hi : 2 ≤ i
  · apply hfull
    apply mixed_capacity_rectangle (i₀ := 2) (j₀ := 0) hp.two_le hi (Nat.zero_le _)
    simp only [mixedDemand,pow_zero,Nat.mul_one]
    omega
  have hi01 : i = 0 ∨ i = 1 := by omega
  have hc : c ∈ mixedFree p false := by
    rcases hi01 with rfl | rfl <;> simp [c,hj0,mixedFree,pow_succ]
  rw [if_pos hc,Nat.zero_add]
  have hterm : (if c ∈ mixedFree p true then 0 else 1)*((i+2)*(j+2)-1) ≤
      (i+2)*(j+2)-1 := by
    by_cases hl : c ∈ mixedFree p true <;> simp [hl]
  refine (Nat.add_le_add_left hterm 1).trans ?_
  subst j
  rcases hi01 with rfl | rfl
  · norm_num; omega
  · norm_num; omega

private theorem pure_two_capacity {p i : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hi : 0 < i) :
    catalogueRunSlotCapacity (mixedCatalogue p) (mixedFree p) (2^i) ≤ (2^i : ℕ).totient := by
  have hn : ¬ p ∣ 2^i := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    omega
  rw [catalogueRunSlotCapacity_eq,mixedCatalogue_card,if_neg hn,
    divisors_pow_card Nat.prime_two,Nat.add_sub_cancel,Nat.zero_add]
  by_cases hb : 4 ≤ i
  · have hg := two_pow_good hb
    rw [GoodCapacity,divisors_pow_card Nat.prime_two,Nat.add_sub_cancel] at hg
    by_cases hl : 2^i ∈ mixedFree p true <;> by_cases hr : 2^i ∈ mixedFree p false <;>
      simp only [hl,hr,if_true,if_false,Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.one_mul] <;> omega
  have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hmem : 2^i ∈ mixedFree p true := by
    simp only [mixedFree,if_true]
    rcases hcases with rfl | rfl | rfl <;> decide
  rw [if_pos hmem,Nat.add_zero,Nat.totient_prime_pow Nat.prime_two hi]
  have hle : (if 2^i ∈ mixedFree p false then 0 else 1)*i ≤ i := by
    by_cases hr : 2^i ∈ mixedFree p false <;> simp [hr]
  refine hle.trans ?_
  rcases hcases with rfl | rfl | rfl <;> decide

private theorem pure_odd_capacity {p j : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hj : 0 < j) :
    catalogueRunSlotCapacity (mixedCatalogue p) (mixedFree p) (p^j) ≤ (p^j).totient := by
  have hg := prime_pow_good hp h5 hj
  rw [GoodCapacity,divisors_pow_card hp,Nat.add_sub_cancel,prime_load_pow hp hj] at hg
  rw [catalogueRunSlotCapacity_eq,mixedCatalogue_card,if_pos (dvd_pow_self p hj.ne'),
    divisors_pow_card hp,Nat.add_sub_cancel]
  by_cases hl : p^j ∈ mixedFree p true <;> by_cases hr : p^j ∈ mixedFree p false <;>
    simp only [hl,hr,if_true,if_false,Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.one_mul] <;> omega

theorem fixed_pair_two_and_odd_prime_powers_gap_board_bound {n u v a b p : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hp : p.Prime) (h5 : 5 ≤ p) (hgap : v-u = 2^a*p^b)
    (hu : u ∈ U) (hv : v ∈ U) (hU : ∀ A ∈ S, A ⊆ U)
    (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card-2 := by
  refine fixed_pair_from_catalogue_run_reserve_capacity (catalogue := mixedCatalogue p)
    (free := mixedFree p) hF hSF huv hu hv hU hpair hNA
    (fun side _ hx _ hy => mixedFree_chain p side hx hy) ?_ ?_
  · intro d r q hd hr hq hlt hrd hqd _
    have hrm := hrd.trans hd
    have hqm := hqd.trans (Nat.div_dvd_of_dvd hd)
    rw [hgap] at hrm hqm
    have he : r = 2 ∧ q = p := by
      rcases prime_dvd_mixed_power hr hp hrm with h | h <;>
        rcases prime_dvd_mixed_power hq hp hqm with h' | h' <;> omega
    obtain ⟨rfl,rfl⟩ := he
    simp [mixedCatalogue,hqd]
  · intro c hc hpos
    rw [hgap] at hc
    obtain ⟨l,r,hl,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hc
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hr
    cases i with
    | zero =>
      simp only [pow_zero,one_mul] at hpos ⊢
      have hj : 0 < j := by
        by_contra! hj
        have he : j = 0 := by omega
        simp [he] at hpos
      exact pure_odd_capacity hp h5 hj
    | succ i =>
      cases j with
      | zero => simpa only [pow_zero,Nat.mul_one] using pure_two_capacity hp h5 (Nat.succ_pos i)
      | succ j => exact mixed_pow_capacity hp h5

theorem fixed_pair_two_and_large_prime_powers_gap_board_bound {n u v a b p : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hp : p.Prime) (h : 13 ≤ p) (hgap : v-u = 2^a*p^b)
    (hu : u ∈ U) (hv : v ∈ U) (hU : ∀ A ∈ S, A ⊆ U)
    (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card-2 :=
  fixed_pair_two_and_odd_prime_powers_gap_board_bound hF hSF huv hp (by omega) hgap hu hv hU hpair hNA

private theorem prime_load_dvd_twelve {a : ℕ} (ha : a ∣ 12) : primeLoad a ≤ 1 := by
  have hsub : a.primeFactors ⊆ ({2,3} : Finset ℕ) := by
    intro r hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have hrd := hd.trans ha
    rw [show 12=2^2*3 by decide] at hrd
    rcases hp.dvd_mul.mp hrd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      simp [he]
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      simp [he]
  unfold primeLoad
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans ?_
  rw [sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)),sum_singleton]

private theorem twelve_large_prime_mixed_good {a p j : ℕ}
    (ha : a ∣ 12) (hp : p.Prime) (h47 : 47 ≤ p) (hj : 0 < j) :
    GoodCapacity (a*p^j) := by
  have hale := Nat.le_of_dvd (by decide : 0 < 12) ha
  have hapos := Nat.pos_of_dvd_of_pos ha (by decide)
  have hcop : a.Coprime (p^j) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd hapos hd
    omega
  have ht : a.divisors.card ≤ 6 := by
    have hd : a ∈ (12 : ℕ).divisors := Nat.mem_divisors.mpr ⟨ha,by decide⟩
    exact (show ∀ b ∈ (12 : ℕ).divisors, b.divisors.card ≤ 6 by decide) a hd
  have hl := prime_load_dvd_twelve ha
  have hφa : 1 ≤ a.totient := Nat.totient_pos.mpr hapos
  have hφ := Nat.mul_le_mul_right (p^(j-1)*(p-1)) hφa
  have hmul := Nat.mul_le_mul_right (j+1) ht
  have hlin := linear_le_power_mul (a := p-1) (r := 12) (p := p)
    (by omega) hp.two_le (j-1)
  rw [GoodCapacity,hcop.card_divisors_mul,divisors_pow_card hp,
    prime_load_mul hcop hapos.ne' (pow_ne_zero _ hp.ne_zero),Nat.totient_mul hcop,
    Nat.totient_prime_pow hp hj,prime_load_pow hp hj]
  omega

/-- A family with extra quotients beyond the twelve-site catalogue. -/
theorem fixed_pair_twelve_times_large_prime_power_board_bound {n u v p k : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hp : p.Prime) (h47 : 47 ≤ p) (hgap : v-u = 12*p^k)
    (hu : u ∈ U) (hv : v ∈ U) (hU : ∀ A ∈ S, A ⊆ U)
    (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hNA : ∀ A ∈ S, ¬NonemptyAP A) :
    S.card ≤ U.card-2 := by
  apply fixed_pair_gap_multiple_twelve_with_paid_quotients hF hSF huv hgap hu hv hU hpair hNA
  intro d hd hb hnd
  have hdiv := Nat.div_dvd_of_dvd hd
  rw [hgap] at hdiv
  obtain ⟨a,r,ha,hr,he⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hr
  have hj : 0 < j := by
    by_contra! hn
    have he0 : j = 0 := by omega
    simp only [he0,pow_zero,Nat.mul_one] at he
    obtain ⟨l,hl⟩ := ha
    have ha' : 0 < a := Nat.pos_of_dvd_of_pos ⟨l,hl⟩ (by decide)
    have hcancel := Nat.div_mul_cancel hd
    rw [hgap,he,hl] at hcancel
    have he' : d = l*p^k := by
      apply (Nat.mul_left_inj ha'.ne').mp
      calc
        d*a = (a*l)*p^k := by simpa only [Nat.mul_comm d a] using hcancel
        _ = (l*p^k)*a := by ac_rfl
    apply hnd
    rw [he']
    exact dvd_mul_left (p^k) l
  rw [hgap,he]
  exact sided_capacity_of_good (twelve_large_prime_mixed_good ha hp h47 hj)

#print axioms fixed_pair_twelve_times_large_prime_power_board_bound
#print axioms fixed_pair_two_and_odd_prime_powers_gap_board_bound
#print axioms fixed_pair_twice_three_power_gap_board_bound
#print axioms fixed_pair_odd_gap_board_bound
#print axioms fixed_pair_twice_large_prime_power_gap_board_bound

end Erdos272.Nonstarred.Cutoff820
