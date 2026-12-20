import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

def oddFactors (b : ℕ) := b.primeFactors.erase 2

def codes (b q : ℕ) : Finset ℕ :=
  if b = 3 ∨ b = 6 then range 2 else (range q).erase 4

def labels (b : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  if b = 2 ∨ b = 4 then {⟨2,3⟩} else (oddFactors b).sigma (codes b)

theorem odd_label {b q i : ℕ} (hb : 1 < b) (hq : q.Prime) (ho : 2 < q)
    (hd : q ∣ b) (hi : i < q) (hne : i ≠ 4) (hs : b = 3 ∨ b = 6 → i < 2) :
    (⟨q,i⟩ : Σ _ : ℕ, ℕ) ∈ labels b := by
  have h : ¬ (b = 2 ∨ b = 4) := by
    have := Nat.le_of_dvd (show 0 < b by omega) hd
    rintro (rfl|rfl)
    · omega
    · interval_cases q
      · norm_num at hd
      · exact (by decide : ¬ Nat.Prime 4) hq
  rw [labels,if_neg h]
  refine mem_sigma.mpr ⟨mem_erase.mpr ⟨ne_of_gt ho,Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩⟩,?_⟩
  unfold codes
  split
  · exact mem_range.mpr (hs (by assumption))
  · exact mem_erase.mpr ⟨hne,mem_range.mpr hi⟩

private theorem prod_cap (b : ℕ) (hb : 0 < b) (S : Finset ℕ) (hs : S ⊆ b.primeFactors) :
    ∏ q ∈ S, (q-1) ≤ b.totient := by
  have aux (T : Finset ℕ) (ht : T ⊆ b.primeFactors) :
      ∏ q ∈ T, (q-1) ≤ (∏ q ∈ T, q).totient := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
      rw [prod_insert hq,prod_insert hq]
      have hp := Nat.prime_of_mem_primeFactors (ht (mem_insert_self q T))
      exact (Nat.mul_le_mul_left _ (ih (fun x hx => ht (mem_insert_of_mem hx)))).trans
        (by simpa only [Nat.totient_prime hp] using Nat.totient_super_multiplicative q (∏ t ∈ T,t))
  have hd : (∏ q ∈ S, q) ∣ b :=
    (Finset.prod_dvd_prod_of_subset S b.primeFactors (fun x => x) hs).trans (Nat.prod_primeFactors_dvd b)
  exact (aux S hs).trans (Nat.le_of_dvd (Nat.totient_pos.mpr hb) (Nat.totient_dvd_of_dvd hd))

private theorem big_cap (S : Finset ℕ) (hs : ∀ q ∈ S, 5 ≤ q) :
    (∑ q ∈ S, (q-1)) ≤ ∏ q ∈ S, (q-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [sum_insert hq,prod_insert hq]
    have hq5 := hs q (mem_insert_self q T)
    have hT : ∀ r ∈ T, 5 ≤ r := fun r hr => hs r (mem_insert_of_mem hr)
    by_cases he : T.Nonempty
    · obtain ⟨r,hr⟩ := he
      have h1 : r-1 ≤ ∑ t ∈ T, (t-1) := single_le_sum (f := fun t => t-1) (fun _ _ => Nat.zero_le _) hr
      have h2 := ih hT
      have h3 := hT r hr
      have h4 := Nat.mul_le_mul (show 4 ≤ q-1 by omega)
        (show 4 ≤ ∏ t ∈ T, (t-1) by omega)
      have h5 := Nat.mul_le_mul_left (q-1) (show 2 ≤ ∏ t ∈ T, (t-1) by omega)
      have h6 := Nat.mul_le_mul_right (∏ t ∈ T, (t-1)) (show 2 ≤ q-1 by omega)
      omega
    · simp [not_nonempty_iff_eq_empty.mp he]

theorem labels_cap {b : ℕ} (hb : 1 < b) : (labels b).card ≤ b.totient := by
  by_cases hsmall : b = 2 ∨ b = 4
  · rw [labels,if_pos hsmall,card_singleton]
    exact Nat.totient_pos.mpr (by omega)
  by_cases h36 : b = 3 ∨ b = 6
  · have he : oddFactors b = {3} := by
      ext x
      simp only [oddFactors,mem_erase,Nat.mem_primeFactors,mem_singleton]
      constructor
      · rintro ⟨h2,hp,hd,_⟩
        have := Nat.le_of_dvd (show 0 < b by omega) hd
        have := hp.two_le
        have h6 : x ≤ 6 := by omega
        interval_cases x <;> rcases h36 with rfl|rfl <;> first | omega | exact ((by decide : ¬Nat.Prime 6) hp).elim
      · rintro rfl
        rcases h36 with rfl|rfl <;> decide
    rw [labels,if_neg hsmall,he,card_sigma,sum_singleton,codes,if_pos h36,card_range]
    have := Nat.totient_pos.mpr (show 0 < b by omega)
    have hn : b.totient ≠ 1 := fun h => by have := Nat.totient_eq_one_iff.mp h; omega
    omega
  rw [labels,if_neg (by omega),card_sigma]
  let T := (oddFactors b).erase 3
  have ht (q) (hq : q ∈ T) : 5 ≤ q := by
    obtain ⟨h3,hq⟩ := mem_erase.mp hq
    obtain ⟨h2,hq⟩ := mem_erase.mp hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have := hp.two_le
    have h4 : q ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hp)
    omega
  have he : ∑ q ∈ T, (codes b q).card = ∑ q ∈ T, (q-1) := by
    apply sum_congr rfl
    intro q hq
    rw [codes,if_neg (by omega),card_erase_of_mem (mem_range.mpr (ht q hq)),card_range]
  have hprod := prod_cap b (by omega) (oddFactors b) (erase_subset _ _)
  have hsum := big_cap T ht
  by_cases h3 : 3 ∈ oddFactors b
  · have hh : oddFactors b = insert 3 T := (insert_erase h3).symm
    have hn : 3 ∉ T := not_mem_erase _ _
    rw [hh,prod_insert hn] at hprod
    rw [hh,sum_insert hn,he,show (codes b 3).card = 3 by rw [codes,if_neg (by omega)]; decide]
    by_cases hne : T.Nonempty
    · obtain ⟨r,hr⟩ := hne
      have h1 : r-1 ≤ ∑ t ∈ T, (t-1) := single_le_sum (f := fun t => t-1) (fun _ _ => Nat.zero_le _) hr
      have := ht r hr
      omega
    · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
      obtain ⟨k,hk⟩ := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase h3)
      have hk' : 2 < k := by omega
      have hpos := Nat.totient_pos.mpr (show 0 < k by omega)
      have hne1 : k.totient ≠ 1 := fun h => by have := Nat.totient_eq_one_iff.mp h; omega
      have := Nat.totient_super_multiplicative 3 k
      rw [Nat.totient_prime Nat.prime_three,← hk] at this
      omega
  · have ht' : T = oddFactors b := erase_eq_of_not_mem h3
    rw [← ht',he]
    exact hsum.trans (by rwa [ht'])

#print axioms labels_cap
end Erdos272.Nonstarred.Cutoff820.AllOrders
