import Nonstarred.Cutoff820.AllOrders.ScaledReduction
import Nonstarred.Cutoff820.AllOrders.ScaledRank
import Nonstarred.Cutoff820.AllOrders.ScaledDivisors

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
open Finset

theorem cubic (t : ℕ) (ht : 8 ≤ t) :
    20*((t+1)*(10*t))*(10*t) ≤ floorProd t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [floorProd]
    apply le_trans _ (Nat.mul_le_mul (by omega : 8 ≤ max 2 (2*t+1)) ih)
    have h := Nat.mul_le_mul (Nat.mul_le_mul (show t+1+1 ≤ 2*(t+1) by omega)
      (show 10*(t+1) ≤ 2*(10*t) by omega)) (show 10*(t+1) ≤ 2*(10*t) by omega)
    nlinarith only [h]

theorem coarse {g : ℕ} (hg : 0 < g) :
    let t := g.primeFactors.card
    bridgeCorrection 5 g ≤ (t+1)*(10*t)*(10*t) := by
  intro t
  let f := fun m : ℕ => 5*((g.primeFactors.filter fun p => p < m.minFac).card +
    2*(m.primeFactors.erase g.minFac).card)-m.totient
  let D := (Icc 2 g).filter fun m => m ∣ g
  let S := D.filter fun m => 0 < f m
  have he : (∑ m ∈ S, f m) = ∑ m ∈ D, f m :=
    sum_subset (filter_subset _ _) fun m hm h =>
      Nat.eq_zero_of_not_pos (fun e => h (mem_filter.mpr ⟨hm,e⟩))
  have bounds (m) (hm : m ∈ S) : m ∈ Icc 1 ((t+1)*(10*t)) ∧ f m ≤ 10*t := by
    obtain ⟨hd,hpos⟩ := mem_filter.mp hm
    obtain ⟨hi,hd⟩ := mem_filter.mp hd
    have h₁ : 1 ≤ m := le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hi).1
    let R := g.primeFactors.filter fun p => p < m.minFac
    have dis : Disjoint R m.primeFactors := by
      refine disjoint_left.mpr fun p hp h => not_le_of_gt (mem_filter.mp hp).2 ?_
      exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors h).two_le
        (Nat.dvd_of_mem_primeFactors h)
    have count : R.card+m.primeFactors.card ≤ t := by
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset (filter_subset _ _) (Nat.primeFactors_mono hd hg.ne'))
    have := card_le_card (erase_subset g.minFac m.primeFactors)
    unfold R at count
    unfold f at hpos ⊢
    exact ⟨mem_Icc.mpr ⟨h₁,(factor_size h₁).2.trans (Nat.mul_le_mul (by omega) (by omega))⟩,
      by omega⟩
  have hcard := card_le_card (show S ⊆ Icc 1 ((t+1)*(10*t)) from fun _ h => (bounds _ h).1)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  have hh := sum_le_sum (s := S) (fun m hm => (bounds m hm).2)
  rw [he,sum_const,smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ hcard)

theorem all_corrections {n : ℕ} (hn : 14400 ≤ n) : Corrections n := by
  intro g hg
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hg
  by_cases he : g < 1219999
  · have h := corrections (n := max 14400 (g+1)) (by omega) (by omega)
      (mem_Ico.mpr (show 1 ≤ g ∧ g < max 14400 (g+1) by omega))
    omega
  by_cases ht : g.primeFactors.card ≤ 7
  · have h := correction_cap h₁ ht (by decide)
    rw [totals.2.2] at h
    omega
  have hs := cubic g.primeFactors.card (by omega)
  have h := (Nat.mul_le_mul_left 20 (coarse h₁)).trans
    (show 20*((g.primeFactors.card+1)*(10*g.primeFactors.card)*(10*g.primeFactors.card)) ≤
      floorProd g.primeFactors.card by simpa only [mul_assoc] using hs)
  exact h.trans ((factor_size h₁).1.trans h₂.le)

#print axioms cubic
#print axioms coarse
#print axioms all_corrections
end Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled

namespace Erdos272.Nonstarred
open Cutoff820.AllOrders

theorem upper_scaled_window (n : ℕ) (hn : 14400 ≤ n) :
    ∀ F : Finset (Finset ℕ), Admissible n F → F.card ≤ n.choose 2+1 := by
  intro F hF
  exact Scaled.upper hn (fun A ha _ => Scaled.row_price A ha)
    (Scaled.all_corrections hn) hF

theorem exact_cutoff_14400 (n : ℕ) (hn : 14400 ≤ n) :
    ExactValue n (n.choose 2 + 1) :=
  ⟨lowerBound n (by omega),upper_scaled_window n hn⟩

#print axioms upper_scaled_window
#print axioms exact_cutoff_14400
end Erdos272.Nonstarred
