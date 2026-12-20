import Nonstarred.Cutoff820.AllOrders.ScaledFactors
import Nonstarred.Cutoff820.AllOrders.WeightedContacts

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
open Finset

def floorProd : ℕ → ℕ
  | 0 => 1
  | k+1 => max 2 (2*k+1)*floorProd k

theorem floor_mono : Monotone floorProd := by
  apply monotone_nat_of_le_succ
  intro i
  rw [floorProd]
  exact Nat.le_mul_of_pos_left _ (by omega)

private theorem rank {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ S, q.Prime) (hm : ∀ q ∈ S, q < p) :
    max 2 (2*S.card+1) ≤ p := by
  have aux (q) (hq : q ∈ S) : 2 ≤ q ∧ (q = 2 ∨ q%2 = 1) ∧ q < p :=
    ⟨(hs q hq).two_le,(hs q hq).eq_two_or_odd,hm q hq⟩
  have hh : S.card ≤ (p-1)/2 := by
    rw [← card_range ((p-1)/2)]
    apply card_le_card_of_injOn (fun q => (q-1)/2)
    · intro q hq
      have := aux q hq
      have := hp.eq_two_or_odd
      exact mem_range.mpr (by omega)
    · intro x hx y hy he
      change (x-1)/2 = (y-1)/2 at he
      have := aux x hx
      have := aux y hy
      omega
  have := hp.two_le
  omega

theorem products (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    floorProd S.card ≤ ∏ p ∈ S, p ∧
    (∏ p ∈ S, p) ≤ (S.card+1)*∏ p ∈ S, (p-1) := by
  induction S using Finset.induction_on_max with
  | h0 => simp [floorProd]
  | step p S hm ih =>
    have he : p ∉ S := fun e => lt_irrefl _ (hm p e)
    have ht : ∀ q ∈ S, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hp := rank (hs p (mem_insert_self _ _)) ht hm
    obtain ⟨lo,hi⟩ := ih ht
    rw [card_insert_of_not_mem he,prod_insert he,prod_insert he,floorProd]
    refine ⟨Nat.mul_le_mul hp lo,(Nat.mul_le_mul_left p hi).trans ?_⟩
    rw [← mul_assoc,← mul_assoc]
    apply Nat.mul_le_mul_right
    have h : S.card+2 ≤ p := by omega
    nlinarith only [h,congrArg (fun t => (S.card+2)*t) (show p-1+1=p by omega)]

theorem factor_size {m : ℕ} (hm : 0 < m) :
    floorProd m.primeFactors.card ≤ m ∧ m ≤ (m.primeFactors.card+1)*m.totient := by
  obtain ⟨lo,hi⟩ := products m.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  refine ⟨lo.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)),?_⟩
  have hp : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
    prod_pos fun p h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← Nat.totient_mul_prod_primeFactors, mul_assoc (m.primeFactors.card+1),
    mul_left_comm (m.primeFactors.card+1)]
  exact Nat.mul_le_mul_left _ hi

theorem correction_cap {g t : ℕ} (hg : 0 < g) (ht : g.primeFactors.card ≤ t)
    (hu : t ≤ 7) : bridgeCorrection 5 g ≤ subtotal t 559 := by
  let R := fun m : ℕ => g.primeFactors.filter fun p => p < m.minFac
  let f := fun m : ℕ => 5*((R m).card+2*(m.primeFactors.erase g.minFac).card)-m.totient
  let D := (Icc 2 g).filter fun m => m ∣ g
  have ranks (m) (hm : m ∈ D) : (R m).card + m.primeFactors.card ≤ t := by
    have hd : Disjoint (R m) m.primeFactors := by
      apply disjoint_left.mpr
      intro p hp h
      exact not_le_of_gt (mem_filter.mp hp).2
        (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors h).two_le
          (Nat.dvd_of_mem_primeFactors h))
    rw [← card_union_of_disjoint hd]
    exact (card_le_card (union_subset (filter_subset _ _)
      (Nat.primeFactors_mono (mem_filter.mp hm).2 hg.ne'))).trans ht
  let T := D.filter fun m => m ≤ 560
  have sub : T ⊆ Icc 2 (559+1) := by
    intro m hm
    obtain ⟨hd,h⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,h⟩
  have eq : (∑ m ∈ T, f m) = ∑ m ∈ D, f m := by
    refine sum_subset (filter_subset _ _) ?_
    intro m hm hnot
    have hl : 560 < m := lt_of_not_ge fun e => hnot (mem_filter.mpr ⟨hm,e⟩)
    have h := ranks m hm
    have hh := (factor_size (by omega : 0 < m)).2.trans
      (Nat.mul_le_mul_right _ (by omega : m.primeFactors.card+1 ≤ 8))
    have he := card_le_card (erase_subset g.minFac m.primeFactors)
    unfold f
    omega
  change (∑ m ∈ D, f m) ≤ _
  rw [← eq,subtotal_eq]
  refine le_trans (b := ∑ m ∈ T, major t m) (sum_le_sum ?_) (sum_le_sum_of_subset sub)
  intro m hm
  obtain ⟨hl,hh⟩ := mem_Icc.mp (sub hm)
  have hd := (mem_filter.mp hm).1
  have h := ranks m hd
  unfold major f
  rw [data_eq 10 m (by omega) (by norm_num; omega) (by omega)]
  dsimp only
  split
  · next e =>
    have hg2 := (Nat.minFac_eq_two_iff g).mpr (e.trans (mem_filter.mp hd).2)
    have hm2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,e,show m ≠ 0 by omega⟩
    rw [hg2,card_erase_of_mem hm2]
    have := card_pos.mpr ⟨2,hm2⟩
    omega
  have := card_le_card (erase_subset g.minFac m.primeFactors)
  omega

theorem corrections {n g : ℕ} (hn : 14400 ≤ n) (hu : n < 1220000) (hg : g ∈ Ico 1 n) :
    20*bridgeCorrection 5 g ≤ n := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hg
  have h := (factor_size h₁).1
  obtain ⟨a,b,c⟩ := totals
  by_cases h₅ : g.primeFactors.card ≤ 5
  · have := correction_cap h₁ h₅ (by decide)
    omega
  have e := (floor_mono (by omega : 6 ≤ g.primeFactors.card)).trans h
  rw [show floorProd 6 = 20790 by decide] at e
  by_cases h₆ : g.primeFactors.card ≤ 6
  · have := correction_cap h₁ h₆ (by decide)
    omega
  have f := (floor_mono (by omega : 7 ≤ g.primeFactors.card)).trans h
  rw [show floorProd 7 = 270270 by decide] at f
  by_cases h₇ : g.primeFactors.card ≤ 7
  · have := correction_cap h₁ h₇ (by decide)
    omega
  have v := (floor_mono (by omega : 8 ≤ g.primeFactors.card)).trans h
  rw [show floorProd 8 = 4054050 by decide] at v
  omega

#print axioms products
#print axioms factor_size
#print axioms correction_cap
#print axioms corrections
end Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
