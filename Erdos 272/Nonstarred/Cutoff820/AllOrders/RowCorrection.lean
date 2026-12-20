import Nonstarred.Cutoff820.AllOrders.FiberAssembly
import Nonstarred.Cutoff820.AllOrders.ScaledDivisors

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Contact
open Finset
open scoped Classical

/-- A common support for the four correction regimes, including all
columns from 2 through 7. The list need not be minimal. -/
def indices : List ℕ :=
  [3,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,
   30,31,33,35,36,37,39,41,42,45,51,55,57,60,63,65,66,69,70,75,78,84,90,105]

def critical (b : ℕ) : Bool :=
  let w := Scaled.data 10 b
  let units := if 2 ∣ b then 2*(w.1-1) else 5+w.1
  decide (7*units ≤ w.2) || decide (b ∈ indices)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000 in
theorem finite_test : every critical 2 419 = true := by decide +kernel

variable {b m j N : ℕ}

theorem few_factors (hm : 1 ≤ m) (hu : m < 14400) : m.primeFactors.card ≤ 5 := by
  by_contra! h
  have e := (Scaled.floor_mono (show 6 ≤ m.primeFactors.card by omega)).trans
    (Scaled.factor_size hm).1
  rw [show Scaled.floorProd 6 = 20790 by decide] at e
  omega

def units (b : ℕ) :=
  if 2 ∣ b then 2*(b.primeFactors.card-1) else 5+b.primeFactors.card

theorem phi (hb : 2 ≤ b) (hc : b.primeFactors.card ≤ 5) (hi : b ∉ indices) :
    7*units b ≤ b.totient := by
  by_cases h : b ≤ 420
  · have ht := every_sound finite_test hb (by omega)
    simp only [critical,Bool.or_eq_true,decide_eq_true_eq,
      Scaled.data_eq 10 b (by omega) (by norm_num; omega) (by omega)] at ht
    exact ht.resolve_right hi
  have := (Scaled.factor_size (show 0 < b by omega)).2.trans
    (Nat.mul_le_mul_right _ (show b.primeFactors.card+1 ≤ 6 by omega))
  unfold units
  split <;> omega

theorem rank_cap (hm : 1 ≤ m) (hu : m < 14400) (hd : b ∣ m) :
    (m.primeFactors.filter fun p => p < b.minFac).card +
      2*(b.primeFactors.erase m.minFac).card ≤ units b := by
  let R := m.primeFactors.filter fun p => p < b.minFac
  have hr : Disjoint R b.primeFactors := by
    apply disjoint_left.mpr
    intro p hp h
    exact not_le_of_gt (mem_filter.mp hp).2
      (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors h).two_le
        (Nat.dvd_of_mem_primeFactors h))
  have ht : R.card + b.primeFactors.card ≤ 5 := by
    rw [← card_union_of_disjoint hr]
    exact (card_le_card (union_subset (filter_subset _ _)
      (Nat.primeFactors_mono hd (by omega)))).trans (few_factors hm hu)
  change R.card + _ ≤ _
  unfold units
  split
  next he =>
    have hz : b ≠ 0 := by rintro rfl; simp at hd; omega
    have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hz⟩
    have heq : R = ∅ := by
      ext p
      simp only [Finset.not_mem_empty,iff_false]
      intro hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      rw [(Nat.minFac_eq_two_iff b).mpr he] at hl
      exact not_lt.mpr (Nat.prime_of_mem_primeFactors hp).two_le hl
    rw [heq,card_empty,(Nat.minFac_eq_two_iff m).mpr (he.trans hd),card_erase_of_mem h2]
    omega
  have := card_le_card (erase_subset m.minFac b.primeFactors)
  omega

noncomputable def term (v : Option ℕ) (j m b : ℕ) :=
  let R := (m.primeFactors.filter fun p => p < b.minFac).card
  let S := b.primeFactors.erase m.minFac
  let tail := match v with
    | none => 2*j*S.card
    | some n => ∑ p ∈ S, min (2*j) ((n-m)*(b/p)/m)
  (j*R + tail) - (b.totient + if fullFactor m b then j else 0)

theorem vanishes (v : Option ℕ) (hm : 1 ≤ m) (hu : m < 14400) (hj : j ≤ 7)
    (hb : 2 ≤ b) (hd : b ∣ m) (hi : b ∉ indices) : term v j m b = 0 := by
  have hc := (card_le_card (Nat.primeFactors_mono hd (show m ≠ 0 by omega))).trans
    (few_factors hm hu)
  have hh := (Nat.mul_le_mul hj (rank_cap hm hu hd)).trans (phi hb hc hi)
  rw [mul_add,← mul_assoc,mul_comm j 2] at hh
  cases v with
  | none =>
    simp only [term]
    exact Nat.sub_eq_zero_of_le (hh.trans (Nat.le_add_right _ _))
  | some n =>
    have le : (∑ p ∈ b.primeFactors.erase m.minFac, min (2*j) ((n-m)*(b/p)/m)) ≤
        2*j*(b.primeFactors.erase m.minFac).card := by
      apply le_trans (sum_le_sum (fun _ _ => min_le_left _ _))
      simp [mul_comm]
    simp only [term]
    exact Nat.sub_eq_zero_of_le ((Nat.add_le_add_left le _).trans
      (hh.trans (Nat.le_add_right _ _)))

noncomputable def shortSum (v : Option ℕ) (j m : ℕ) :=
  ∑ b ∈ ((Icc 2 m).filter fun b => b ∣ m).filter (fun b => b ∈ indices), term v j m b

theorem support (v : Option ℕ) (hm : 1 ≤ m) (hu : m < 14400) (hj : j ≤ 7) :
    shortSum v j m = ∑ b ∈ (Icc 2 m).filter (fun b => b ∣ m), term v j m b := by
  refine sum_subset (filter_subset _ _) ?_
  intro b hb hi
  obtain ⟨hle,hd⟩ := mem_filter.mp hb
  exact vanishes v hm hu hj (mem_Icc.mp hle).1 hd
    (fun h => hi (mem_filter.mpr ⟨hb,h⟩))

def regime (N : ℕ) : Option ℕ :=
  if N ≤ 840 then some 839 else if N ≤ 999 then some 998 else
    if N ≤ 1499 then some 1498 else none

theorem correction_eq (N : ℕ) (hm : 1 ≤ m) (hu : m < 14400) (hj : j ≤ 7) :
    fiberCorrection N j m = shortSum (regime N) j m := by
  rw [support _ hm hu hj]
  unfold fiberCorrection regime
  split_ifs <;> rfl


noncomputable def excess (N j v : ℕ) :=
  ∑ m ∈ Ico 1 N, (shortSum (regime N) j m-v)*(if 2*m < N then 2 else 1)

theorem gap_eq (hN : N ≤ 14399) (hj : j ≤ 7) (t v : ℕ) :
    gapPrice N (fiberCorrection N j) t v = t*v + excess N j v := by
  rw [gap_price_eval,excess]
  congr 1
  apply sum_congr rfl
  intro m hm
  obtain ⟨hl,hu⟩ := mem_Ico.mp hm
  rw [correction_eq N hl (by omega) hj]

theorem padded_eq (q : Box) (f : ℕ → ℕ) :
    padded q.l q.A q.B (q.A-1) f =
      firstWeight q + f q.B + (q.A-1)*f (q.A-1) := by
  rw [first_eq]
  simp only [padded,add_zero,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  omega

theorem weight_ok {q : Box} {t : Table} {u v : ℕ} (hN : q.N ≤ 14399)
    (hl : 2 ≤ j) (hj : j ≤ 7) (he : q.A-1 = q.B → u = v)
    (hw : firstWeight q + (q.B*u + excess q.N j u) +
      (q.A-1)*((q.A-1)*v + excess q.N j v) ≤ t.weights j) :
    WeightOK q t j := by
  rw [WeightOK,if_neg (by omega : j ≠ 1)]
  refine ⟨fun k => if k = q.B then u else v,?_⟩
  have hv : (if q.A-1 = q.B then u else v) = v := by
    split
    · exact he (by assumption)
    rfl
  rw [padded_eq]
  simp only [if_true,hv,gap_eq hN hj]
  exact hw

#print axioms gap_eq
#print axioms padded_eq
#print axioms weight_ok

#print axioms finite_test
#print axioms few_factors
#print axioms phi
#print axioms rank_cap
#print axioms vanishes
#print axioms support
#print axioms correction_eq
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Contact
