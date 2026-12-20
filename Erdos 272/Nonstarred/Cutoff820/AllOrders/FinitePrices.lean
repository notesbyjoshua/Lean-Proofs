import Nonstarred.Cutoff820.AllOrders.FiniteData
import Nonstarred.Cutoff820.AllOrders.ScaledRank
import Nonstarred.Cutoff820.AllOrders.LowCount

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Fees
open Finset
open scoped Classical

variable {a k n i j b : ℕ}

theorem check_spec {f : ℕ → Bool} (h : checkTo f n = true) (hi : 1 ≤ i) (hn : i ≤ n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkTo,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hn with rfl|hl
    · exact h.2
    exact ih h.1 (by omega)

private theorem sum_spec (f g : ℕ → ℕ) (n d : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ n → f i = g (i+d)) :
    sumTo f n = ∑ i ∈ Ico (d+1) (n+d+1), g i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo,ih (fun i hi hn => h i hi (by omega)),h _ (by omega) le_rfl,
      show n+1+d = n+d+1 by omega,sum_Ico_succ_top (by omega : d+1 ≤ n+d+1)]

private theorem peak_le {f : ℕ → ℕ} (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ b) : peak f n ≤ b := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak]
    exact max_le (ih (fun i hi hn => h i hi (by omega))) (h _ (by omega) le_rfl)

private theorem le_peak (f : ℕ → ℕ) (hi : 1 ≤ i) (hn : i ≤ n) : f i ≤ peak f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    rcases eq_or_lt_of_le hn with rfl|hl
    · exact le_max_right _ _
    exact (ih (by omega)).trans (le_max_left _ _)

theorem run_eq (hk : 2 ≤ k) (hu : k ≤ 200) : run k = runValue k := by
  unfold run runValue
  rw [sum_spec _ (fun b => (k-b)*b.totient) _ 1,show k-2+1+1=k by omega]
  intro i hi he
  have hd := Scaled.data_eq 10 (i+1) (by omega) (by norm_num; omega) (by omega)
  simp only [hd]

theorem unit_eq (hk : 2 ≤ k) (hu : k ≤ 200) : unitPrice k = sieveUnit k := by
  have hs : sievePrimes k = (Ico 2 k).filter Nat.Prime := by
    ext p
    simp only [sievePrimes,mem_filter,mem_range,mem_Ico]
    exact ⟨fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  unfold unitPrice sieveUnit sieveLoss
  rw [hs,sum_filter,Nat.choose_two_right,
    sum_spec _ (fun p => if p.Prime then ((k+p-1)/p).choose 2 else 0) _ 1,
    show k-2+1+1=k by omega]
  · rfl
  intro i hi he
  obtain ⟨hp,hd⟩ := Scaled.trial_spec (m := i+1) (by omega) (by omega)
  have eq : Scaled.trial (i+1) = i+1 ↔ (i+1).Prime := by
    constructor
    · intro e
      rwa [e] at hp
    · intro h
      exact (Nat.dvd_prime h).mp hd |>.resolve_left hp.ne_one
  simp only [eq,Nat.choose_two_right,pairs]

theorem triples_eq (a : ℕ) : triples a = a.choose 3 := by
  have := choose3_eq a
  unfold triples
  omega

theorem ordinary_le (hk : 2 ≤ k) (hu : k ≤ 200) : ordinary a k ≤ fullRowPrice a k := by
  rw [ordinary,unit_eq hk hu,run_eq hk hu,triples_eq]
  exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))

theorem fee_ge (hk : 2 ≤ k) (hu : k ≤ 200) (a h : ℕ) : rankFee a k h ≤ fee a k h := by
  apply Finset.sup_le_iff.mpr
  intro u he
  obtain ⟨hl,hr⟩ := mem_Icc.mp he
  unfold fee
  refine le_trans ?_ (le_peak _ (by omega : 1 ≤ u-2) (by omega : u-2 ≤ k-2))
  simp only [show u-2+2=u by omega,show u-2-1=u-3 by omega,run_eq hk hu,
    run_eq (by omega : 2 ≤ u) (by omega),den,weightDen,runWeight]
  exact le_rfl

theorem extra_le (ha : 1 ≤ a) (hk : 2 ≤ k) (hu : k ≤ 200) :
    extra a k ≤ fullRowPrice a k := by
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  apply peak_le
  intro i hi hn
  refine le_trans ?_ (le_sup (f := fun h =>
    if 0 < weightDen a k h then weightedRank a k h (rankFee a k h) else 0)
    (mem_Icc.mpr (by omega : 2 ≤ i+1 ∧ i+1 ≤ min 9 a)))
  have he : sumTo (fun j => (i+1-j)*(a-j)) (a-1) = edgeBudget a (i+1) := by
    rw [sum_spec (fun j => (i+1-j)*(a-j)) (fun j => (i+1-j)*(a-j)) (a-1) 0 (fun _ _ _ => rfl),edgeBudget,
      show a-1+0+1=a by omega]
  simp only [weighted,triples_eq,run_eq hk hu,he,show den a k (i+1) = weightDen a k (i+1) from rfl]
  split
  · apply Nat.sub_le_sub_left
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (fee_ge hk hu a (i+1))) _)
  · exact le_rfl

theorem row_checked (ha : 7 ≤ a) (hu : a < 200) : checkRow a = true := by
  by_cases e₁ : a ≤ 64
  · simpa only [show a-6+6=a by omega] using
      check_spec rows₁ (by omega : 1 ≤ a-6) (by omega)
  by_cases e₂ : a ≤ 100
  · simpa only [show a-64+64=a by omega] using
      check_spec rows₂ (by omega : 1 ≤ a-64) (by omega)
  by_cases e₃ : a ≤ 135
  · simpa only [show a-100+100=a by omega] using
      check_spec rows₃ (by omega : 1 ≤ a-100) (by omega)
  by_cases e₄ : a ≤ 170
  · simpa only [show a-135+135=a by omega] using
      check_spec rows₄ (by omega : 1 ≤ a-135) (by omega)
  simpa only [show a-170+170=a by omega] using
    check_spec rows₅ (by omega : 1 ≤ a-170) (by omega)

theorem value_spec (ha : 7 ≤ a) (hu : a ≤ 162) (hi : 1 ≤ i) (hj : i ≤ 7) :
    value a i ≤ 7200*min 5 i ∧ value a i ≤ value (a+1) i ∧
    value a i ≤ value a (min 7 (i+1)) := by
  have h : checkOrder a = true := by
    simpa only [show a-6+6=a by omega] using
      check_spec order_checked (by omega : 1 ≤ a-6) (by omega)
  unfold checkOrder at h
  have he := check_spec h hi hj
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

def column (b i : ℕ) := value b (min 7 (max 1 i))

theorem column_mono (hb : 7 ≤ b) (hu : b ≤ 162) : Monotone (column b) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold column
  by_cases h : i = 0 ∨ 7 ≤ i
  · rw [show min 7 (max 1 (i+1)) = min 7 (max 1 i) by omega]
  rw [show min 7 (max 1 i) = i by omega,show max 1 (i+1) = i+1 by omega]
  exact (value_spec hb hu (by omega : 1 ≤ i) (by omega)).2.2

theorem finite_price (hb : 7 ≤ b) (hu : b ≤ 162) (hi : 1 ≤ i) (hj : i ≤ 7)
    (ha : b ≤ a) (hk : 2 ≤ k) (hd : k+i ≤ a) :
    value b i ≤ fullRowPrice a k := by
  by_cases hl : 200 ≤ a
  · have h := Scaled.row_scalar (show 54 ≤ a by omega)
      (show plainRank a k ≤ fullRowPrice a k from (le_max_left _ _).trans (le_max_right _ _))
      (show (a-k)*sieveUnit k ≤ fullRowPrice a k from (le_max_right _ _).trans (le_max_left _ _))
    have ht := Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) (show min 5 i ≤ min 5 (a-k) by omega)
    have hv := (value_spec hb hu hi hj).1
    nlinarith only [h,ht,hv]
  have he : value b i ≤ value (min 162 a) i := by
    have hx (z : ℕ) (hz : b ≤ z) (hz' : z ≤ 162) : value b i ≤ value z i := by
      induction z,hz using Nat.le_induction with
      | base => exact le_rfl
      | succ z hz ih => exact (ih (by omega)).trans ((value_spec (by omega : 7 ≤ z)
          (by omega) hi hj).2.1)
    exact hx _ (by omega) (by omega)
  have hm : value (min 162 a) i ≤ value (min 162 a) (min 7 (a-k)) := by
    have ht := column_mono (by omega : 7 ≤ min 162 a) (by omega) (show i ≤ a-k by omega)
    simpa only [column,max_eq_right hi,max_eq_right (by omega : 1 ≤ a-k),min_eq_right hj] using ht
  have hc := row_checked (by omega : 7 ≤ a) (by omega)
  unfold checkRow at hc
  have ht := check_spec hc (by omega : 1 ≤ k-1) (by omega)
  simp only [show k-1+1=k by omega,checkPair,Bool.or_eq_true,decide_eq_true_eq] at ht
  refine (he.trans hm).trans ?_
  rcases ht with h|h
  · exact h.trans (ordinary_le hk (by omega))
  · exact h.trans (extra_le (by omega) hk (by omega))

theorem table_price (hn : 820 ≤ n) (hb : 7 ≤ b) (hu : b ≤ 162)
    (hi : 1 ≤ i) (hj : i ≤ 7) : column b i ≤ fullTable n b i := by
  rw [column,max_eq_right hi,min_eq_right hj]
  apply le_sup (f := id)
  refine mem_filter.mpr ⟨mem_range.mpr ?_,fun a k ha _ hk hd => finite_price hb hu hi hj ha hk hd⟩
  have ht := (value_spec hb hu hi hj).1
  have h : 36000 ≤ n.choose 3 := by
    apply le_trans _ (Nat.choose_le_choose 3 hn)
    rw [← triples_eq]
    decide
  exact Nat.lt_succ_of_le (ht.trans ((Nat.mul_le_mul_left 7200 (min_le_left 5 i)).trans h))

#print axioms run_eq
#print axioms unit_eq
#print axioms extra_le
#print axioms column_mono
#print axioms finite_price
#print axioms table_price
end Erdos272.Nonstarred.Cutoff820.AllOrders.Fees
