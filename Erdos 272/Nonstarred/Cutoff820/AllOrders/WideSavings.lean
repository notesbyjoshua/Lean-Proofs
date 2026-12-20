import Nonstarred.Cutoff820.AllOrders.WideFormula
import Nonstarred.Cutoff820.AllOrders.WidePlan
import Nonstarred.Cutoff820.AllOrders.FiniteFormula

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Wide
open Finset

variable {n v a N gain : ℕ}

theorem base_eq (hn : 1000 ≤ n) (hu : n ≤ 14399) : base n = nonunit n 4 := by
  obtain ⟨ht,hq⟩ := pivot_ok (n-1) (by omega)
  rw [test_sound base_checked hn (by omega),compute_eq ht hq,Nat.sub_add_cancel (by omega)]

/-- The saving on a line counts only lengths from 4 through a-1.
Their individual placement counts are nondecreasing in the line length. -/
theorem line_loss (ha : 4 ≤ a) (n : ℕ) :
    value n a + (∑ i ∈ Ico 4 a, min i (n+1-i)) = value n 4 := by
  have eq (i) (hi : 1 ≤ i) : value n i = lengthStock n i := (stock_eval n i hi).symm
  rw [eq a (by omega),eq 4 (by decide)]
  induction a,ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have he : lengthStock n a = min a (n+1-a)+lengthStock n (a+1) := by
      by_cases h : a ≤ n
      · have hs : Icc a n = insert a (Icc (a+1) n) := by
          ext i
          simp only [mem_insert,mem_Icc]
          omega
        rw [lengthStock,hs,sum_insert (by simp),lengthStock]
      rw [lengthStock,lengthStock,Icc_eq_empty_of_lt (by omega : n < a),
        Icc_eq_empty_of_lt (by omega : n < a+1),sum_empty]
      omega
    rw [sum_Ico_succ_top ha]
    omega

theorem extend_stock (ha : 4 ≤ a) (hn : n ≤ N) : nonunit n a =
    ∑ d ∈ Icc 2 N, value ((n-1)/d+1) a := by
  rw [nonunit_eq]
  apply sum_subset
  · intro d hd
    obtain ⟨hd,he⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨hd,he.trans ((Nat.div_le_self _ _).trans (by omega))⟩
  intro d hd h
  have hd' := (mem_Icc.mp hd).1
  have hh : (n-1)/(a-1) < d := lt_of_not_ge fun e => h (mem_Icc.mpr ⟨hd',e⟩)
  have he : (n-1)/d < a-1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d),mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < a-1)).mp hh
  unfold value
  rw [show (n-1)/d+1+1-a=0 by omega]
  simp [tri]

theorem saving_mono (ha : 4 ≤ a) (hv : v ≤ n) :
    nonunit n a + nonunit v 4 ≤ nonunit n 4 + nonunit v a := by
  rw [extend_stock ha (le_refl n),extend_stock (by decide : 4 ≤ 4) hv,
    extend_stock (by decide : 4 ≤ 4) (le_refl n),extend_stock ha hv,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro d _
  have hm : (v-1)/d ≤ (n-1)/d := Nat.div_le_div_right (Nat.sub_le_sub_right hv 1)
  have hs : (∑ i ∈ Ico 4 a, min i ((v-1)/d+1+1-i)) ≤
      ∑ i ∈ Ico 4 a, min i ((n-1)/d+1+1-i) := by
    apply sum_le_sum
    intro i _
    omega
  have := line_loss ha ((v-1)/d+1)
  have := line_loss ha ((n-1)/d+1)
  omega

theorem gain_sound (ha : 4 ≤ a) (hl : 1000 ≤ v) (hv : v ≤ n) (hu : n ≤ 14399)
    (hg : gainOK a v gain) :
    min (nonunit n 4) (nonunit n a + penalty a) ≤ base n-gain := by
  rw [base_eq (hl.trans hv) hu]
  rw [gainOK,Bool.or_eq_true] at hg
  rcases hg with hg|hg
  · rw [Nat.eq_of_beq_eq_true hg,Nat.sub_zero]
    exact min_le_left _ _
  have hh := Nat.le_of_ble_eq_true hg
  rw [simple_stock,base_eq hl (hv.trans hu)] at hh
  have := saving_mono ha hv
  omega

theorem Plan.sound {p : Plan} (h : p.check) (hl : p.l ≤ n) (hu : n ≤ p.N) :
    p.H*n^2 ≤ 1000000000*(n*(n-1)/2-min (nonunit n 4) (nonunit n p.a + penalty p.a)) := by
  simp only [Plan.check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl',hu'⟩,ha⟩,hr⟩ := h
  obtain ⟨v,j,h₁,h₂,hg,hp⟩ := scan_sound hr hl hu
  have hh := gain_sound (Nat.le_of_ble_eq_true ha) ((Nat.le_of_ble_eq_true hl').trans h₁)
    h₂ (hu.trans (Nat.le_of_ble_eq_true hu')) hg
  exact hp.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hh _))

#print axioms base_eq
#print axioms line_loss
#print axioms extend_stock
#print axioms saving_mono
#print axioms gain_sound
#print axioms Plan.sound
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Wide
