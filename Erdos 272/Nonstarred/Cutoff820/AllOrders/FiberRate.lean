import Nonstarred.Cutoff820.AllOrders.FiberGap

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset

def pitchTotal (M a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => pitchTotal M a j + value (M/(j+2)+1) a

def simpleStock (n a : ℕ) := pitchTotal (n-1) a ((n-1)/(a-1)-1)

theorem pitch_total (M a j : ℕ) :
    pitchTotal M a j = ∑ d ∈ Icc 2 (j+1), value (M/d+1) a := by
  induction j with
  | zero => simp [pitchTotal]
  | succ j ih =>
    rw [pitchTotal,ih,← Nat.Ico_succ_right,← Nat.Ico_succ_right,
      sum_Ico_succ_top (by omega : 2 ≤ j+1+1)]

theorem simple_stock (n a : ℕ) : simpleStock n a = nonunit n a := by
  rw [simpleStock,pitch_total,nonunit_eq]
  generalize (n-1)/(a-1) = q
  cases q with
  | zero => simp
  | succ q => rfl

structure Rate where
  a : ℕ
  small : ℕ
  large : ℕ
  floor : ℕ → ℕ

def Rate.cost (r : Rate) (n : ℕ) :=
  simpleStock n r.a + if n ≤ 840 then r.small else r.large

def Rate.run (r : Rate) : ℕ → ℕ → Bool
  | _, 0 => true
  | l, k+1 => Nat.ble (r.floor l*(l*l)) (1000000000*(l*(l-1)/2-r.cost l)) &&
      r.run (l+1) k

theorem Rate.join {r : Rate} {l a b : ℕ} (h : r.run l a) (u : r.run (l+a) b) :
    r.run l (a+b) := by
  induction a generalizing l with
  | zero => rw [Nat.zero_add]; exact u
  | succ a ih =>
    rw [run,Bool.and_eq_true] at h
    rw [Nat.succ_add,run,Bool.and_eq_true]
    exact ⟨h.1,ih h.2 (by rw [show l+1+a = l+(a+1) by omega]; exact u)⟩

theorem Rate.bound {r : Rate} {l k n : ℕ} (h : r.run l k) (hl : l ≤ n)
    (hk : n < l+k) : r.floor n*(n*n) ≤ 1000000000*(n*(n-1)/2-r.cost n) := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rw [run,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl|ht
    · exact Nat.le_of_ble_eq_true h.1
    exact ih h.2 ht (by omega)

structure DirectRate extends Rate where
  size : a ≤ 34
  low : gapCeiling a 839 = small
  high : gapCeiling a 998 = large
  checked : toRate.run 820 180 = true

theorem DirectRate.price (r : DirectRate) {n : ℕ} (hl : 820 ≤ n) (hu : n ≤ 999) :
    r.floor n*n^2 ≤ 1000000000*(n*(n-1)/2-(nonunit n r.a + maxGap r.a (n-1))) := by
  have he : maxGap r.a (n-1) = if n ≤ 840 then r.small else r.large := by
    rw [max_gap_eq r.size (by omega) (by omega),← r.low,← r.high]
    unfold gapCeiling
    split
    · next h =>
        rw [if_pos (by omega : n ≤ 840),if_pos (by decide : 839 < 840)]
    · next h =>
        rw [if_neg (by omega : ¬n ≤ 840),if_neg (by decide : ¬998 < 840)]
  rw [he,← simple_stock,sq]
  exact Rate.bound r.checked hl (by omega)

#print axioms pitch_total
#print axioms simple_stock
#print axioms Rate.join
#print axioms Rate.bound
#print axioms DirectRate.price

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
