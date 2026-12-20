import Nonstarred.Cutoff820.AllOrders.ScaleBoxes
import Nonstarred.Cutoff820.AllOrders.MiddleWindow

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

variable {n c Z s t K : ℕ} {odd : Bool}

private theorem cast_sq (a b : ℕ) :
    (↑((a-b)^2 : ℕ):ℝ) = squarePos ((a:ℝ)-b) := by
  unfold squarePos
  rcases le_total b a with h|h
  · rw [Nat.cast_pow,Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
    norm_num

theorem enclosure_cast (hc : c ∈ Icc 1 n) (hz : c+Z ≤ n) (s : ℕ) :
    (loss4 n c Z s : ℝ) =
      enclosureCost (↑(n-1 : ℕ)) (↑(c-1 : ℕ)) Z s := by
  have := mem_Icc.mp hc
  have h : (Z-s)^2+(n-c-Z-s)^2 ≤ (n-c-s)^2 := by
    have hh : Z-s+(n-c-Z-s) ≤ n-c-s := by omega
    have h₂ := Nat.pow_le_pow_left hh 2
    nlinarith only [h₂,Nat.zero_le ((Z-s)*(n-c-Z-s))]
  have hB : (↑(n-c : ℕ):ℝ) = ↑(n-1 : ℕ) - ↑(c-1 : ℕ) := by
    rw [← Nat.cast_sub (by omega : c-1 ≤ n-1)]
    congr 1
    omega
  unfold loss4 enclosureCost
  rw [Nat.cast_min,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega :
    (n-c-Z-s)^2 ≤ (n-c-s)^2-(Z-s)^2),Nat.cast_sub (by omega : (Z-s)^2 ≤ (n-c-s)^2),
    cast_sq,cast_sq,cast_sq,show n-1-s-(c-1) = n-c-s by omega,cast_sq,
    Nat.cast_sub (by omega : Z ≤ n-c),hB]
  rw [show (↑(n-1 : ℕ):ℝ)-↑(c-1 : ℕ)-s = ↑(n-1 : ℕ)-s-↑(c-1 : ℕ) by ring]

theorem first_positive (hn : 820 ≤ n) (h : MiddlePossible n c Z s odd) :
    0 < firstExcess (↑(n-1 : ℕ)) s (pivotProduct n c Z) (jointArea n c Z s odd) := by
  have he : 2*n.choose 2 = (n-1)^2 + (n-1) := by
    have h₂ (k : ℕ) : 2*k.choose 2+k=k^2 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.choose_succ_succ' k 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
        nlinarith
    have hn' : n-1+1=n := by omega
    nlinarith only [h₂ n,show (n-1+1)^2=n^2 by rw [hn'],hn']
  have he' : 2*(n.choose 2:ℝ) = (↑(n-1 : ℕ):ℝ)^2 + ↑(n-1 : ℕ) := by
    exact_mod_cast he
  have hb := h.1
  rw [Nat.cast_add,Nat.cast_one] at hb
  unfold firstExcess
  linarith only [hb,he']

theorem second_positive (hn : 820 ≤ n) (hc : c ∈ Icc 1 n) (hz : c+Z ≤ n)
    (hu : 25*s < 7*(n-1)) (h : MiddlePossible n c Z s odd)
    (ha : pitchAvailable (n-1) Z t K) :
    0 < secondExcess (↑(n-1 : ℕ)) (↑(c-1 : ℕ)) s
      (enclosureCost (↑(n-1 : ℕ)) (↑(c-1 : ℕ)) Z s) (Zstock n c Z s odd)
      t K (if odd then ↑(100-2*t : ℕ) else 0) := by
  have hb := h.2 t K ha
  have := mem_Icc.mp hc
  have hB : (↑(n-c : ℕ):ℝ) = ↑(n-1 : ℕ) - ↑(c-1 : ℕ) := by
    rw [← Nat.cast_sub (by omega : c-1 ≤ n-1)]
    congr 1
    omega
  have hr : (↑(3*n-5 : ℕ):ℝ) ≤ 3*↑(n-1 : ℕ) := by
    exact_mod_cast (show 3*n-5 ≤ 3*(n-1) by omega)
  have hf : 4*(↑(3*(n-1)/4 : ℕ):ℝ) ≤ 3*↑(n-1 : ℕ) := by
    exact_mod_cast (show 4*(3*(n-1)/4) ≤ 3*(n-1) by omega)
  have hm := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) t)
  unfold secondExcess
  rw [← enclosure_cast hc hz]
  cases odd <;>
    simp only [Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_zero,Nat.cast_pow,Nat.cast_sub (show s ≤ n-1 by omega),hB] at hb ⊢ <;>
    linarith only [hb,hr,hm]

#print axioms enclosure_cast
#print axioms first_positive
#print axioms second_positive
end Erdos272.Nonstarred.Cutoff820.AllOrders
