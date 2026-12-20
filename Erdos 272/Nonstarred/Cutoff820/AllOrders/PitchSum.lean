import Mathlib.Tactic

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

/-- Summing a prefix table of pitch excesses over the allowable pitches.
A numerical certificate need only bound the weighted sum of increments. -/
theorem pitch_sum {N H : ℕ} (E : ℕ → ℕ) (p : ℕ → ℕ) (hp : Monotone p)
    (hzero : p 0 = 0)
    (hE : ∀ d ∈ Icc 1 N, E d ≤ p (min H (N/d))) :
    ∑ d ∈ Icc 1 N, E d ≤ ∑ h ∈ Icc 1 H, (N/h)*(p h-p (h-1)) := by
  let w := fun h => p h-p (h-1)
  have tel (m : ℕ) : ∑ h ∈ Icc 1 m, w h = p m := by
    induction m with
    | zero => simp [hzero]
    | succ m ih =>
      rw [show Icc 1 (m+1) = insert (m+1) (Icc 1 m) by
        ext i; simp only [mem_Icc,mem_insert]; omega,
        sum_insert (by simp),ih]
      have : p m ≤ p (m+1) := hp (Nat.le_succ m)
      simp only [w,Nat.add_sub_cancel]
      omega
  have low (d) (hd : d ∈ Icc 1 N) :
      E d ≤ ∑ h ∈ Icc 1 H, if d ≤ N/h then w h else 0 := by
    have hd' := (mem_Icc.mp hd).1
    rw [← sum_filter,show (Icc 1 H).filter (fun h => d ≤ N/h) = Icc 1 (min H (N/d)) by
      ext h
      simp only [mem_filter,mem_Icc,le_min_iff]
      by_cases he : 1 ≤ h
      · rw [Nat.le_div_iff_mul_le he,Nat.le_div_iff_mul_le hd',mul_comm d h]
        tauto
      · tauto,tel]
    exact hE d hd
  refine (sum_le_sum low).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro h hh
  rw [← sum_filter,show (Icc 1 N).filter (fun d => d ≤ N/h) = Icc 1 (N/h) by
    ext d
    have := Nat.div_le_self N h
    simp only [mem_filter,mem_Icc]
    omega,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_id]

theorem pitch_rounded {N H scale K : ℕ} (E p q : ℕ → ℕ) (hp : Monotone p)
    (hzero : p 0 = 0) (hE : ∀ d ∈ Icc 1 N, E d ≤ p (min H (N/d)))
    (hround : ∀ h ∈ Icc 1 H, scale*(p h-p (h-1)) ≤ h*q h)
    (hK : ∑ h ∈ Icc 1 H, q h ≤ K) :
    scale*(∑ d ∈ Icc 1 N, E d) ≤ N*K := by
  refine (Nat.mul_le_mul_left scale (pitch_sum E p hp hzero hE)).trans
    (le_trans ?_ (Nat.mul_le_mul_left N hK))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro h hh
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (hround h hh)).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))

#print axioms pitch_rounded

def tailOK (z l : ℝ) : Prop :=
  (1-z*(1-64/100*l)+2/1600)^2/4+l*(3/1600+4/1600^2) ≤ 30/100*l

theorem tail_columns :
    tailOK 0 (86/100) ∧ tailOK (2/100) (83/100) ∧ tailOK (8/100) (78/100) ∧
    tailOK (11/100) (75/100) ∧ tailOK (14/100) (72/100) ∧
    tailOK (19/100) (67/100) ∧ tailOK (21/100) (65/100) ∧
    tailOK (27/100) (58/100) ∧ tailOK (34/100) (50/100) := by
  norm_num [tailOK]

/-- The analytic tail of the pitch comparison after the primitive-pair sieve. -/
theorem pitch_tail {a b w z l r F D : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hw : 0 ≤ w) (hw' : w ≤ b)
    (hr : r = max (w-1) 0) (hz : z*(a+b) ≤ w) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hh : 1600 ≤ a+b) (hc : tailOK z l)
    (hf : F ≤ (a+1)*(b+1-w))
    (hd : 30/100*(a+b)^2-64/100*r*(b-r)-3*(a+b)-4 ≤ D) :
    F ≤ l*D := by
  let m := a+b
  let H := 1-z*(1-64/100*l)
  let x := a+1+64/100*l*r
  let y := b+1-w
  have h₀ : 0 ≤ r := by rw [hr]; exact le_max_right _ _
  have h₁ : r ≤ w := by rw [hr]; exact max_le (by linarith) hw
  have h₂ : x+y ≤ H*m+2 := by
    unfold x y H m
    nlinarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ 1-64/100*l by linarith),
      mul_le_mul_of_nonneg_left h₁ hl]
  have h₃ : 0 ≤ x+y := by
    unfold x y
    nlinarith only [ha,hw',mul_nonneg hl h₀]
  have h₄ : F + 64/100*l*r*(b-r) ≤ x*y := by
    have h' : b-r ≤ b+1-w := by rw [hr]; have := le_max_left (w-1) (0:ℝ); linarith
    unfold x y
    nlinarith only [hf,mul_le_mul_of_nonneg_left h' (show 0 ≤ 64/100*l*r by positivity)]
  have hm : 1600 ≤ m := hh
  have h₅ : 4*(x*y) ≤ ((H+2/1600)*m)^2 := by
    have hle : x+y ≤ (H+2/1600)*m := by
      rw [add_mul]
      refine h₂.trans (add_le_add le_rfl ?_)
      exact (show (2:ℝ) ≤ 2/1600*1600 by norm_num).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    exact (show 4*(x*y) ≤ (x+y)^2 by nlinarith only [sq_nonneg (x-y)]).trans
      (pow_le_pow_left₀ h₃ hle 2)
  have h₆ : 3*m+4 ≤ (3/1600+4/1600^2)*m^2 := by
    have h8 : ∀ t : ℝ, 1600 ≤ t → 3*t+4 ≤ (3/1600+4/1600^2)*t^2 := by
      intro t ht
      nlinarith only [ht,mul_le_mul_of_nonneg_right ht (show 0 ≤ t by linarith)]
    exact h8 m hm
  change (H+2/1600)^2/4+l*(3/1600+4/1600^2) ≤ 30/100*l at hc
  have h₇ := mul_le_mul_of_nonneg_right hc (sq_nonneg m)
  change 30/100*m^2-64/100*r*(b-r)-3*m-4 ≤ D at hd
  nlinarith only [h₄,h₅,h₇,mul_le_mul_of_nonneg_left h₆ hl,mul_le_mul_of_nonneg_left hd hl]

#print axioms pitch_tail
end Erdos272.Nonstarred.Cutoff820.AllOrders
