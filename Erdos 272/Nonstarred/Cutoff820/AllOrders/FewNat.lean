import Nonstarred.Cutoff820.AllOrders.FewFinish
import Mathlib.Data.Nat.Choose.Basic
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Few

private theorem twice_choose (k : ℕ) : 2*k.choose 2+k=k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

set_option maxHeartbeats 1300000 in
theorem few_nat {n s c Z X P G Y M : ℕ} (hn : 820 ≤ n)
    (hl : 77*n < 1000*s) (hu : 10*s < 3*n) (ht : 5*n < 2*s^2)
    (hc : 1 ≤ c) (hz : c+Z ≤ n)
    (hg : (G:ℝ) ≤ countG n (s-1 : ℕ) (min (c-1) (n-c) : ℕ) + 11/1352*(n:ℝ)^2)
    (hx : X + s.choose 2 ≤ s*(n-2))
    (hi : let w := min Z (n-c+1-s)
          4*n^2*(X+P) + 2*n^2*(w^2+(w+1-s)^2) ≤
            (n-w)^2*n^2+4*(n^2-(n-w)^2)*X+4*n^3+4*n^2*w*(n-c+1-s+1))
    (hp : 4*(P+Y) ≤ n^2+5*n)
    (hm : M ≤ P+Y+G+X+n)
    (hj : let T := 2*s^2
          4*T*M ≤ 4*T*(G+n)+4*(T-5*n)*(P+X)+20*n*X+5*n^3+20*n^2+T*n) :
    M ≤ n.choose 2 := by
  let w := min Z (n-c+1-s)
  let q := s-1
  let a := min (c-1) (n-c)
  have hw : w ≤ n := by unfold w; omega
  have hq : q+1 = s := by unfold q; omega
  have ha : 2*a ≤ n := by unfold a; omega
  have hna : a+q ≤ n := by omega
  have hX : (X:ℝ) ≤ countV n q+n := by
    have h₁ : 2*X+q^2 ≤ 2*n*q+2*n := by
      have he := twice_choose s
      rw [← hq] at hx he
      have hh := Nat.mul_le_mul_left (q+1) (Nat.sub_le n 2)
      nlinarith only [hx,he,hh,Nat.zero_le q]
    have h₂ : 2*(X:ℝ)+(q:ℝ)^2 ≤ 2*n*(q:ℝ)+2*n := by exact_mod_cast h₁
    unfold countV
    linarith
  have hlast : w*(n-c+1-s+1) ≤ w*(n-a-q) := by
    by_cases h : w = 0
    · simp [h]
    apply Nat.mul_le_mul_left
    unfold w a q at *
    omega
  have hI : 4*(n:ℝ)^2*(X+P:ℝ) + 2*(n:ℝ)^2*((w:ℝ)^2+(max 0 ((w:ℝ)-q))^2) ≤
      ((n:ℝ)-w)^2*(n:ℝ)^2+4*((n:ℝ)^2-((n:ℝ)-w)^2)*X+4*(n:ℝ)^3+
      4*(n:ℝ)^2*w*((n:ℝ)-a-q) := by
    have h₁ : 4*n^2*(X+P)+2*n^2*(w^2+(w-q)^2) ≤
        (n-w)^2*n^2+4*(n^2-(n-w)^2)*X+4*n^3+4*n^2*w*(n-a-q) := by
      rw [show w-q=w+1-s by omega]
      exact hi.trans (Nat.add_le_add_left (by rw [mul_assoc (4*n^2),mul_assoc (4*n^2)]; exact Nat.mul_le_mul_left _ hlast) _)
    have he := (Nat.cast_le (α := ℝ)).mpr h₁
    have h₂ : (↑(w-q:ℕ):ℝ) = max 0 ((w:ℝ)-q) := by
      rcases le_total q w with h|h
      · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
      · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le n w) 2),Nat.cast_sub hw,
      Nat.cast_sub (by omega : q ≤ n-a),Nat.cast_sub (by omega : a ≤ n),h₂] at he
    exact he
  have hJ := (Nat.cast_le (α := ℝ)).mpr hj
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub ht.le] at hJ
  have hh := few_numbers (n := n) (q := q) (a := a) (w := w) (T := 2*(s:ℝ)^2)
    (M := M) (G := G) (X := X) (P := P) (Y := Y)
    (by exact_mod_cast hn) (by exact_mod_cast (show 75*n ≤ 1000*q by omega))
    (by exact_mod_cast (show 10*q ≤ 3*n by omega)) (Nat.cast_nonneg _) (by exact_mod_cast ha)
    (Nat.cast_nonneg _) (by exact_mod_cast hw) (by exact_mod_cast ht.le)
    (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show q ≤ s by omega) 2))
    hg hX hI (by exact_mod_cast hp) (by exact_mod_cast hm) hJ
  have he : 2*M+n ≤ n^2 := by
    exact_mod_cast (show 2*(M:ℝ)+n ≤ (n:ℝ)^2 by linarith only [hh])
  have := twice_choose n
  omega

#print axioms few_nat
end Erdos272.Nonstarred.Cutoff820.AllOrders.Few
