import Nonstarred.Cutoff820.AllOrders.AlignedStock
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

def squarePos (x : ℝ) := (max x 0)^2

/-- The manuscript's A(i,j,s−1/2) plus its one-eighth allowance. -/
noncomputable def stockArea (a b s : ℝ) :=
  (squarePos (a+b-s+1/2) - squarePos (a-s+1/2) - squarePos (b-s+1/2))/2 + 1/8

private theorem increase {x y t : ℝ} (h : x ≤ y) (ht : 0 ≤ t) :
    squarePos (x+t) - squarePos x ≤ squarePos (y+t) - squarePos y := by
  unfold squarePos
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx,max_eq_left (hx.trans h),max_eq_left (add_nonneg hx ht),
      max_eq_left (add_nonneg (hx.trans h) ht)]
    nlinarith only [mul_le_mul_of_nonneg_right h ht]
  rw [max_eq_right (le_of_not_ge hx)]
  by_cases hy : 0 ≤ y
  · rw [max_eq_left hy,max_eq_left (add_nonneg hy ht)]
    have h₁ := pow_le_pow_left₀ (le_max_right (x+t) 0)
      (show max (x+t) 0 ≤ t from max_le (by linarith) ht) 2
    nlinarith only [h₁,mul_nonneg hy ht]
  rw [max_eq_right (le_of_not_ge hy)]
  have h₁ : max (x+t) 0 ≤ max (y+t) 0 := max_le_max (by linarith) le_rfl
  exact sub_le_sub (pow_le_pow_left₀ (le_max_right _ _) h₁ 2) le_rfl

theorem stock_mono_right {a b c s : ℝ} (ha : 0 ≤ a) (h : b ≤ c) :
    stockArea a b s ≤ stockArea a c s := by
  have hi := increase (x := b-s+1/2) (y := a+b-s+1/2) (by linarith) (sub_nonneg.mpr h)
  rw [show b-s+1/2+(c-b) = c-s+1/2 by ring,
      show a+b-s+1/2+(c-b) = a+c-s+1/2 by ring] at hi
  unfold stockArea
  linarith

theorem stock_swap (a b s : ℝ) : stockArea a b s = stockArea b a s := by
  unfold stockArea
  rw [add_comm a b]
  ring

theorem stock_toward_middle {a b s u v : ℝ} (hs : a+b = u+v)
    (hu : a ≤ u) (hv : u ≤ v) : stockArea a b s ≤ stockArea u v s := by
  have hi := increase (x := a-s+1/2) (y := v-s+1/2) (by linarith) (sub_nonneg.mpr hu)
  rw [show a-s+1/2+(u-a) = u-s+1/2 by ring,
      show v-s+1/2+(u-a) = b-s+1/2 by linarith] at hi
  unfold stockArea
  rw [hs]
  linarith

theorem stock_balanced {a b H s : ℝ} (ha : 0 ≤ a) (h : a+b ≤ 2*H) :
    stockArea a b s ≤ stockArea H H s := by
  have h₁ := stock_mono_right (s := s) ha (show b ≤ 2*H-a by linarith)
  apply h₁.trans
  rcases le_total a H with he|he
  · exact stock_toward_middle (by linarith) he le_rfl
  · rw [stock_swap]
    exact stock_toward_middle (by linarith) (by linarith) le_rfl

private theorem lift_square (i s : ℕ) :
    (↑((2*i+1-2*s)^2 : ℕ) : ℝ) = 4*squarePos ((i:ℝ)-s+1/2) := by
  unfold squarePos
  by_cases h : 2*s ≤ 2*i+1
  · have h' : 2*(s:ℝ) ≤ 2*(i:ℝ)+1 := by exact_mod_cast h
    rw [Nat.cast_pow,Nat.cast_sub h,max_eq_left (by linarith : 0 ≤ (i:ℝ)-s+1/2)]
    push_cast
    ring
  · have h' : 2*(i:ℝ)+1 ≤ 2*(s:ℝ) := by exact_mod_cast (not_le.mp h).le
    rw [Nat.sub_eq_zero_of_le (not_le.mp h).le,max_eq_right (by linarith : (i:ℝ)-s+1/2 ≤ 0)]
    norm_num

theorem stock_real {a b s m : ℕ}
    (h : 8*m + (2*a+1-2*s)^2 + (2*b+1-2*s)^2 ≤ (2*(a+b)+1-2*s)^2+1) :
    (m:ℝ) ≤ stockArea a b s := by
  have he := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,lift_square,lift_square,lift_square] at he
  push_cast at he
  unfold stockArea
  linarith

theorem stock_nonneg {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 ≤ s) :
    0 ≤ stockArea a b s := by
  apply le_trans _ (stock_mono_right ha hb)
  unfold stockArea squarePos
  rw [add_zero,max_eq_right (by linarith : 0-s+1/2 ≤ 0)]
  norm_num

variable {n d Z c s : ℕ} {S F : Finset (Finset ℕ)}

private theorem floor_le (m : ℕ) (hd : 0 < d) :
    (↑(m/d) : ℝ) ≤ (m:ℝ)/d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr
  exact_mod_cast Nat.div_mul_le_self m d

theorem real_balanced_stock (hn : 1 ≤ n) (hs : 1 ≤ s) (hd : 0 < d)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, s ≤ A.card ∧ APWithStep A d) :
    let H := (↑(n-1 : ℕ) : ℝ)/(2*d)+1
    (S.card:ℝ) ≤ stockArea H H s := by
  intro H
  obtain ⟨i,j,hij,h⟩ := balanced_rectangle hn hs hd hF hSF hS
  apply (stock_real h).trans
  apply stock_balanced (by positivity)
  have h₁ : (i:ℝ)+j ≤ ↑((n-1)/d : ℕ) := by exact_mod_cast hij
  have h₂ := h₁.trans (floor_le (n-1) hd)
  unfold H
  have he : (↑(n-1 : ℕ) : ℝ)/(2*d) = ↑(n-1 : ℕ)/(d:ℝ)/2 := by
    rw [div_div, mul_comm (2:ℝ)]
  rw [he]
  push_cast
  linarith

/-- Use the bracketing grid point farther from the center of the stock
rectangle. Moving it toward the balance point can only increase the bound. -/
theorem real_aligned_stock (hs : 1 ≤ s) (hd : 0 < d)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, c ∉ A ∧ s ≤ A.card ∧ APWithStep A d ∧ ∀ x ∈ A, x%d = c%d)
    (hp : ∀ A ∈ S, ∃ x ∈ A, ∃ y ∈ A, x ≤ c+Z ∧ c+Z ≤ y)
    (hz : c+Z ≤ n) :
    (S.card:ℝ) ≤ stockArea ((Z:ℝ)/d) ((↑(n-c-Z : ℕ) : ℝ)/d+1) s := by
  by_cases hne : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    exact stock_nonneg (by positivity) (by positivity) (by exact_mod_cast hs)
  let T := (↑(n-c : ℕ):ℝ)/d+1
  let u := (Z:ℝ)/d
  let v := (↑(n-c-Z : ℕ):ℝ)/d+1
  have he : u+v = T := by
    unfold u v T
    rw [Nat.cast_sub (by omega : Z ≤ n-c),sub_div]
    ring
  have bound (i : ℕ) (h₁ : i*d < Z+d) (h₂ : Z < i*d+d) :
      (S.card:ℝ) ≤ stockArea i (T-i) s := by
    obtain ⟨_,h,h₃⟩ := aligned_rectangle hs hd hF hSF hS hp h₁ h₂ hne
    rw [show (n-c)/d+1 = i+((n-c)/d-i+1) by omega] at h₃
    apply (stock_real h₃).trans
    apply stock_mono_right (by positivity)
    rw [Nat.cast_add,Nat.cast_sub h,Nat.cast_one]
    unfold T
    linarith only [floor_le (n-c) hd]
  let i := Z/d
  have h₁ : i*d ≤ Z := Nat.div_mul_le_self _ _
  have h₂ : Z < i*d+d := by
    have := Nat.mod_add_div Z d
    rw [mul_comm d] at this
    have := Nat.mod_lt Z hd
    unfold i
    omega
  change _ ≤ stockArea u v s
  rcases le_total u v with h|h
  · exact (bound i (by omega) h₂).trans
      (stock_toward_middle (by linarith) (floor_le Z hd) h)
  rw [stock_swap u v]
  by_cases hi : i*d = Z
  · have eq : u = (i:ℝ) := by
      refine le_antisymm ?_ (floor_le Z hd)
      apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
      exact_mod_cast hi.symm.le
    have h₃ := bound i (by omega) h₂
    rw [stock_swap] at h₃
    exact h₃.trans (stock_toward_middle (by linarith) (by linarith) h)
  · have he' : u ≤ (↑(i+1 : ℕ):ℝ) := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
      exact_mod_cast (show Z ≤ (i+1)*d by rw [Nat.add_mul,Nat.one_mul]; omega)
    have h₃ := bound (i+1) (by rw [Nat.add_mul,Nat.one_mul]; omega)
      (by rw [Nat.add_mul,Nat.one_mul]; omega)
    rw [stock_swap] at h₃
    exact h₃.trans (stock_toward_middle (by linarith) (by linarith) h)

#print axioms real_balanced_stock
#print axioms real_aligned_stock
end Erdos272.Nonstarred.Cutoff820.AllOrders
