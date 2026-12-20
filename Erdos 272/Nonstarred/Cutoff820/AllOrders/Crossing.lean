import Nonstarred.Cutoff820.AllOrders.Primitive
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset

def err : List ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → ℚ
  | [], d, L, _ => L d
  | p::ps, d, L, U => err ps d L U + err ps (Nat.lcm d p) U L

def density (d : ℕ) : ℚ := 1/(d : ℚ)^2

theorem sandwich (f L U : ℕ → ℚ) (A B : ℚ)
    (h : ∀ j : ℕ, 0 < j →
      density j*A - L j*B ≤ f j ∧ f j ≤ density j*A + U j*B)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 0 < p) (d : ℕ) (hd : 0 < d) :
    sift density ps d*A - err ps d L U*B ≤ sift f ps d ∧
    sift f ps d ≤ sift density ps d*A + err ps d U L*B := by
  induction ps generalizing d with
  | nil => exact h d hd
  | cons p ps ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp hp
    obtain ⟨ha,hb⟩ := ih h₂ d hd
    obtain ⟨hc,he⟩ := ih h₂ _ (Nat.lcm_pos hd h₁)
    simp only [sift,err]
    constructor <;> linarith

def loss (d : ℕ) : ℚ := if d = 1 then 0 else 1/(d : ℚ)

theorem floor_bound (x d : ℕ) (hd : 0 < d) :
    (↑(x/d) : ℚ)*d ≤ x ∧ (x : ℚ) ≤ (↑(x/d) : ℚ)*d + d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self x d
  · have := Nat.mod_add_div x d
    rw [mul_comm d] at this
    have := Nat.mod_lt x hd
    exact_mod_cast (show x ≤ x/d*d+d by omega)

theorem cross_error {r b : ℕ} (hr : r ≤ b) (d : ℕ) (hd : 0 < d) :
    density d*((r : ℚ)*(b-r : ℚ)) - loss d*b ≤ count (Ioc 0 r) d * count (Ioc r b) d ∧
    count (Ioc 0 r) d * count (Ioc r b) d ≤ density d*((r : ℚ)*(b-r : ℚ)) + loss d*b := by
  rw [initial_count,band_count hr]
  by_cases h : d = 1
  · subst d; simp [density,loss]
  have hp : (0 : ℚ) < d := by exact_mod_cast hd
  obtain ⟨h₁,h₂⟩ := floor_bound r d hd
  obtain ⟨h₃,h₄⟩ := floor_bound b d hd
  have ht : (0 : ℚ) ≤ (b : ℚ)-r := sub_nonneg.mpr (by exact_mod_cast hr)
  have hq : (0 : ℚ) ≤ (↑(r/d) : ℚ)*d := by positivity
  have ha := mul_le_mul_of_nonneg_right h₂ ht
  have hb := mul_le_mul_of_nonneg_right h₁ ht
  have hc := mul_le_mul_of_nonneg_left h₄ hq
  have he := mul_le_mul_of_nonneg_left h₃ hq
  have hf := mul_le_mul_of_nonneg_left h₂ hq
  have hg := mul_le_mul_of_nonneg_left h₁ hq
  have hi := mul_le_mul_of_nonneg_right h₁ hp.le
  simp only [density,loss,if_neg h]
  have t₁ : (d : ℚ)^2 * (1/d) = d := by
    rw [sq,mul_assoc,mul_one_div_cancel hp.ne',mul_one]
  have t₂ : (d : ℚ)^2 * (1/(d : ℚ)^2) = 1 := mul_one_div_cancel (by positivity)
  constructor
  · apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
    rw [mul_sub,← mul_assoc,t₂,one_mul,← mul_assoc,t₁]
    linarith
  · apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
    rw [mul_add,← mul_assoc ((d : ℚ)^2) (1/(d : ℚ)^2),t₂,one_mul,← mul_assoc ((d : ℚ)^2) (1/d),t₁]
    linarith

theorem crossing {r b : ℕ} (hr : r ≤ b) :
    ((cop (Ioc 0 r) (Ioc r b)).card : ℚ) ≤
      16/25*((r : ℚ)*(b-r : ℚ)) + 7/5*b := by
  have h := (sandwich (fun j => count (Ioc 0 r) j * count (Ioc r b) j) loss loss
    ((r : ℚ)*(b-r : ℚ)) b (cross_error hr) [2,3,5] (by decide) 1 (by decide)).2
  have he : err [2,3,5] 1 loss loss = 7/5 := by decide +kernel
  have hs : sift density [2,3,5] 1 = 16/25 := by decide +kernel
  rw [he,hs] at h
  exact (cop_upper _ _ [2,3,5] (by decide)).trans h

#print axioms crossing
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
