import Nonstarred.Cutoff820.AllOrders.FewBudget

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n s c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}

private theorem normalized_price {n s P : ℝ} (hn : 820 ≤ n) (hs : 0 ≤ s)
    (hl : 729*n ≤ 400*s^2) (hu : 2*s^2 ≤ 5*n)
    (h : 300*(2*s^2)*P ≤ 250*n^3 + (2*s^2)^3 + 375*(2*s^2)*n) :
    P + (129/800+11/1352)*n^2 + s*n + n < n*(n-1)/2 := by
  have hn₀ : 0 < n := by linarith
  let z := s/Real.sqrt n
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z*Real.sqrt n = s := div_mul_cancel₀ _ (by positivity)
  have he₂ : z^2*n = s^2 := by
    rw [← Real.sq_sqrt hn₀.le,← mul_pow,he]
  have h₁ : 27/20 ≤ z := by
    by_contra! h'
    have h₂ := mul_lt_mul_of_pos_right (show z^2 < (27/20:ℝ)^2 by nlinarith) hn₀
    linarith
  have h₂ : z ≤ 8/5 := by
    by_contra! h'
    have h₃ := mul_lt_mul_of_pos_right (show (8/5:ℝ)^2 < z^2 by nlinarith) hn₀
    linarith
  have hz₀ : 0 < z := by linarith
  have h₃ := mul_lt_mul_of_pos_right (few_scalar h₁ h₂) (sq_pos_of_pos hn₀)
  have hp : P ≤ (5/(12*z^2) + z^4/75)*n^2 + 5*n/4 := by
    rw [← he₂] at h
    apply le_of_mul_le_mul_left _ (show 0 < 300*(2*(z^2*n)) by positivity)
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have hr : 28 ≤ Real.sqrt n := by
    nlinarith only [hn,Real.sq_sqrt hn₀.le,Real.sqrt_nonneg n]
  have h₄ : 28*s ≤ z*n := by
    have h₅ := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg n)
    rw [← sq,Real.sq_sqrt hn₀.le] at h₅
    linarith only [he,mul_le_mul_of_nonneg_left h₅ hz]
  linarith only [hp,h₃,mul_le_mul_of_nonneg_right hn hn₀.le,
    mul_le_mul_of_nonneg_right h₄ hn₀.le]

/-- This is the remaining omitter charge in the small-lambda case, in
integer units. The count is taken in the original family. -/
def OmitterCharge (n s c : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  4*(2*s^2)*(crookedOff F c).card ≤
    20*(∑ A ∈ crookedOff F c, (intrinsic A).card) + 2*s^2*n

theorem few_ceiling (hn : 820 ≤ n) (hF : Admissible n F)
    (hfew : (shortRows F).card ≤ n-1) (hc : c ∈ Icc 1 n)
    (hb : B ∈ F) (ho : c ∉ B) (hsize : B.card = s)
    (hl : 729*n ≤ 400*s^2) (hu : 2*s^2 ≤ 5*n) (hy : OmitterCharge n s c F) :
    F.card ≤ n.choose 2 := by
  have hs : crookedOff F c ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have h := ceiling_budget hn hu (occupied_estimate hF hs) hy
  let P := (ordinaryRows F).card + (crookedOff F c).card
  have h' : 300*(2*(s:ℝ)^2)*(P:ℝ) ≤
      250*(n:ℝ)^3 + (2*(s:ℝ)^2)^3 + 375*(2*(s:ℝ)^2)*n := by
    unfold P
    exact_mod_cast h
  have hh := normalized_price (by exact_mod_cast hn : (820:ℝ) ≤ n)
    (Nat.cast_nonneg s) (by exact_mod_cast hl) (by exact_mod_cast hu) h'
  have he := (few_count hn hF hfew hc hb ho hsize).trans hh.le
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have heq : (↑(n-1 : ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  rw [← heq] at he
  exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp he

#print axioms few_ceiling
end Erdos272.Nonstarred.Cutoff820.AllOrders
