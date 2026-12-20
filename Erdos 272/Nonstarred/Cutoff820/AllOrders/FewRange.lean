import Nonstarred.Cutoff820.AllOrders.FewCeiling

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n s c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}

/-- Pay at the lower price n when the guaranteed price 2s²/5 exceeds n. -/
theorem capped_charge {I Y T : ℕ} (hn : 820 ≤ n) (ht : 5*n ≤ T)
    (hy : 4*T*Y ≤ 20*I + T*n) : 4*(5*n)*Y ≤ 20*I + (5*n)*n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < T by omega)
  linarith only [Nat.mul_le_mul_left (5*n) hy,Nat.mul_le_mul_right I ht]

theorem quarter_budget (hn : 820 ≤ n) (hF : Admissible n F)
    (ht : 5*n ≤ 2*s^2) (hy : OmitterCharge n s c F) :
    4*((ordinaryRows F).card + (crookedOff F c).card) ≤ n^2 + 5*n := by
  have hs : crookedOff F c ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have h := ceiling_budget hn (le_refl (5*n)) (occupied_estimate hF hs) (capped_charge hn ht hy)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 375*n by omega)
  linarith only [h]

theorem few_range (hn : 820 ≤ n) (hF : Admissible n F)
    (hfew : (shortRows F).card ≤ n-1) (hc : c ∈ Icc 1 n)
    (hb : B ∈ F) (ho : c ∉ B) (hsize : B.card = s)
    (ht : 5*n ≤ 2*s^2) (hs : 1000*s ≤ 77*n) (hy : OmitterCharge n s c F) :
    F.card ≤ n.choose 2 := by
  have h := few_count hn hF hfew hc hb ho hsize
  have he : 4*((ordinaryRows F).card + (crookedOff F c).card : ℝ) ≤ (n:ℝ)^2 + 5*n := by
    exact_mod_cast quarter_budget hn hF ht hy
  have hn' : (820:ℝ) ≤ n := by exact_mod_cast hn
  have hs' : 1000*(s:ℝ) ≤ 77*n := by exact_mod_cast hs
  have hn₀ : 0 ≤ (n:ℝ) := by positivity
  have hf : (F.card:ℝ)*2 ≤ (n:ℝ)*((n:ℝ)-1) := by
    push_cast at h
    nlinarith only [h,he,mul_le_mul_of_nonneg_right hs' hn₀,mul_le_mul_of_nonneg_right hn' hn₀,hn₀]
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [← show (↑(n-1 : ℕ):ℝ) = (n:ℝ)-1 by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]] at hf
  exact_mod_cast hf

#print axioms capped_charge
#print axioms quarter_budget
#print axioms few_range
end Erdos272.Nonstarred.Cutoff820.AllOrders
