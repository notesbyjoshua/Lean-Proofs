import Nonstarred.Cutoff820.AllOrders.Crossing
import Nonstarred.Cutoff820.AllOrders.PrimeTail
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset
open scoped Classical

def box (a b : ℕ) := cop (Ioc 0 a) (Ioc 0 b)
def mult (a b d : ℕ) := count (Ioc 0 a) d * count (Ioc 0 b) d

theorem mult_error (a b d : ℕ) (hd : 0 < d) :
    density d*((a : ℚ)*b) - loss d*((a : ℚ)+b) ≤ mult a b d ∧
    mult a b d ≤ density d*((a : ℚ)*b) + 0*((a : ℚ)+b) := by
  rw [mult,initial_count,initial_count]
  by_cases h : d = 1
  · subst d; simp [density,loss]
  have hp : (0 : ℚ) < d := by exact_mod_cast hd
  obtain ⟨h₁,h₂⟩ := floor_bound a d hd
  obtain ⟨h₃,h₄⟩ := floor_bound b d hd
  have hq : (0 : ℚ) ≤ (↑(a/d) : ℚ)*d := by positivity
  have ha := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℚ) b)
  have hb := mul_le_mul_of_nonneg_right h₁ hp.le
  have hc := mul_le_mul_of_nonneg_left h₄ hq
  have he := mul_le_mul_of_nonneg_left h₃ hq
  have hf := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℚ) b)
  simp only [density,loss,if_neg h,zero_mul,add_zero]
  have t₁ : (d : ℚ)^2 * (1/d) = d := by
    rw [sq,mul_assoc,mul_one_div_cancel hp.ne',mul_one]
  have t₂ : (d : ℚ)^2 * (1/(d : ℚ)^2) = 1 := mul_one_div_cancel (by positivity)
  constructor
  · apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
    rw [mul_sub,← mul_assoc,t₂,one_mul,← mul_assoc,t₁]
    linarith
  · apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
    rw [← mul_assoc ((d : ℚ)^2) (1/(d : ℚ)^2),t₂,one_mul]
    linarith

/-- Every survivor outside the coprime set has a rough gcd, itself at most a. -/
theorem discarded (a b : ℕ) :
    sift (mult a b) small 1 ≤ ((box a b).card : ℚ) + 9/500*((a : ℚ)*b) := by
  let S := (range (a+1)).filter rough
  let E := fun d : ℕ => (Ioc 0 a).filter (d ∣ ·) ×ˢ (Ioc 0 b).filter (d ∣ ·)
  have sub : ((Ioc 0 a ×ˢ Ioc 0 b).filter (survive small 1)) ⊆
      box a b ∪ S.biUnion E := by
    intro z hz
    obtain ⟨hz,_,_,hs⟩ := mem_filter.mp hz
    by_cases hc : Nat.Coprime z.1 z.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hc⟩)
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨hp,ha⟩ := mem_Ioc.mp hx
    have h₁ := Nat.gcd_dvd_left z.1 z.2
    have h₂ := Nat.gcd_dvd_right z.1 z.2
    have h₃ := Nat.gcd_pos_of_pos_left z.2 hp
    have h₄ : Nat.gcd z.1 z.2 ≠ 1 := hc
    refine mem_union_right _ (mem_biUnion.mpr ⟨Nat.gcd z.1 z.2,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hp h₁).trans ha)),
      by omega,fun p h hd => hs p h ⟨hd.trans h₁,hd.trans h₂⟩⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hx,h₁⟩,mem_filter.mpr ⟨hy,h₂⟩⟩⟩)
  have hu : ((S.biUnion E).card : ℚ) ≤ ∑ d ∈ S, ((E d).card : ℚ) := by
    exact_mod_cast (show (S.biUnion E).card ≤ ∑ d ∈ S, (E d).card from card_biUnion_le)
  have he : ∑ d ∈ S, density d ≤ (9/500 : ℚ) := by
    unfold S
    rw [sum_filter]
    exact tail_sum (a+1)
  have hl : ((S.biUnion E).card : ℚ) ≤ 9/500*((a : ℚ)*b) := by
    refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity :
      (0 : ℚ) ≤ (a : ℚ)*b)))
    rw [sum_mul]
    apply sum_le_sum
    intro d hd
    have hd' := (mem_filter.mp hd).2.1
    simp only [E,card_product,Nat.cast_mul]
    simpa only [mult,count,zero_mul,add_zero] using (mult_error a b d (by omega)).2
  unfold mult
  rw [exact_sift]
  refine le_trans ?_ (add_le_add (le_refl _) hl)
  exact_mod_cast ((card_le_card sub).trans (card_union_le _ _))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem constants :
    309/500 ≤ sift density small 1 ∧ err small 1 loss (fun _ => 0) ≤ 3/4 := by
  decide +kernel

theorem rectangle (a b : ℕ) :
    3/5*((a : ℚ)*b) - 3/4*((a : ℚ)+b) ≤ ((box a b).card : ℚ) := by
  have h := (sandwich (mult a b) loss (fun _ => 0) ((a : ℚ)*b) ((a : ℚ)+b)
    (mult_error a b) small (by decide) 1 (by decide)).1
  linarith only [h,discarded a b,
    mul_le_mul_of_nonneg_right constants.1 (by positivity : (0 : ℚ) ≤ (a : ℚ)*b),
    mul_le_mul_of_nonneg_right constants.2 (by positivity : (0 : ℚ) ≤ (a : ℚ)+b)]

#print axioms rectangle
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
