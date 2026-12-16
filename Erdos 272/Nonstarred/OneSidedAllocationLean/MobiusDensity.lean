import Nonstarred.OneSidedAllocationLean.MobiusRectangle
import Nonstarred.MixedAvoiderLean.ClassSix
import Nonstarred.MixedAvoiderLean.RoundingSum

namespace Erdos272.Nonstarred

open Finset ArithmeticFunction

private theorem series_at_two (f : ℕ → ℝ) :
    LSeries (fun k => (f k : ℂ)) 2 = ((∑' k, f k/(k : ℝ)^2 : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_two]
  push_cast
  rfl

theorem mobius_square_density :
    (∑' k : ℕ, (moebius k : ℝ)/(k : ℝ)^2) = 1/mixedAlpha := by
  have h := LSeries_one_mul_Lseries_moebius (s := 2) (by norm_num)
  have h₁ : LSeries (fun _ : ℕ => (1 : ℂ)) 2 = (mixedAlpha : ℂ) := by
    simpa only [Complex.ofReal_one,mixedAlpha] using series_at_two (fun _ => 1)
  have h₂ : LSeries (fun k : ℕ => (moebius k : ℂ)) 2 =
      ((∑' k : ℕ, (moebius k : ℝ)/(k : ℝ)^2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_intCast] using series_at_two (fun k => (moebius k : ℝ))
  change LSeries (fun _ : ℕ => (1 : ℂ)) 2 *
    LSeries (fun k : ℕ => (moebius k : ℂ)) 2 = 1 at h
  rw [h₁,h₂,← Complex.ofReal_mul,← Complex.ofReal_one,Complex.ofReal_inj] at h
  apply (eq_div_iff mixed_alpha_pos.ne').2
  rw [mul_comm]
  exact h

private theorem abs_mobius_real (k : ℕ) : |(moebius k : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := k))

private theorem reciprocal_square_tail_finite {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) :
    (∑ k ∈ Icc (m+1) b, (1 : ℝ)/(k : ℝ)^2) ≤ 1/(m : ℝ)-1/(b : ℝ) := by
  induction b, hmb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hI : Icc (m+1) (b+1) = insert (b+1) (Icc (m+1) b) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    rw [hI,sum_insert (by simp)]
    have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hp : 0 < (b : ℝ)*(b+1) := by positivity
    have h := one_div_le_one_div_of_le hp
      (show (b : ℝ)*(b+1) ≤ ((b : ℝ)+1)^2 by nlinarith)
    have he : 1/((b : ℝ)*(b+1)) = 1/(b : ℝ)-1/((b : ℝ)+1) := by field_simp <;> ring
    rw [he] at h
    push_cast
    linarith only [h,ih]

private theorem absolute_square_summable :
    Summable fun k : ℕ => |(moebius k : ℝ)/(k : ℝ)^2| := by
  have hs : Summable fun k : ℕ => (1 : ℝ)/(k : ℝ)^2 := by
    simpa only [one_div] using (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  apply hs.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro k
  rw [abs_div,abs_of_nonneg (sq_nonneg (k : ℝ))]
  exact div_le_div_of_nonneg_right (abs_mobius_real k) (sq_nonneg (k : ℝ))

theorem finite_mobius_square_density_upper {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ Icc 1 m, (moebius k : ℝ)/(k : ℝ)^2) ≤ 1/mixedAlpha+1/(m : ℝ) := by
  let f := fun k : ℕ => (moebius k : ℝ)/(k : ℝ)^2
  have hs : Summable f := absolute_square_summable.of_abs
  have hz : f 0 = 0 := by simp [f]
  have hsplit := hs.sum_add_tsum_compl (s := Icc 1 m)
  have habs : (∑' k : {k // k ∉ Icc 1 m}, |f k|) ≤ 1/(m : ℝ) := by
    have ht := absolute_square_summable.subtype (fun k => k ∉ Icc 1 m)
    apply ht.tsum_le_of_sum_le
    intro U
    let V := U.image Subtype.val
    let b := max m (V.sup _root_.id)
    have he : (∑ k ∈ U, |f k|) = ∑ k ∈ V, |f k| := by
      rw [sum_image (by intro x _ y _ he; exact Subtype.ext he)]
    change (∑ k ∈ U, |f k.val|) ≤ _
    rw [he]
    have hzero : (∑ k ∈ V, |f k|) = ∑ k ∈ V.erase 0, |f k| := by
      by_cases h : 0 ∈ V
      · simpa only [hz, abs_zero, add_zero] using (sum_erase_add V (fun k => |f k|) h).symm
      · rw [erase_eq_of_not_mem h]
    rw [hzero]
    have hsub : V.erase 0 ⊆ Icc (m+1) b := by
      intro k hk
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      have hlo : m < j.val := by
        have h := j.property
        simp only [mem_Icc,not_and] at h
        have := h (Nat.pos_of_ne_zero hne)
        omega
      exact mem_Icc.mpr ⟨hlo,(le_sup (f := _root_.id) (mem_image.mpr ⟨j,hj,rfl⟩)).trans (le_max_right _ _)⟩
    have hpoint (k : ℕ) : |f k| ≤ (1 : ℝ)/(k : ℝ)^2 := by
      dsimp [f]
      rw [abs_div,abs_of_nonneg (sq_nonneg (k : ℝ))]
      exact div_le_div_of_nonneg_right (abs_mobius_real k) (sq_nonneg (k : ℝ))
    calc
      _ ≤ ∑ k ∈ V.erase 0, (1 : ℝ)/(k : ℝ)^2 := sum_le_sum (fun k _ => hpoint k)
      _ ≤ ∑ k ∈ Icc (m+1) b, (1 : ℝ)/(k : ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := (reciprocal_square_tail_finite hm (le_max_left _ _)).trans
        (sub_le_self _ (by positivity))
  have hlower : -(1/(m : ℝ)) ≤ ∑' k : {k // k ∉ Icc 1 m}, f k := by
    have ht := (absolute_square_summable.subtype (fun k => k ∉ Icc 1 m)).neg
    have hb := ht.tsum_le_tsum (fun (k : {k // k ∉ Icc 1 m}) => neg_abs_le (f k.val)) (hs.subtype _)
    rw [tsum_neg] at hb
    linarith only [habs,hb]
  have htotal : (∑' k, f k) = 1/mixedAlpha := mobius_square_density
  change (∑ k ∈ Icc 1 m, f k) ≤ _
  change (∑ k ∈ Icc 1 m, f k)+(∑' k : {k // k ∉ Icc 1 m}, f k.val) =
    ∑' k, f k at hsplit
  rw [htotal] at hsplit
  linarith only [hsplit,hlower]

#print axioms mobius_square_density
#print axioms finite_mobius_square_density_upper

end Erdos272.Nonstarred
