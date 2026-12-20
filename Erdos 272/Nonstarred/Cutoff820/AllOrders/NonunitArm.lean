import Nonstarred.Cutoff820.AllOrders.ArmStep
import Nonstarred.Cutoff820.AllOrders.ArmSeries
import Nonstarred.Cutoff820.AllOrders.FewBudget

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

theorem nonunit_arm {n s c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hl : 77*n < 1000*s) (_hu : 10*s < 3*n) :
    let a : ℝ := ↑(min (c-1) (n-c))
    let q : ℝ := ↑(s-1)
    let φ := fun y : ℝ => (max 0 (y-q))^2/2 - (max 0 (y-2*q))^2/4
    ((nonunitRows F).card : ℝ) ≤
      129/200*a*(n-a) +
      (∑ d ∈ Icc (2:ℕ) 16, φ (((n:ℝ)-2*a)/(d:ℝ))) + 11/1352*(n:ℝ)^2 := by
  intro a q φ
  obtain ⟨hc,hcore⟩ := mem_shortCore.mp hc
  let D := Icc 2 ((n-1)/2)
  let G := fun d => (nonunitRows F).filter (fun A => APWithStep A d)
  have hcov : nonunitRows F ⊆ D.biUnion G := by
    intro A ha
    obtain ⟨hf,hsize,⟨b,d,k,hd,hk,h⟩,hi⟩ := mem_filter.mp ha
    have he : A = (range k).image (fun i => b+i*d) := by
      ext t
      simp only [h,mem_image,mem_range]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    have h₃ : 3 ≤ k := hsize.trans (by rw [he]; exact card_image_le.trans_eq (card_range k))
    have hd₂ : 2 ≤ d := by
      apply le_of_not_gt
      intro hlt
      have : d = 1 := by omega
      subst d
      apply hi
      refine mem_filter.mpr ⟨hf,b,b+k-1,?_⟩
      ext x
      rw [h,mem_Icc]
      simp only [mul_one]
      constructor
      · rintro ⟨i,hj,rfl⟩
        omega
      · intro hx
        exact ⟨x-b,by omega,by omega⟩
    have hx := (hF.1.1.1 _ hf _ ((h _).mpr ⟨0,hk,rfl⟩)).1
    have hy := (hF.1.1.1 _ hf _ ((h _).mpr ⟨2,h₃,rfl⟩)).2
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd₂,by omega⟩,mem_filter.mpr ⟨ha,b,k,hk,h⟩⟩
  have hstep (d) (hd : d ∈ D) :
      ((G d).card:ℝ) ≤ a*(n-a)/(d:ℝ)^2 + (n:ℝ)/d + 1 +
        if d ≤ 16 then φ (((n:ℝ)-2*a)/d) else 0 := by
    have hd₀ : 0 < d := (show 0 < 2 by decide).trans_le (mem_Icc.mp hd).1
    have hsf : G d ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    have hmin (A) (ha : A ∈ G d) (ho : c ∉ A) : s-1+1 ≤ A.card := by
      have := mt (hcore A (hsf ha)) ho
      omega
    have h := arm_step (q := s-1) hF hc hd₀ hsf (fun _ ha => (mem_filter.mp ha).2) hmin
    split
    · exact h
    next hgt =>
      have hq : (n:ℝ) ≤ 17*q := by
        unfold q
        exact_mod_cast (show n ≤ 17*(s-1) by omega)
      have h₁ : (17:ℝ) ≤ d := by exact_mod_cast (show 17 ≤ d by omega)
      have hq₀ : 0 ≤ q := Nat.cast_nonneg _
      have ha : 0 ≤ a := Nat.cast_nonneg _
      have hi : ((n:ℝ)-2*a)/d ≤ q := by
        apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
        nlinarith
      have hz : armPhi q (((n:ℝ)-2*a)/d) = 0 := by
        unfold armPhi
        rw [max_eq_left (sub_nonpos.mpr hi),max_eq_left (by linarith : ((n:ℝ)-2*a)/d-2*q ≤ 0)]
        norm_num
      rw [← hz]
      exact h
  have hs := sum_le_sum hstep
  have he : D.filter (fun d => d ≤ 16) = Icc (2:ℕ) 16 := by
    ext d
    simp only [D,mem_filter,mem_Icc]
    omega
  rw [sum_add_distrib,← sum_filter,he] at hs
  have hh : ((nonunitRows F).card:ℝ) ≤ ∑ d ∈ D, ((G d).card:ℝ) := by
    exact_mod_cast ((card_le_card hcov).trans card_biUnion_le)
  have ha : a ≤ n := by unfold a; exact_mod_cast (show min (c-1) (n-c) ≤ n by omega)
  have hb := arm_series (A := a*(n-a)) hn (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha))
  apply (hh.trans hs).trans
  rw [add_right_comm (129/200*a*(n-a)),mul_assoc (129/200) a]
  exact add_le_add hb le_rfl

#print axioms nonunit_arm
end Erdos272.Nonstarred.Cutoff820.AllOrders
