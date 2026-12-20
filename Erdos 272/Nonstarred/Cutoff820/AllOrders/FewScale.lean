import Nonstarred.Cutoff820.AllOrders.FewCover
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Few
open Finset

noncomputable def countG (n q a : ℝ) :=
  129/200*a*(n-a) + ∑ d ∈ Icc (2:ℕ) 16, armPhi q ((n-2*a)/d)
noncomputable def countV (n q : ℝ) := n*q-q^2/2
noncomputable def countK (n q a w : ℝ) :=
  n^2/4+w*(n/2-a-q)-w^2/4 + (2*w/n-(w/n)^2)*countV n q - (max 0 (w-q))^2/2

private theorem pos_scale {u : ℝ} (hu : 0 < u) (x : ℝ) :
    max 0 (u*x) = u*max 0 x := by
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hu.le h),mul_zero]
  · rw [max_eq_right h,max_eq_right (mul_nonneg hu.le h)]

private theorem phi_scale {u : ℝ} (hu : 0 < u) (q y : ℝ) :
    armPhi (u*q) (u*y) = u^2*armPhi q y := by
  unfold armPhi
  rw [← mul_sub,show u*y-2*(u*q)=u*(y-2*q) by ring,pos_scale hu,pos_scale hu]
  ring

private theorem g_scale {n u : ℝ} (hu : 0 < u) (he : B = u*n) (q a : ℝ) :
    g (u*q) (u*a) = u^2*countG n q a := by
  unfold g countG
  rw [he,mul_add (u^2),mul_sum]
  congr 1
  · ring
  apply sum_congr rfl
  intro d _
  rw [show (u*n-2*(u*a))/(d:ℝ) = u*((n-2*a)/(d:ℝ)) by ring,phi_scale hu]

private theorem cost_scale {n u : ℝ} (hu : 0 < u) (he : B = u*n) (q a w : ℝ) :
    cost (u*q) (u*a) (u*w) = u^2*countK n q a w := by
  unfold cost volume countK countV
  rw [he,show u*w-u*q = u*(w-q) by ring,pos_scale hu,
      show 2*(u*w) = u*(2*w) by ring,mul_div_mul_left _ _ hu.ne',mul_div_mul_left _ _ hu.ne']
  ring

theorem scaled {n q a w α : ℝ} (hn : 0 < n) (hl : 75*n ≤ 1000*q) (hu : 10*q ≤ 3*n)
    (ha : 0 ≤ a) (ha' : 2*a ≤ n) (hw : 0 ≤ w) (hw' : w ≤ n)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (ht : 1640*q^2*α ≤ 5*n^2) :
    countG n q a + (n^2/4+countV n q) ≤ 4859/10000*n^2 ∨
    countG n q a + (1-α)*countK n q a w + α*(n^2/4+countV n q) ≤ 4859/10000*n^2 := by
  let u := B/n
  have hB := B_pos
  have h : 0 < u := div_pos hB hn
  have he : B = u*n := (div_mul_cancel₀ _ hn.ne').symm
  have hh := comparison (s := u*q) (x := u*a) (w := u*w)
    (by rw [he]; linarith only [mul_le_mul_of_nonneg_left hl h.le])
    (by rw [he]; linarith only [mul_le_mul_of_nonneg_left hu h.le])
    (mul_nonneg h.le ha)
    (by rw [he]; linarith only [mul_le_mul_of_nonneg_left ha' h.le])
    (mul_nonneg h.le hw) (by rw [he]; exact mul_le_mul_of_nonneg_left hw' h.le)
    hα hα' (by rw [he]; linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg u)])
  have hb : base (u*q) = u^2*(n^2/4+countV n q) := by
    unfold base volume countV
    rw [he]
    ring
  unfold Pass at hh
  rw [g_scale h he,hb,cost_scale h he,he] at hh
  rcases hh with h₁|h₁
  · left
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
    linarith only [h₁]
  · right
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
    linarith only [h₁]

#print axioms scaled
end Erdos272.Nonstarred.Cutoff820.AllOrders.Few
