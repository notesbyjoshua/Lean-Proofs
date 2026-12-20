import Nonstarred.Cutoff820.AllOrders.FewScale
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Few

variable {n q a w X P G Y M T : ℝ}

theorem joint_real (hn : 0 < n) (hw : 0 ≤ w) (hw' : w ≤ n)
    (hx : X ≤ countV n q + n)
    (he : 4*n^2*(X+P) + 2*n^2*(w^2+(max 0 (w-q))^2) ≤
      (n-w)^2*n^2+4*(n^2-(n-w)^2)*X+4*n^3+4*n^2*w*(n-a-q)) :
    P+X ≤ countK n q a w + 2*n := by
  have h₁ : 0 ≤ n^2-(n-w)^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left hx h₁
  have h₃ : (4*n^2)*countK n q a w =
      (n-w)^2*n^2 + 4*(n^2-(n-w)^2)*countV n q +
      4*n^2*w*(n-a-q) - 2*n^2*(w^2+(max 0 (w-q))^2) := by
    unfold countK
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 4*n^2 by positivity)
  linarith only [h₂,h₃,he,mul_nonneg hn.le (sq_nonneg (n-w))]

private theorem finish (hn : 820 ≤ n)
    (h : M ≤ 4859/10000*n^2 + 11/1352*n^2 + 17/4*n) : 2*M ≤ n*(n-1) := by
  nlinarith only [h,hn,mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ n)]

set_option maxHeartbeats 900000 in
theorem few_numbers (hn : 820 ≤ n) (hl : 75*n ≤ 1000*q) (hu : 10*q ≤ 3*n)
    (ha : 0 ≤ a) (ha' : 2*a ≤ n) (hw : 0 ≤ w) (hw' : w ≤ n)
    (ht : 5*n ≤ T) (ht' : 2*q^2 ≤ T)
    (hg : G ≤ countG n q a + 11/1352*n^2)
    (hx : X ≤ countV n q+n)
    (hi : 4*n^2*(X+P) + 2*n^2*(w^2+(max 0 (w-q))^2) ≤
      (n-w)^2*n^2+4*(n^2-(n-w)^2)*X+4*n^3+4*n^2*w*(n-a-q))
    (hp : 4*(P+Y) ≤ n^2+5*n)
    (hm : M ≤ P+Y+G+X+n)
    (hj : 4*T*M ≤ 4*T*(G+n)+4*(T-5*n)*(P+X)+20*n*X+5*n^3+20*n^2+T*n) :
    2*M ≤ n*(n-1) := by
  have hn₀ : 0 < n := by linarith
  have ht₀ : 0 < T := by linarith
  let α := 5*n/T
  have hα : 0 ≤ α := by unfold α; positivity
  have hα' : α ≤ 1 := (div_le_one ht₀).mpr ht
  have h₁ : 1640*q^2*α ≤ 5*n^2 := by
    unfold α
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ht₀).mpr
    linarith only [mul_le_mul_of_nonneg_left ht' hn₀.le,
      mul_le_mul_of_nonneg_right hn (mul_nonneg hn₀.le ht₀.le)]
  apply finish hn
  rcases scaled hn₀ hl hu ha ha' hw hw' hα hα' h₁ with h|h
  · linarith only [h,hm,hg,hx,hp,hn]
  have hj' : M ≤ G+n+(1-α)*(P+X)+α*(n^2/4+X)+α*n+n/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*T by positivity)
    have he : α*T = 5*n := div_mul_cancel₀ _ ht₀.ne'
    linarith only [hj,congrArg (fun t => t*(P+X)) he,congrArg (fun t => t*X) he,
      congrArg (fun t => t*n^2) he,congrArg (fun t => t*n) he]
  have hk := joint_real hn₀ hw hw' hx hi
  linarith only [h,hg,hj',mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hα'),
    mul_le_mul_of_nonneg_left hx hα,hn₀]

#print axioms joint_real
#print axioms few_numbers
end Erdos272.Nonstarred.Cutoff820.AllOrders.Few
