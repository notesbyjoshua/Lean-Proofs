import Nonstarred.MixedAvoiderLean.OneSided
import Nonstarred.MixedAvoiderLean.Weights

namespace Erdos272.Nonstarred

open Finset

theorem actual_one_sided_avoider_budget_from_allocation {n c L R : ℕ}
    {F : Finset (Finset ℕ)} (K : Finset ℕ) (s : ℕ → ℝ)
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hsize : n.choose 2+2 ≤ F.card)
    (hcL : c ≤ L) (hLR : L ≤ R) (hRn : R ≤ n)
    (hlarge : ∀ A ∈ F, c ∉ A → (n : ℝ)/12 < (A.card : ℝ))
    (hmin : ∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, x ≤ y) → x ∈ Icc 1 L)
    (hmax : ∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, y ≤ x) → x ∈ Icc R n)
    (hcrooked : ((nonAPAvoiders F c).card : ℝ) ≤ 105*n)
    (hs : ∀ d ∈ K, s d ≤ ((R-L : ℕ) : ℝ))
    (hcount : (F.card : ℝ) ≤ mixedAlpha*L*(n-R : ℕ)+(R-L : ℕ)*(n-R : ℕ) +
      (∑ d ∈ K, (1/(mixedAlpha*(d : ℝ)^2))*
        (mixedAlpha*c*((R-L : ℕ)-s d)+s d*(L+(R-L : ℕ))-(s d)^2/2))+
        n*tailMixedError (Real.log n)) :
    ((F.filter fun A => c ∉ A).card : ℝ) ≤ n*tailAvoiderRatio n (Real.log n) :=
  one_sided_mixed_avoider_budget K (fun d => 1/(mixedAlpha*(d : ℝ)^2)) s
    hn hF hsize hcL hLR hRn hlarge hmin hmax hcrooked hs mixed_alpha_pos.le mixed_alpha_le_1645
    (fun _ _ => div_nonneg (by norm_num) (mul_nonneg mixed_alpha_pos.le (sq_nonneg _))) (mixed_finite_weights K) hcount

#print axioms actual_one_sided_avoider_budget_from_allocation

end Erdos272.Nonstarred
