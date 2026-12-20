import Nonstarred.Cutoff820.AllOrders.AreaScale

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
variable {N L Z s t K v q J A X : ℝ}

/-- The first excess already subtracts N(N+1)/2. J is the sum of the
additional contributions, with the rooted rectangles charged separately. -/
noncomputable def firstExcess (N s X J : ℝ) :=
  329/200*X + 8/819*N^2 + J + s*N - s^2/2 + 7/2*N - N^2/2

/-- Here A is the nonunit omitter stock, Q is four times the enclosure
bound, and v is the parity coefficient in hundredths. -/
noncomputable def secondExcess (N L s Q A t K v : ℝ) :=
  A + (3*N-L) + K/100*N + t/100*(5/4*N+Q/4-(N-s)^2/2) +
    v/100*(N+(N-L)^2/16-N^2/8)

noncomputable def enclosureCost (N L Z s : ℝ) :=
  min (2*(squarePos (N-L-s) - squarePos (Z-s) - squarePos (N-L-Z-s)))
    (squarePos (N-s-L))

theorem scale_enclosure (hq : 0 ≤ q) (N L Z s : ℝ) :
    enclosureCost (q*N) (q*L) (q*Z) (q*s) = q^2*enclosureCost N L Z s := by
  unfold enclosureCost
  rw [mul_min_of_nonneg _ _ (sq_nonneg q)]
  rw [show q*N-q*L-q*s = q*(N-L-s) by ring,
      show q*Z-q*s = q*(Z-s) by ring,
      show q*N-q*L-q*Z-q*s = q*(N-L-Z-s) by ring,
      show q*N-q*s-q*L = q*(N-s-L) by ring]
  simp only [squarePos_scale hq]
  congr 1
  ring

theorem scale_first (hN : 0 ≤ N) (hq : 0 ≤ q) (hu : q ≤ 1) (hJ : q^2*J ≤ A)
    (s X : ℝ) :
    q^2 * firstExcess N s X J ≤ firstExcess (q*N) (q*s) (q^2*X) A := by
  have h : q^2 ≤ q := by nlinarith only [mul_le_mul_of_nonneg_left hu hq]
  unfold firstExcess
  linarith only [hJ,mul_le_mul_of_nonneg_right h hN]

theorem scale_second (hN : 0 ≤ N) (hL : L ≤ N) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hv : 0 ≤ v) (hq : 0 ≤ q) (hu : q ≤ 1) (hA : q^2*J ≤ A) (s Z : ℝ) :
    q^2 * secondExcess N L s (enclosureCost N L Z s) J t K v ≤
      secondExcess (q*N) (q*L) (q*s) (enclosureCost (q*N) (q*L) (q*Z) (q*s)) A t K v := by
  rw [scale_enclosure hq]
  have h : q^2 ≤ q := by nlinarith only [mul_le_mul_of_nonneg_left hu hq]
  have h₁ := mul_le_mul_of_nonneg_right h hN
  have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ 3*N-L by linarith)
  unfold secondExcess
  linarith only [hA,h₂,mul_le_mul_of_nonneg_left h₁ ht,mul_le_mul_of_nonneg_left h₁ hK,
    mul_le_mul_of_nonneg_left h₁ hv]

#print axioms scale_enclosure
#print axioms scale_first
#print axioms scale_second
end Erdos272.Nonstarred.Cutoff820.AllOrders
