import Mathlib.Tactic.Linarith

namespace Erdos272.Nonstarred.Cutoff820.AllOrders

/-- Last numerical comparison of the all-orders manuscript. N is n-1.
The price and geometric estimates are hypotheses of this comparison. -/
theorem final_range {N m Q p y f D : ℕ} (hn : 819 ≤ N)
    (hmiss : 9*N^2 + 56 ≤ 200*m + 54*N)
    (hp : N*(p+y) ≤ N*(N+1) + 4*m)
    (hw : 4*Q ≤ 2*m + N)
    (price : 200*f + 28*m ≤ 200*D + 261*N + 200*(p+y) + 28*Q) :
    f < D := by
  have h₁ : 11*N^2 ≤ 250*m := by
    nlinarith only [hmiss,Nat.mul_le_mul_left N hn]
  have h₂ : 234*N^2 + 100*N + 400*m < 7*N*m := by
    have h₃ := Nat.mul_le_mul_left (7*N-400) h₁
    have e : 7*N-400+400 = 7*N := by omega
    nlinarith only [h₃,congrArg (fun t => t*m) e,congrArg (fun t => t*N^2) e,
      Nat.mul_le_mul_left (N^2) hn,Nat.mul_le_mul_left N hn,hn]
  by_contra! h
  nlinarith only [hp,h₂,Nat.mul_le_mul_left N hw,Nat.mul_le_mul_left N price,
    Nat.mul_le_mul_left N h]

#print axioms final_range
end Erdos272.Nonstarred.Cutoff820.AllOrders
