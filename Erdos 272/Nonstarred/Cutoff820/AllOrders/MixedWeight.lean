import Nonstarred.Cutoff820.AllOrders.MixedSlots

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive

private theorem pair_identity (m : ℕ) : 2*m.choose 2 + m = m^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

private theorem rectangle {n Z m L R : ℕ} (hn : 1 ≤ n) (hz : Z ≤ n)
    (hm : m ≤ n-1) (hl : L+R+Z ≤ m+2 ∨ L*R = 0) :
    4*n^2*(L*R) ≤ (n-Z)^2*m^2 + 4*n^3 := by
  rcases hl with hl|hl
  · have he : n-Z+Z = n := Nat.sub_add_cancel hz
    have h : n*(L+R) ≤ (n-Z)*m + 2*n := by
      nlinarith only [Nat.mul_le_mul_left n hl,Nat.mul_le_mul_left Z (show m ≤ n by omega),
        congrArg (fun t => t*m) he]
    have hu : (n-Z)*m+n ≤ n^2 := by
      nlinarith only [Nat.mul_le_mul (Nat.sub_le n Z) hm,show n-1+1=n by omega]
    have hr : 4*(L*R) ≤ (L+R)^2 := by
      rcases le_total L R with h|h
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith only [Nat.zero_le (k^2)]
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith only [Nat.zero_le (k^2)]
    nlinarith only [Nat.mul_le_mul_left (n^2) hr,Nat.pow_le_pow_left h 2,
      Nat.mul_le_mul_left n hu]
  · rw [hl,mul_zero]
    exact Nat.zero_le _

set_option maxHeartbeats 800000 in
/-- Integer form of the joint bound before estimating the off-centre
intervals. The coefficient of the actual rooted count is nonnegative. -/
theorem mixed_weight {n c Z : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) :
    let X := (rootedLargeCrooked F c).card
    4*n^2*(X + (rootIntervals F c).card) ≤
      (n-Z)^2*n^2 + 4*(n^2-(n-Z)^2)*X + 4*n^3 := by
  intro X
  obtain ⟨m,L,R,hm,hl,hp',hs⟩ := mixed_slots hF hc hp
  have hn : 1 ≤ n := (mem_Icc.mp hc).1.trans (mem_Icc.mp hc).2
  have hr := rectangle hn (show Z ≤ n by omega) hm hl
  have ht : 2*(n-1).choose 2 + 2*(3*(n-1)/4) + m ≤ n^2 := by
    nlinarith only [pair_identity (n-1),show n-1+1=n by omega,
      show 4*(3*(n-1)/4) ≤ 3*(n-1) by omega,hm,hn]
  have ha : 4*X + 2*(rootIntervals F c).card + m^2 ≤ n^2 + 2*(L*R) := by
    unfold X
    have := pair_identity m
    omega
  have hb : (n-Z)^2 ≤ n^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  have he := Nat.sub_add_cancel hb
  have hcomb : 4*n^2*(X+(rootIntervals F c).card) + (n-Z)^2*m^2 ≤
      (n-Z)^2*n^2 + 4*(n^2-(n-Z)^2)*X + 4*n^2*(L*R) := by
    linarith only [Nat.mul_le_mul_left ((n-Z)^2) ha,
      Nat.mul_le_mul_left (2*(n-Z)^2+4*(n^2-(n-Z)^2)) hp',
      congrArg (fun t => t*(rootIntervals F c).card) he,
      congrArg (fun t => t*(L*R)) he,congrArg (fun t => t*X) he]
  linarith only [hcomb,hr]

#print axioms mixed_weight
end Erdos272.Nonstarred.Cutoff820.AllOrders
