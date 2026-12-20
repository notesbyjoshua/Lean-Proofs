import Nonstarred.Cutoff820.AllOrders.NormalizedChecks

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized

private theorem twice_tri (a : ℕ) : 2*(a*(a+1)/2) = a*(a+1) := by
  let b := a/2
  have he : a = b+b ∨ a = 2*b+1 := by unfold b; omega
  rcases he with h|h
  · have e : a*(a+1) = 2*(b*(a+1)) := by rw [h]; nlinarith only
    rw [e]
    omega
  · have e : a*(a+1) = 2*(a*(b+1)) := by rw [h]; nlinarith only
    rw [e]
    omega

theorem four_envelope {n : ℕ} (hn : 820 ≤ n) :
    4*fourStock n + 24 ≤ (n+1)^2 := by
  let tri := fun k : ℕ => k*(k+1)/2
  have h₁ : 2*tri (n+1-4) = (n-3)*(n-2) := by
    unfold tri
    rw [twice_tri,show n+1-4=n-3 by omega,show n-3+1=n-2 by omega]
  have h₂ := twice_tri (n/2+1-4)
  have h₃ := twice_tri ((n-1)/2+1-4)
  have h : 4*tri (n+1-4)+24 ≤
      (n+1)^2+4*tri (n/2+1-4)+4*tri ((n-1)/2+1-4) := by
    let a := n/2+1-4
    let b := (n-1)/2+1-4
    have eq : n = a+b+7 := by unfold a b; omega
    have h₄ : n-3 = a+b+4 := by omega
    have h₅ : n-2 = a+b+5 := by omega
    change 2*tri a = a*(a+1) at h₂
    change 2*tri b = b*(b+1) at h₃
    rw [h₄,h₅] at h₁
    change 4*tri (n+1-4)+24 ≤ (n+1)^2+4*tri a+4*tri b
    rw [show n+1=a+b+8 by omega] at h₁ ⊢
    have he : a = b ∨ a = b+1 := by unfold a b; omega
    rcases he with ha|ha <;> rw [ha] at h₁ h₂ ⊢ <;> nlinarith only [h₁,h₂,h₃]
  change 4*(tri (n+1-4) - tri (n/2+1-4) - tri ((n-1)/2+1-4)) + 24 ≤ _
  have := Nat.pow_le_pow_left (show 5 ≤ n+1 by omega) 2
  omega

theorem four_ratio {l n : ℕ} (hl : 820 ≤ l) (hn : l ≤ n) :
    4*fourStock n*l^2 ≤ ((l+1)^2-24)*n^2 := by
  have he : 24 ≤ (l+1)^2 := (by decide : 24 ≤ 5^2).trans
    (Nat.pow_le_pow_left (by omega : 5 ≤ l+1) 2)
  have ht : 23*(l+n) ≤ 2*l*n := by
    nlinarith only [hn,Nat.mul_le_mul_right n hl]
  have hm := Nat.mul_le_mul_right (n-l) ht
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hn
  subst n
  rw [Nat.add_sub_cancel_left] at hm
  nlinarith only [hm,Nat.mul_le_mul_right (l^2) (four_envelope (by omega : 820 ≤ l+z)),
    congrArg (fun t => t*(l+z)^2) (Nat.sub_add_cancel he)]

theorem cap_bound {b : Node} {n : ℕ} (ht : baseTest b) (hn : b.box.l ≤ n) :
    scale*fourStock n ≤ b.cap*n^2 := by
  simp only [baseTest,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hn with rfl|hl
  · exact ht.2.2.2.2.2.1
  have hm := four_ratio (by omega : 820 ≤ b.box.l+1) (show b.box.l+1 ≤ n from hl)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*(b.box.l+1)^2 from Nat.mul_pos
    (by decide) (Nat.pow_pos (Nat.succ_pos _)))
  nlinarith only [Nat.mul_le_mul_left scale hm,Nat.mul_le_mul_right (n^2) ht.2.2.2.2.2.2]

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized
