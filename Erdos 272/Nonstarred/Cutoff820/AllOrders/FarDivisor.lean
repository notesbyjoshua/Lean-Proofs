import Nonstarred.Cutoff820.AllOrders.LossChecks
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Loss

theorem far_divisor (q : Nat) (h : 6 ≤ q) : ∃ p, keep true p ∧ p ∣ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq : keep true q
    · exact ⟨q,hq,Nat.dvd_refl _⟩
    simp only [keep,↓reduceIte] at hq
    by_cases ha : 6 ∣ q
    · exact ⟨6,by decide,ha⟩
    by_cases hb : 10 ∣ q
    · exact ⟨10,by decide,hb⟩
    have hc : (12 ≤ q ∧ 2 ∣ q) ∨ (18 ≤ q ∧ 3 ∣ q) ∨ (30 ≤ q ∧ 5 ∣ q) := by omega
    have aux (d : Nat) (hd : 2 ≤ d) (hl : 6*d ≤ q) (he : d ∣ q) :
        ∃ p, keep true p ∧ p ∣ q := by
      obtain ⟨p,hp,hpq⟩ := ih (q/d) (Nat.div_lt_self (by omega) (by omega))
        ((Nat.le_div_iff_mul_le (by omega)).mpr hl)
      exact ⟨p,hp,Nat.dvd_trans hpq ⟨d,(Nat.div_mul_cancel he).symm⟩⟩
    rcases hc with ⟨hl,he⟩|⟨hl,he⟩|⟨hl,he⟩
    · exact aux 2 (by decide) hl he
    · exact aux 3 (by decide) hl he
    · exact aux 5 (by decide) hl he
#print axioms far_divisor
end Erdos272.Nonstarred.Cutoff820.AllOrders.Loss
