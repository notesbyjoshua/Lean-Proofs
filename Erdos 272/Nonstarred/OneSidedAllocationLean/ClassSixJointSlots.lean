import Nonstarred.OneSidedAllocationLean.ClassSixRegions
import Nonstarred.MixedAvoiderLean.UnitResidues

namespace Erdos272.Nonstarred

open Finset

theorem class_six_joint_endpoint_slots {n c d a b u v : ℕ}
    {F : Finset (Finset ℕ)} {Q T : Finset (ℕ × ℕ)}
    (hd : 0 < d) (hab : a ≤ b) (huv : u ≤ v)
    (hQ : Q ⊆ gcdSlots (Ioc a b) (Ioc u v) c d)
    (hT : T ⊆ Ioc a b ×ˢ Ioc u v)
    (hpriv : ∀ p ∈ Q, ¬ CoveredByRootedAP F c {p.1,p.2})
    (hreal : ∀ p ∈ T, ∃ A ∈ F, NonemptyAP A ∧ c ∈ A ∧ p.1 ∈ A ∧ p.2 ∈ A ∧
      APWithStep A d) :
    ((Q.card : ℝ)+T.card) ≤
      (((b : ℝ)-a)/d+1)*(((v : ℝ)-u)/d+1) := by
  let X := divisibleCoordinates (Ioc a b) (offsetMagnitude c) d
  let Y := divisibleCoordinates (Ioc u v) (offsetMagnitude c) d
  have hq' : Q ⊆ X ×ˢ Y := by
    intro p hp
    obtain ⟨hprod,hg⟩ := mem_filter.mp (hQ hp)
    obtain ⟨h₁,h₂⟩ := mem_product.mp hprod
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,hg ▸ Nat.gcd_dvd_left _ _⟩,
      mem_filter.mpr ⟨h₂,hg ▸ Nat.gcd_dvd_right _ _⟩⟩
  have ht' : T ⊆ X ×ˢ Y := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hT hp)
    obtain ⟨A,_,_,hc,hx,hy,hAP⟩ := hreal p hp
    obtain ⟨r,hr⟩ := ap_step_in_one_residue hAP
    have hx' : p.1 ≡ c [MOD d] := (hr _ hx).trans (hr _ hc).symm
    have hy' : p.2 ≡ c [MOD d] := (hr _ hy).trans (hr _ hc).symm
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,offset_dvd_iff_modEq.mpr hx'⟩,
      mem_filter.mpr ⟨h₂,offset_dvd_iff_modEq.mpr hy'⟩⟩
  have hdis : Disjoint Q T := by
    rw [disjoint_left]
    intro p hp hpt
    obtain ⟨A,hA,hAP,hc,hx,hy,_⟩ := hreal p hpt
    apply hpriv p hp
    refine ⟨A,hA,hAP,?_⟩
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h := card_le_card (union_subset hq' ht')
  rw [card_union_of_disjoint hdis,card_product] at h
  have hs : ((Q.card : ℝ)+T.card) ≤ (X.card : ℝ)*Y.card := by exact_mod_cast h
  have hx := (abs_le.mp (interval_offset_rounding (c := c) hab hd)).2
  have hy := (abs_le.mp (interval_offset_rounding (c := c) huv hd)).2
  have hx' : (X.card : ℝ) ≤ (((b : ℝ)-a)/d+1) := by
    change (X.card : ℝ)-((b : ℝ)-a)/d ≤ 1 at hx
    linarith only [hx]
  have hy' : (Y.card : ℝ) ≤ (((v : ℝ)-u)/d+1) := by
    change (Y.card : ℝ)-((v : ℝ)-u)/d ≤ 1 at hy
    linarith only [hy]
  exact hs.trans (mul_le_mul hx' hy' (by positivity) (by linarith only [hx',Nat.cast_nonneg (α := ℝ) X.card]))

#print axioms class_six_joint_endpoint_slots

end Erdos272.Nonstarred
