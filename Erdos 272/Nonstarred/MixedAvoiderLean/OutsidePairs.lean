import Nonstarred.RefinedTailLean.Mixed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Cast

namespace Erdos272.Nonstarred

open Finset

theorem outside_hitting_pairs_count {I O B : Finset ℕ} {Q : Finset (Finset ℕ)}
    (hQ : Q ⊆ (I ∪ O).powersetCard 2)
    (hhit : ∀ S ∈ Q, (S ∩ B).Nonempty)
    (hout : ∀ S ∈ Q, ¬ S ⊆ I) :
    Q.card ≤ (I∩B).card*(O\B).card + I.card*(O∩B).card +
      (O∩B).card*(O\B).card + (O∩B).card.choose 2 := by
  let C := I∩B
  let D := O∩B
  let V := O\B
  let asPair := fun w : ℕ × ℕ => ({w.1,w.2} : Finset ℕ)
  let A₁ := (C ×ˢ V).image asPair
  let A₂ := (I ×ˢ D).image asPair
  let A₃ := (D ×ˢ V).image asPair
  let A₄ := D.powersetCard 2
  have cover : Q ⊆ A₁∪A₂∪A₃∪A₄ := by
    intro S hS
    obtain ⟨hground,hcard⟩ := mem_powersetCard.mp (hQ hS)
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hcard
    have hx : x ∈ ({x,y} : Finset ℕ) := by simp
    have hy : y ∈ ({x,y} : Finset ℕ) := by simp
    have hb : x ∈ B ∨ y ∈ B := by
      obtain ⟨z,hz⟩ := hhit _ hS
      obtain ⟨hzS,hzB⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzS with rfl | hzS
      · exact Or.inl hzB
      · exact Or.inr (mem_singleton.mp hzS ▸ hzB)
    have hcase {a b : ℕ} (ha : a ∈ O) (hbI : b ∈ I ∪ O)
        (hmeet : a ∈ B ∨ b ∈ B) (hne : a ≠ b) : ({a,b} : Finset ℕ) ∈ A₁∪A₂∪A₃∪A₄ := by
      rcases mem_union.mp hbI with hbI | hbO
      · by_cases haB : a ∈ B
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hbI,mem_inter.mpr ⟨ha,haB⟩⟩,pair_comm _ _⟩)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_image.mpr ⟨(b,a),mem_product.mpr
              ⟨mem_inter.mpr ⟨hbI,hmeet.resolve_left haB⟩,mem_sdiff.mpr ⟨ha,haB⟩⟩,pair_comm _ _⟩)))
      · by_cases haB : a ∈ B
        · by_cases hbB : b ∈ B
          · apply mem_union_right _
            refine mem_powersetCard.mpr ⟨?_,card_pair hne⟩
            intro u hu
            rcases mem_insert.mp hu with rfl | hu
            · exact mem_inter.mpr ⟨ha,haB⟩
            · exact (mem_singleton.mp hu).symm ▸ mem_inter.mpr ⟨hbO,hbB⟩
          · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
              ⟨(a,b),mem_product.mpr ⟨mem_inter.mpr ⟨ha,haB⟩,mem_sdiff.mpr ⟨hbO,hbB⟩⟩,rfl⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
            ⟨(b,a),mem_product.mpr ⟨mem_inter.mpr ⟨hbO,hmeet.resolve_left haB⟩,
              mem_sdiff.mpr ⟨ha,haB⟩⟩,pair_comm _ _⟩))
    by_cases hxI : x ∈ I
    · have hyO : y ∈ O := (mem_union.mp (hground hy)).resolve_left (fun hyI =>
        hout _ hS (by simp [insert_subset_iff,hxI,hyI]))
      rw [pair_comm]
      exact hcase hyO (hground hx) hb.symm hxy.symm
    · exact hcase ((mem_union.mp (hground hx)).resolve_left hxI) (hground hy) hb hxy
  have h₁ : A₁.card ≤ C.card*V.card := card_image_le.trans_eq (card_product C V)
  have h₂ : A₂.card ≤ I.card*D.card := card_image_le.trans_eq (card_product I D)
  have h₃ : A₃.card ≤ D.card*V.card := card_image_le.trans_eq (card_product D V)
  have h₄ : A₄.card = D.card.choose 2 := card_powersetCard _ _
  have ht := (card_le_card cover).trans (card_union_le (A₁∪A₂∪A₃) A₄)
  have ht' := card_union_le (A₁∪A₂) A₃
  have ht'' := card_union_le A₁ A₂
  change Q.card ≤ C.card*V.card + I.card*D.card + D.card*V.card + D.card.choose 2
  omega

theorem outside_hitting_pairs_real {I O B : Finset ℕ} {Q : Finset (Finset ℕ)}
    (hQ : Q ⊆ (I ∪ O).powersetCard 2)
    (hhit : ∀ S ∈ Q, (S ∩ B).Nonempty)
    (hout : ∀ S ∈ Q, ¬ S ⊆ I) :
    let T : ℝ := I.card
    let U : ℝ := O.card
    let a : ℝ := (I∩B).card
    let b : ℝ := (O∩B).card
    (Q.card : ℝ) ≤ a*U+b*T-a*b+b*U-b^2/2 := by
  dsimp only
  have hc : ((O\B).card : ℝ)+((O∩B).card : ℝ) = (O.card : ℝ) := by
    exact_mod_cast (card_sdiff_add_card_inter O B)
  have hd := outside_hitting_pairs_count hQ hhit hout
  have he : (Q.card : ℝ) ≤
      ((I∩B).card : ℝ)*((O\B).card : ℝ) + (I.card : ℝ)*((O∩B).card : ℝ) +
        ((O∩B).card : ℝ)*((O\B).card : ℝ) + (((O∩B).card.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hd
  have hf {m : ℕ} : (m.choose 2 : ℝ) ≤ (m : ℝ)^2/2 := by
    rw [Nat.cast_choose_two]
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  rw [show ((O\B).card : ℝ) = (O.card : ℝ)-((O∩B).card : ℝ) by linarith] at he
  nlinarith only [he,hf (m := (O∩B).card)]

theorem outside_hitting_pair_residue_error {T U a b k : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hb : 0 ≤ b) (hbU : b ≤ U) (hk : 1 ≤ k)
    (ha' : a ≤ T/k+2) (hb' : b ≤ U/k+2) :
    a*U+b*T-a*b+b*U-b^2/2 ≤
      (1/k-1/(2*k^2))*(2*T*U+U^2)+2*(T+U)+2*U := by
  have hk' : 0 < k := by linarith
  let a₀ := T/k
  let b₀ := U/k
  have ha₀ : 0 ≤ a₀ := by positivity
  have hb₀ : 0 ≤ b₀ := by positivity
  have ha₀T : a₀ ≤ T := (div_le_self hT hk)
  have hb₀U : b₀ ≤ U := (div_le_self hU hk)
  have h₁ := mul_le_mul_of_nonneg_right (show a-a₀ ≤ 2 by dsimp [a₀]; linarith)
    (sub_nonneg.mpr hbU)
  have h₂ := mul_le_mul_of_nonneg_right (show b-b₀ ≤ 2 by dsimp [b₀]; linarith)
    (sub_nonneg.mpr ha₀T)
  have h₃ := mul_le_mul_of_nonneg_right (show b-b₀ ≤ 2 by dsimp [b₀]; linarith)
    (show 0 ≤ U-(b+b₀)/2 by linarith)
  have he : a₀*U+b₀*T-a₀*b₀+b₀*U-b₀^2/2 =
      (1/k-1/(2*k^2))*(2*T*U+U^2) := by
    dsimp [a₀,b₀]
    ring
  nlinarith only [h₁,h₂,h₃,he,hb,ha₀,hb₀]

#print axioms outside_hitting_pairs_count
#print axioms outside_hitting_pair_residue_error

end Erdos272.Nonstarred
