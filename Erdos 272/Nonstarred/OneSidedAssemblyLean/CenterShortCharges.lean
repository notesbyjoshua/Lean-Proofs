import Nonstarred.OneSidedAssemblyLean.ExceptionCatalogue

namespace Erdos272.Nonstarred

open Finset

theorem short_private_anchor_charge {n m v h : ℕ} {F S : Finset (Finset ℕ)}
    {C : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hC : C.card ≤ m) (B : ℕ → Finset ℕ) (hB : ∀ c ∈ C, (B c).card ≤ v)
    (c b : Finset ℕ → ℕ) (W : Finset ℕ → Finset ℕ)
    (hc : ∀ A ∈ S, c A ∈ C) (hb : ∀ A ∈ S, b A ∈ B (c A))
    (hW : ∀ A ∈ S, h+1 ≤ (W A).card)
    (hprivate : ∀ A ∈ S, ∀ x ∈ W A,
      RootPairDefect A (c A) (min (b A) x) (max (b A) x)) :
    S.card*(h+1) ≤ m*v*n := by
  classical
  let D := S.sigma W
  let T := C.sigma fun y => B y ×ˢ Icc 1 n
  have hmap : D.card ≤ T.card := by
    apply card_le_card_of_injOn (fun yz : Σ A : Finset ℕ, ℕ =>
      (⟨c yz.1,(b yz.1,yz.2)⟩ : Σ _ : ℕ, ℕ × ℕ))
    · intro yz hyz
      obtain ⟨hA,hz⟩ := mem_sigma.mp hyz
      have hp := hprivate _ hA _ hz
      have hzA : yz.2 ∈ yz.1 := by
        apply root_pair_defect_subset hp
        simp only [mem_insert,mem_singleton]
        rcases le_total (b yz.1) yz.2 with ha | ha
        · exact Or.inr (Or.inr (max_eq_right ha).symm)
        · exact Or.inr (Or.inl (min_eq_right ha).symm)
      exact mem_sigma.mpr ⟨hc _ hA,mem_product.mpr ⟨hb _ hA,
        mem_Icc.mpr (hF.1.1.1 _ (hSF hA) _ hzA)⟩⟩
    · rintro ⟨A,x⟩ hAx ⟨E,y⟩ hEy he
      obtain ⟨hA,hx⟩ := mem_sigma.mp hAx
      obtain ⟨hE,hy⟩ := mem_sigma.mp hEy
      have hec : c A = c E := congrArg Sigma.fst he
      have hebx : (b A,x) = (b E,y) := congrArg (fun p : Σ _ : ℕ, ℕ × ℕ => p.2) he
      have heb := congrArg Prod.fst hebx
      have hex := congrArg Prod.snd hebx
      have hd := hprivate A hA x hx
      have hs := root_pair_defect_subset (hprivate E hE y hy)
      have heAE := root_pair_defect_private hF.1.1 (hSF hA) (hSF hE) hd (by
        dsimp at hec heb hex
        rw [hec,heb,hex]
        exact hs)
      dsimp at hex
      change A = E at heAE
      subst E
      subst y
      rfl
  have hD : S.card*(h+1) ≤ D.card := by
    rw [card_sigma]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum hW : (∑ _ ∈ S, (h+1)) ≤ ∑ A ∈ S, (W A).card)
  have hT : T.card ≤ m*v*n := by
    rw [card_sigma]
    have hs : (∑ y ∈ C, (B y ×ˢ Icc 1 n).card) ≤ ∑ _ ∈ C, v*n := by
      apply sum_le_sum
      intro y hy
      rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.mul_le_mul_right _ (hB y hy)
    rw [sum_const,nsmul_eq_mul] at hs
    exact hs.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hC)
  exact hD.trans (hmap.trans hT)

#print axioms short_private_anchor_charge

end Erdos272.Nonstarred
