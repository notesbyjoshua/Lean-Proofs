import Nonstarred.Cutoff820.AllOrders.Enclosure
import Nonstarred.Cutoff820.AllOrders.DoubleStep
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n c : ℕ} {F C Q : Finset (Finset ℕ)}

theorem outside_stock (Q : Finset (Finset ℕ)) (hF : Admissible n F) (hC : C ⊆ crookedMembers F)
    (hsize : ∀ A ∈ C, 4 ≤ A.card) :
    (∑ A ∈ C, (deficiencies A c \ Q).card) + ((coveredPairs n c F \ Q)).card ≤
    (missing (noncentralGround n c) (edges F (noncentralGround n c) c) \ Q).card := by
  let U := noncentralGround n c
  let M := missing U (edges F U c)
  have hf : C ⊆ F := hC.trans (filter_subset _ _)
  have h : (C.sigma (fun A => deficiencies A c \ Q)).card ≤ ((M \ Q) \ (coveredPairs n c F \ Q)).card := by
    apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, Finset ℕ => p.2)
    · rintro ⟨A,e⟩ hp
      obtain ⟨ha,he⟩ := mem_sigma.mp hp
      change A ∈ C at ha
      change e ∈ deficiencies A c \ Q at he
      obtain ⟨he,hout⟩ := mem_sdiff.mp he
      obtain ⟨he,ht⟩ := mem_filter.mp he
      have hsub : A.erase c ⊆ U := by
        intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        exact mem_erase.mpr ⟨hne,mem_Icc.mpr (hF.1.1.1 A (hf ha) x hx)⟩
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨powersetCard_mono hsub he,?_⟩,hout⟩,?_⟩
      · intro hedge
        have heq := intrinsic_private hF (hf ha)
          (show insert c e ∈ F from (mem_filter.mp hedge).2) ht (Subset.refl _)
        have h₁ := hsize A ha
        rw [heq,(mem_powersetCard.mp (mem_filter.mp ht).1).2] at h₁
        omega
      · intro hcov
        obtain ⟨_,P,hp,hap,hs⟩ := mem_filter.mp (mem_sdiff.mp hcov).1
        have heq := intrinsic_private hF (hf ha) hp ht hs
        exact (mem_filter.mp (hC ha)).2 (heq.symm ▸ hap)
    · rintro ⟨A,e⟩ hp ⟨B,f⟩ hq h'
      change e = f at h'
      subst f
      obtain ⟨ha,he⟩ := mem_sigma.mp hp
      obtain ⟨hb,hb'⟩ := mem_sigma.mp hq
      have eq : A = B := intrinsic_private hF (hf ha) (hf hb) (mem_filter.mp (mem_sdiff.mp he).1).2
        (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hb').1).2).1).1
      subst B
      rfl
  rw [card_sigma] at h
  exact (Nat.add_le_add_right h _).trans (card_sdiff_add_card_eq_card
    (show (coveredPairs n c F \ Q) ⊆ M \ Q from fun _ h =>
      mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩)).le

noncomputable def absentEnclosures (F Q : Finset (Finset ℕ)) :=
  Q.filter fun e => ¬ ∃ x y : ℕ, x < y ∧ e = {x,y} ∧ Icc x y ∈ F

theorem compensated_budget (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hC : C ⊆ crookedMembers F) (hs : ∀ A ∈ C, 4 ≤ A.card)
    (hr : ∀ A ∈ C, c ∈ A) (hq : Q ⊆ enclosures F (noncentralGround n c) c) :
    2*C.card + (coveredPairs n c F \ Q).card ≤
      (missing (noncentralGround n c) (edges F (noncentralGround n c) c) \ Q).card +
      3*(n-1)/4 + 2*(absentEnclosures F Q).card := by
  let H := absentEnclosures F Q
  have hf : C ⊆ F := hC.trans (filter_subset _ _)
  have bound : (C.sigma fun A => deficiencies A c ∩ H).card ≤ H.card := by
    apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, Finset ℕ => p.2)
    · intro p hp
      exact (mem_inter.mp (mem_sigma.mp hp).2).2
    · rintro ⟨A,e⟩ hp ⟨B,f⟩ ht eq
      change e = f at eq
      subst f
      obtain ⟨ha,he⟩ := mem_sigma.mp hp
      obtain ⟨hb,hb'⟩ := mem_sigma.mp ht
      have heq : A = B := intrinsic_private hF (hf ha) (hf hb)
        (mem_filter.mp (mem_inter.mp he).1).2
        (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp (mem_inter.mp hb').1).2).1).1
      subst B
      rfl
  rw [card_sigma] at bound
  have row (A) (ha : A ∈ C) :
      2 ≤ (deficiencies A c \ Q).card + (if (deficiencies A c).card = 1 then 1 else 0) +
        2*(deficiencies A c ∩ H).card := by
    by_cases h : (deficiencies A c ∩ Q).Nonempty
    · obtain ⟨e,he⟩ := h
      obtain ⟨he,hq'⟩ := mem_inter.mp he
      by_cases hh : e ∈ H
      · have := card_pos.mpr (show (deficiencies A c ∩ H).Nonempty from
          ⟨e,mem_inter.mpr ⟨he,hh⟩⟩)
        omega
      obtain ⟨x,y,hxy,rfl,hi⟩ := not_not.mp (fun h => hh (mem_filter.mpr ⟨hq',h⟩) :
        ¬ ¬ ∃ x y : ℕ, x < y ∧ e = {x,y} ∧ Icc x y ∈ F)
      have hl := (enclosure_compensation hF (hf ha) he hxy (hq hq') hi).trans
        (card_le_card (sdiff_subset_sdiff (Subset.refl _) hq))
      omega
    · have eq : deficiencies A c \ Q = deficiencies A c := by
        ext e
        exact ⟨fun he => (mem_sdiff.mp he).1,fun he =>
          mem_sdiff.mpr ⟨he,fun h' => h ⟨e,mem_inter.mpr ⟨he,h'⟩⟩⟩⟩
      have := card_pos.mpr (has_deficiency (mem_filter.mp (hC ha)).2 (hr A ha))
      rw [eq]
      split <;> omega
  have h := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,sum_add_distrib,sum_boole,
    Nat.cast_id,← mul_sum] at h
  have h₁ := outside_stock (c := c) Q hF hC hs
  have h₂ := single_bound hF hc hC hs hr
  unfold singles at h₂
  change _ ≤ _ + _ + 2*H.card
  omega

#print axioms compensated_budget
end Erdos272.Nonstarred.Cutoff820.AllOrders
