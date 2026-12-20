import Nonstarred.Cutoff820.AllOrders.Intrinsic
import Nonstarred.Cutoff820.AllOrders.TripleStock
import Nonstarred.Cutoff820.AllOrders.Clipped
import Nonstarred.RefinedTailLean.CenterSelection

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {F C : Finset (Finset ℕ)} {n : ℕ}

/-- Subtract every non-AP triple already covered by a genuine row. -/
noncomputable def occupied (n : ℕ) (F : Finset (Finset ℕ)) :=
  (available n).filter (fun t => ∃ P ∈ F, NonemptyAP P ∧ t ⊆ P)

theorem intrinsic_private (hF : Admissible n F) {A B t : Finset ℕ}
    (ha : A ∈ F) (hb : B ∈ F) (ht : t ∈ intrinsic A) (hs : t ⊆ B) : A = B := by
  by_contra h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
  exact h₂ _ inter_subset_left (hF.1.1.2 A ha B hb h)
    (subset_inter (mem_powersetCard.mp h₁).1 hs)

theorem family_stock (hF : Admissible n F) (hc : C ⊆ F) :
    (∑ A ∈ C, (intrinsic A).card) + (occupied n F).card + (n-1)^2/4 ≤ n.choose 3 := by
  have h : (C.sigma intrinsic).card ≤ (available n \ occupied n F).card := by
    apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, Finset ℕ => p.2)
    · rintro ⟨A,t⟩ hp
      obtain ⟨ha,ht⟩ := mem_sigma.mp hp
      obtain ⟨hs,hn⟩ := mem_filter.mp ht
      have hta := (mem_powersetCard.mp hs).1
      have hu : A ⊆ Icc 1 n := fun z hz => mem_Icc.mpr (hF.1.1.1 A (hc ha) z hz)
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨powersetCard_mono hu hs,
        fun hap => hn t hta hap (Subset.refl _)⟩,?_⟩
      intro he
      obtain ⟨_,P,hp,hap,htp⟩ := mem_filter.mp he
      have eq := intrinsic_private hF (hc ha) hp ht htp
      subst P
      exact hn _ (Subset.refl _) hap hta
    · rintro ⟨A,t⟩ hp ⟨B,u⟩ hq he
      change t = u at he
      subst u
      obtain ⟨ha,ht⟩ := mem_sigma.mp hp
      obtain ⟨hb,hu⟩ := mem_sigma.mp hq
      have eq := intrinsic_private hF (hc ha) (hc hb) ht (mem_powersetCard.mp (mem_filter.mp hu).1).1
      change A = B at eq
      subst B
      rfl
  rw [card_sigma] at h
  have hh := card_sdiff_add_card_eq_card (show occupied n F ⊆ available n from filter_subset _ _)
  have := available_bound n
  omega

noncomputable def deficit (A : Finset ℕ) := A.card-longest A

def consecutiveFee (b i : ℕ) := (b-1)*(i-1)+1

theorem fee_lower {A : Finset ℕ} (ha : ¬NonemptyAP A) {b : ℕ} (hb : 2 ≤ b)
    (hsize : b ≤ A.card) (j : ℕ) :
    1 ≤ deficit A ∧ consecutiveFee b (min (deficit A) j) ≤ (intrinsic A).card := by
  have hl : longest A < A.card := by
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < A.card by change 0 < A.card; omega)).mpr
    intro P hp
    obtain ⟨hs,hap⟩ := mem_filter.mp hp
    exact card_lt_card ⟨mem_powerset.mp hs,fun h =>
      ha (by rwa [eq_of_subset_of_card_le h (card_le_card (mem_powerset.mp hs))])⟩
  have hd : 1 ≤ deficit A := by unfold deficit; omega
  refine ⟨hd,?_⟩
  have h := consecutive_price A
  change (A.card-1)*deficit A ≤ _ at h
  rw [show deficit A = deficit A-1+1 by omega,Nat.mul_add,mul_one] at h
  unfold consecutiveFee
  have hh := Nat.mul_le_mul (show b-1 ≤ A.card-1 by omega)
    (show min (deficit A) j - 1 ≤ deficit A-1 by omega)
  omega

theorem family_price (hF : Admissible n F) (hc : C ⊆ crookedMembers F)
    (E : Finset (Finset ℕ)) {b : ℕ} (hb : 2 ≤ b)
    (hsize : ∀ A ∈ C, A ∉ E → b ≤ A.card) (j : ℕ) :
    consecutiveFee b j * C.card ≤
      (n.choose 3 - ((occupied n F).card + (n-1)^2/4)) + consecutiveFee b j * E.card +
      ∑ i ∈ Ico 1 j, (consecutiveFee b (i+1)-consecutiveFee b i) *
        ((C \ E).filter (fun A => deficit A ≤ i)).card := by
  have hs := family_stock hF (hc.trans (filter_subset _ _))
  have hm : Monotone (consecutiveFee b) := by
    intro i k h
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h 1)) 1
  exact clipped_count C E deficit (fun A => (intrinsic A).card) (consecutiveFee b)
    (fun i => ((C \ E).filter (fun A => deficit A ≤ i)).card) 0 j _ _ hm le_rfl
    (by change (∑ A ∈ C, (intrinsic A).card) ≤ _; omega) (fun _ _ _ => Nat.zero_le _)
    (fun A ha he => fee_lower (mem_filter.mp (hc ha)).2 hb (hsize A ha he) j)
    (fun _ _ => le_rfl)

#print axioms family_stock
#print axioms family_price
end Erdos272.Nonstarred.Cutoff820.AllOrders
