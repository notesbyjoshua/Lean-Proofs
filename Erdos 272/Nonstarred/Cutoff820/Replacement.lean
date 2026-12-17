import Nonstarred.Cutoff820.Bridge
import Nonstarred.NearStarLean.GlobalCatalogue

namespace Erdos272.Nonstarred.Cutoff820

open Finset

theorem one_avoider_excludes_counterexample {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hfew : (F.filter fun A => c ∉ A).card ≤ 1) :
    F.card ≤ n.choose 2+1 :=
  few_avoider_bound hF hc (by omega)

theorem replace_unique_disjoint_member {n : ℕ} {F : Finset (Finset ℕ)} {T D : Finset ℕ}
    (hF : Admissible n F) (hsize : n.choose 2+2 ≤ F.card)
    (hT : InGround n T) (hcard : T.card = 2)
    (hD : D ∈ F) (hdis : Disjoint T D)
    (hcompat : ∀ A ∈ F, A ≠ D → (T ∩ A).Nonempty) :
    Admissible n (insert T (F.erase D)) ∧ (insert T (F.erase D)).card = F.card := by
  classical
  let G := F.erase D
  have hTF : T ∉ F := by
    intro h
    have hTD : T ≠ D := fun he => by
      have hs := disjoint_iff_inter_eq_empty.mp hdis
      rw [← he,inter_self] at hs
      simp [hs] at hcard
    have happ := hF.1.1.2 T h D hD hTD
    rw [disjoint_iff_inter_eq_empty.mp hdis] at happ
    exact nonemptyAP_ne_empty happ rfl
  have hG : Admissible n G := by
    refine ⟨⟨⟨fun A hA => hF.1.1.1 A (mem_erase.mp hA).2,
      fun A hA B hB => hF.1.1.2 A (mem_erase.mp hA).2 B (mem_erase.mp hB).2⟩,
      fun A hA => hF.1.2 A (mem_erase.mp hA).2⟩,?_⟩
    intro c
    by_contra! hh
    have hne : G.Nonempty := card_pos.mp (by
      change 0 < (F.erase D).card
      rw [card_erase_of_mem hD]
      omega)
    obtain ⟨A,hA⟩ := hne
    have hc := mem_Icc.mpr (hF.1.1.1 A (mem_erase.mp hA).2 c (hh A hA))
    have hsub : F.filter (fun B => c ∉ B) ⊆ {D} := by
      intro B hB
      obtain ⟨hBF,hcB⟩ := mem_filter.mp hB
      apply mem_singleton.mpr
      by_contra hBD
      exact hcB (hh B (mem_erase.mpr ⟨hBD,hBF⟩))
    have hfew : (F.filter fun B => c ∉ B).card ≤ 1 := by
      simpa using card_le_card hsub
    have h := one_avoider_excludes_counterexample hF hc hfew
    omega
  refine ⟨adjoin_transversal_pair hG hT hcard
    (fun A hA => hcompat A (mem_erase.mp hA).2 (mem_erase.mp hA).1),?_⟩
  rw [card_insert_of_not_mem (fun h => hTF (mem_erase.mp h).2),card_erase_of_mem hD]
  omega

#print axioms one_avoider_excludes_counterexample
#print axioms replace_unique_disjoint_member

end Erdos272.Nonstarred.Cutoff820
